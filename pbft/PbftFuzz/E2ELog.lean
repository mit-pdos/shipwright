import Framework.Server.Crypto
import Framework.Server.Node
import Server.Apps

open Server

namespace PbftFuzz.E2E

def ringSize : Nat := 512

def beBytes (n bytes : Nat) : ByteArray :=
  ByteArray.mk ((List.range bytes).reverse.toArray.map fun j =>
    ((n >>> (8 * j)) % 256).toUInt8)

def beRead (b : ByteArray) (off len : Nat) : Nat :=
  (List.range len).foldl (fun a j => a * 256 + (b.get! (off + j)).toNat) 0

structure LMach (M : Type) where
  m : M
  n : Nat := 0
  h : ByteArray := ByteArray.mk (Array.replicate 16 0)
  ring : Array ByteArray := #[]

instance {M : Type} [DecidableEq M] : DecidableEq (LMach M) := fun a b =>
  if h : a.m = b.m ∧ a.n = b.n ∧ a.h = b.h ∧ a.ring = b.ring then
    isTrue (by cases a; cases b; simp_all)
  else isFalse (by intro e; subst e; exact h ⟨rfl, rfl, rfl, rfl⟩)

def mkEntry (i : Nat) (src : Runtime.PublicKey) (cnt : Nat) (op res : ByteArray) :
    ByteArray :=
  beBytes i 8 ++ beBytes src.bytes.size 2 ++ src.bytes ++ beBytes cnt 8 ++
    beBytes op.size 4 ++ op ++ res

def entryIndex (e : ByteArray) : Nat := beRead e 0 8

def LMach.record {M Res : Type} (encOp : ByteArray) (encR : Res → ByteArray)
    (lm : LMach M) (src : Runtime.PublicKey) (cnt : Nat) (mr : M × Res) :
    LMach M × Res :=
  let i := lm.n + 1
  let e := mkEntry i src cnt encOp (encR mr.2)
  let slot := (i - 1) % ringSize
  let ring := if slot < lm.ring.size then lm.ring.set! slot e else lm.ring.push e
  ({ m := mr.1, n := i, h := (Crypto.sha512 (lm.h ++ e)).extract 0 16, ring },
    mr.2)

def encLMach {M : Type} (encM : M → ByteArray) (lm : LMach M) : ByteArray :=
  let hdr := beBytes lm.n 8 ++ lm.h ++ beBytes lm.ring.size 4
  let body := lm.ring.foldl (fun b e => b ++ beBytes e.size 4 ++ e) hdr
  body ++ encM lm.m

def decLMach {M : Type} (decM : ByteArray → Option M) (b : ByteArray) :
    Option (LMach M) := Id.run do
  if b.size < 28 then return none
  let n := beRead b 0 8
  let h := b.extract 8 24
  let k := beRead b 24 4
  if k > ringSize then return none
  let mut off := 28
  let mut ring : Array ByteArray := #[]
  for _ in [0:k] do
    if b.size < off + 4 then return none
    let len := beRead b off 4
    if b.size < off + 4 + len then return none
    ring := ring.push (b.extract (off + 4) (off + 4 + len))
    off := off + 4 + len
  match decM (b.extract off b.size) with
  | some m => return some { m, n, h, ring }
  | none => return none

def logApp {M Op Res : Type} (app : Application M Op Res) :
    Application (LMach M) Op Res where
  init := { m := app.init }
  update dir lm src cnt op :=
    lm.record (app.enc op) app.encR src cnt (app.update dir lm.m src cnt op)
  updateAt dir lm r src cnt op :=
    lm.record (app.enc op) app.encR src cnt (app.updateAt dir lm.m r src cnt op)
  updateAt_eq dir lm r src cnt op := by
    simp only [app.updateAt_eq]
  enc := app.enc
  dec := app.dec
  encM := encLMach app.encM
  decM := decLMach app.decM
  encR := app.encR
  decR := app.decR

def newEntries (ring : Array ByteArray) (last : Nat) : Array ByteArray :=
  (ring.filter (entryIndex · > last)).qsort (entryIndex · < entryIndex ·)

def logged {Cfg In Obs : Type} (p : Protocol Cfg In Obs)
    (getLog : p.Node → Option (Nat × Array ByteArray)) :
    Protocol Cfg In (Obs × Array ByteArray) :=
  { Node := p.Node × Nat
    Params := p.Params
    makeParameters := p.makeParameters
    init := fun prm => (p.init prm, 0)
    handle := fun (n, last) procs op ev =>
      let (n', txs, obs) := p.handle n procs op ev
      match getLog n' with
      | some (cnt, ring) =>
        if cnt == last then ((n', last), txs, (obs, #[]))
        else ((n', cnt), txs, (obs, newEntries ring last))
      | none => ((n', last), txs, (obs, #[]))
    showParams := p.showParams }

def loggedProfile {N : Type} (prof : Profile N) : Profile (N × Nat) :=
  { partNames := prof.partNames
    classify := prof.classify
    parts := fun (n, _) => prof.parts n
    watch := fun (n, _) => prof.watch n }

def hexOf (b : ByteArray) : String :=
  b.foldl (fun s x =>
    let d := "0123456789abcdef".toList
    s.push d[x.toNat / 16]! |>.push d[x.toNat % 16]!) ""

def logDriver {Obs : Type} (d : Driver Obs) : Driver (Obs × Array ByteArray) where
  State := d.State × Nat
  init := (d.init, 0)
  observe := fun (s, last) issued (obs, es) => do
    let mut last := last
    for e in es do
      let i := entryIndex e
      if i > last + 1 then IO.println s!"E2E GAP {last + 1} {i - 1}"
      IO.println s!"E2E X {hexOf e}"
      last := i
    match ← d.observe s issued obs with
    | some s' => return some (s', last)
    | none => return none
  progress := fun (s, _) => d.progress s

end PbftFuzz.E2E
