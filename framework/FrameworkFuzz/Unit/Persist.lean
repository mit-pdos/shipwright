import FrameworkFuzz.Gen
import FrameworkFuzz.Harness
import Framework.Server.Node
import Framework.Server.Prof

namespace FuzzUnit

open Fuzz

inductive Val where
  | num (n : Nat)
  | bytes (b : ByteArray)
  | str (s : String)
  | arr (a : Array Val)
  | list (l : List Val)
  | pair (a b : Val)
  | fn (f : Nat → UInt64)
  | ref (r : IO.Ref Nat)
  | thunk (t : Thunk Nat)
  | task (t : Task Nat)
  deriving Inhabited

def mix (h x : UInt64) : UInt64 := (h ^^^ x) * 1099511628211

partial def Val.fp : Val → IO UInt64
  | .num n => pure (mix 1 (hash n))
  | .bytes b => pure (b.foldl (fun h x => mix h x.toUInt64) 2)
  | .str s => pure (mix 3 (hash s))
  | .arr a => a.foldlM (fun h v => return mix h (← v.fp)) 4
  | .list l => l.foldlM (fun h v => return mix h (← v.fp)) 5
  | .pair a b => return mix (mix 6 (← a.fp)) (← b.fp)
  | .fn f => pure (mix (mix 7 (f 3)) (f 1000))
  | .ref r => return mix 8 (hash (← r.get))
  | .thunk t => pure (mix 9 (hash t.get))
  | .task t => pure (mix 10 (hash t.get))

partial def genVal (g : Gen) (d : Nat) (muts : Bool) (pool : IO.Ref (Array Val)) :
    IO Val := do
  let p ← pool.get
  if p.size > 0 && (← g.chance 1 6) then return p[← g.below p.size]!
  let k ← g.below (if d == 0 then 4 else if muts then 11 else 8)
  let v ← match k with
    | 0 => do
      let big ← g.chance 1 4
      let n ← if big then pure ((← g.u64).toNat * 2 ^ (64 + (← g.below 300)) + 1)
        else g.below 1000000
      pure (Val.num n)
    | 1 => return .bytes (← g.bytes (← g.size 200))
    | 2 => do
      let n ← g.size 40
      let mut s := ""
      for _ in [0:n] do
        s := s.push (Char.ofNat (← g.pick #[97, 122, 233, 0x4e2d, 0x1f600, 48]))
      pure (Val.str s)
    | 3 => return .num (← g.below 10)
    | 4 => do
      let n ← g.size 12
      let mut a := #[]
      for _ in [0:n] do a := a.push (← genVal g (d - 1) muts pool)
      pure (Val.arr a)
    | 5 => do
      let n ← g.size 8
      let mut l := []
      for _ in [0:n] do l := (← genVal g (d - 1) muts pool) :: l
      pure (Val.list l)
    | 6 => return .pair (← genVal g (d - 1) muts pool) (← genVal g (d - 1) muts pool)
    | 7 => do
      let w ← genVal g (d - 1) muts pool
      let c := (← g.u64)
      let wf ← w.fp
      let ws : UInt64 := match w with
        | .bytes b => b.size.toUInt64 | .arr a => a.size.toUInt64 | _ => 0
      pure (Val.fn fun k => mix (mix c k.toUInt64) wf + ws)
    | 8 => return .ref (← IO.mkRef (← g.below 100))
    | 9 => do
      let n ← g.below 100
      pure (Val.thunk (Thunk.mk fun _ => n + 1))
    | _ => do
      let n ← g.below 100
      pure (Val.task (Task.spawn fun _ => n * 2))
  pool.modify (·.push v)
  return v

partial def Val.hasMutable : Val → Bool
  | .arr a => a.any Val.hasMutable
  | .list l => l.any Val.hasMutable
  | .pair a b => a.hasMutable || b.hasMutable
  | .ref _ | .thunk _ | .task _ => true
  | _ => false

def Val.parts : Val → List Val
  | .arr a => a.toList
  | .list l => l
  | .pair a b => [a, b]
  | _ => []

partial def Val.hasTask : Val → Bool
  | .arr a => a.any Val.hasTask
  | .list l => l.any Val.hasTask
  | .pair a b => a.hasTask || b.hasTask
  | .task _ => true
  | _ => false

partial def Val.update (k : Nat) : Val → Val
  | .arr a =>
    match k % 4 with
    | 0 => .arr (if a.size > 0 then a.set! (k % a.size) (.num k) else a.push (.num k))
    | 1 => .arr (a.push (.str "pushed"))
    | 2 => .arr a.pop
    | _ => .arr (a.modify 0 (Val.update (k / 4)))
  | .bytes b =>
    if k % 2 == 0 && b.size > 0 then
      .bytes (b.set! (k % b.size) (b.get! (k % b.size) + 1))
    else .bytes (b.push k.toUInt8)
  | .str s => .str (s.push 'x')
  | .list l => .list (.num k :: l.drop 1)
  | .pair a b => if k % 2 == 0 then .pair (a.update (k / 2)) b else .pair a (b.update (k / 2))
  | v => .pair v (.num k)

def persistIter (g : Gen) (_ : Nat) : IO Unit := do
  let seed ← g.u64
  let mut0 ← g.chance 1 4
  let depth ← g.range 1 4
  let mkVal : IO Val := do
    let g' ← Gen.new seed
    genVal g' depth mut0 (← IO.mkRef #[])
  let v ← mkVal
  let shared ← g.chance 1 6
  let t ← if shared then some <$> (IO.asTask (prio := .dedicated) (v.fp)) else pure none
  if let some t := t then let _ ← IO.wait t
  let fp0 ← v.fp
  let foot0 ← Server.Prof.footprint v
  let verdict ← Server.Node.persistRaw v
  let foot1 ← Server.Prof.footprint v
  let marked := verdict.startsWith "marked"
  if marked then
    check (foot1.objs == 0) fun _ => s!"marked, but {foot1.objs} objects \
      reachable are not persistent ({verdict})"
    for w in v.parts do
      let f ← Server.Prof.footprint w
      check (f.objs == 0) fun _ => s!"marked, but a sub-value has {f.objs} \
        objects that are not persistent"
  else
    check (foot1.objs == foot0.objs && foot1.bytes == foot0.bytes) fun _ =>
      s!"not marked ({verdict}), but the footprint went from {foot0.objs} \
        to {foot1.objs} objects: something was marked persistent"
  let mutable := v.hasMutable
  if shared || v.hasTask then
    check (verdict.startsWith "NOT marked: multi-threaded") fun _ =>
      s!"a value shared with another thread, or holding a task: {verdict}"
  else if mutable then
    check (verdict.startsWith "NOT marked: refs, tasks") fun _ =>
      s!"a value holding a ref, thunk or task: {verdict}"
  else
    check (verdict.startsWith "marked") fun _ =>
      s!"an immutable single-threaded value not marked: {verdict}"
  check ((← v.fp) == fp0) fun _ => "the value changed when persisted"
  let nups ← g.range 1 40
  let ks ← (List.range nups).toArray.mapM fun _ => g.below 100000
  let fresh ← mkVal
  let want ← ks.mapM fun k => (fresh.update k).fp
  for i in [0:ks.size] do
    let got ← (v.update ks[i]!).fp
    check (got == want[i]!) fun _ => s!"update {ks[i]!} of the persisted value \
      differs from the same update of a fresh copy"
    check ((← v.fp) == fp0) fun _ => s!"the persisted value changed after \
      update {ks[i]!} ({verdict})"
  let nthreads ← g.range 1 3
  let ts ← (List.range nthreads).toArray.mapM fun j => spawn do
    for i in [0:ks.size] do
      if (i + j) % 2 == 0 then
        let got ← (v.update ks[i]!).fp
        if got != want[i]! then fail s!"thread {j}: update {ks[i]!} differs"
    v.fp
  for t in ts do
    let f ← join t
    check (f == fp0) fun _ => "another thread saw the persisted value changed"
  check ((← v.fp) == fp0) fun _ => s!"the persisted value changed ({verdict})"
  check ((← fresh.fp) == fp0) fun _ => "the fresh copy differs from the value"

def persistTarget : Target where
  name := "persist"
  doc := "Node.persistRaw (ffi/prof.c livebft_persist): the verdict against a \
    model, and a persisted value never changed by in-place updates, on \
    several threads"
  run := persistIter
  iters := 2000

end FuzzUnit
