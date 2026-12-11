import Framework.Server.Node
import Framework.Server.Wire

open Server

namespace PbftFuzz.E2E

instance : Inhabited Transmission := ⟨{ dest := default, msg := .empty, sigs := [] }⟩

def mix64 (x : UInt64) : UInt64 :=
  let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb
  x ^^^ (x >>> 31)

def rnd (seed ctr salt : Nat) : Nat :=
  (mix64 (mix64 (seed.toUInt64 + 0x9e3779b97f4a7c15 * ctr.toUInt64) +
    salt.toUInt64)).toNat

def varEnd (b : ByteArray) (p : Nat) : Nat := Id.run do
  let mut q := p
  while q < b.size && b[q]! ≥ 128 do q := q + 1
  return Nat.min b.size (q + 1)

def varStarts (b : ByteArray) : Array Nat := Id.run do
  let mut out := #[]
  let mut p := 0
  while p < Nat.min 48 b.size do
    out := out.push p
    p := varEnd b p
  return out

def splice (b : ByteArray) (p q : Nat) (mid : ByteArray) : ByteArray :=
  b.extract 0 p ++ mid ++ b.extract q b.size

def bigVals : Array Nat :=
  #[1 <<< 31, 1 <<< 32, (1 <<< 63) - 1, 1 <<< 63, (1 <<< 64) - 1, 1 <<< 64,
    1 <<< 100, 1000000, 16777216, 33554432]

def changeNat (r : Nat → Nat) (b : ByteArray) (f : Nat → Nat) : ByteArray :=
  let starts := varStarts b
  if starts.isEmpty then b else
  let p := starts[r 2 % starts.size]!
  let (v, q) := StreamCodec.decodeNatAt b p
  splice b p (Nat.max p q) (StreamCodec.encodeNat (f v))

def mutateMsg (pool : Array ByteArray) (r : Nat → Nat) (b : ByteArray) :
    Option ByteArray :=
  let natChange : ByteArray := changeNat r b fun v =>
    match r 3 % 7 with
    | 0 => v + 1
    | 1 => v - 1
    | 2 => v + 2
    | 3 => 0
    | 4 => bigVals[r 4 % bigVals.size]!
    | _ => r 4 % 1000
  match r 1 % 10 with
  | 4 =>
    if b.size == 0 then some b else
    let i := r 2 % b.size
    some (b.set! i (b[i]! ^^^ (1 <<< (r 3 % 8)).toUInt8))
  | 5 => if pool.isEmpty then some natChange else some pool[r 2 % pool.size]!
  | 6 => none
  | 7 =>
    if pool.isEmpty then some natChange else
    let b2 := pool[r 2 % pool.size]!
    let p := r 3 % (b.size + 1)
    some (b.extract 0 p ++ b2.extract (r 4 % (b2.size + 1)) b2.size)
  | _ => some natChange

structure Byz where
  mutate : Nat := 0
  dropKinds : List String := []
  dropDest : Nat := 0
  dropRate : Nat := 0
  hold : Nat := 0
  inject : Nat := 0
  untilNs : Nat := 0
  seed : Nat := 1
  deriving Repr

def Byz.any (z : Byz) : Bool :=
  z.mutate + z.dropKinds.length + z.dropDest + z.dropRate + z.hold + z.inject > 0

def Byz.describe (z : Byz) : String :=
  s!"mutate {z.mutate}% drop kinds {z.dropKinds} drop dests {z.dropDest}% \
    drop {z.dropRate}% hold {z.hold}% inject {z.inject}% \
    until {if z.untilNs == 0 then "forever" else s!"{z.untilNs / 1000000000}s"}"

structure ByzSt where
  ctr : Nat := 0
  pool : Array ByteArray := #[]
  heard : Array (ByteArray × List ByteArray) := #[]
  dests : Array Runtime.Address := #[]
  held : Array Transmission := #[]
  mutated : Nat := 0
  dropped : Nat := 0
  injected : Nat := 0
  delayed : Nat := 0

def bounded {α : Type} (a : Array α) (c : Nat) (x : α) : Array α :=
  if a.size < 64 then a.push x else a.set! (c % 64) x

def addrMuted (z : Byz) (d : Runtime.Address) : Bool :=
  rnd z.seed (hash d).toNat 77 % 100 < z.dropDest

def inject (z : Byz) (procs : Procedures) (bs : ByzSt) (r : Nat → Nat) :
    Option Transmission :=
  if bs.dests.isEmpty then none else
  let dest := bs.dests[r 10 % bs.dests.size]!
  let own (b : ByteArray) : Transmission := { dest, msg := b, sigs := [procs.sign b] }
  let heard? := if bs.heard.isEmpty then none else some bs.heard[r 11 % bs.heard.size]!
  let mine? := if bs.pool.isEmpty then none else some bs.pool[r 11 % bs.pool.size]!
  match r 12 % 8, heard?, mine? with
  | 0, _, _ =>
    let len := if r 13 % 8 == 0 then r 14 % 65536 else r 14 % 200
    let rand := ByteArray.mk ((List.range len).toArray.map fun j =>
      (rnd z.seed (bs.ctr * 65599 + j) 5).toUInt8)
    let pre := match mine? with
      | some m => if r 15 % 2 == 0 then m.extract 0 (r 16 % 8) else .empty
      | none => .empty
    some (own (pre ++ rand))
  | 1, some (m, sigs), _ =>
    some { dest, msg := m, sigs := sigs.map .ready }
  | 2, some (m, sigs), _ =>
    some { dest, msg := m, sigs := sigs.map fun _ => procs.sign m }
  | 3, some (m, _), _ =>
    match mutateMsg bs.pool r m with
    | some b => some (own b)
    | none => none
  | 4, _, some m =>
    if r 17 % 3 == 0 then
      let n := r 18 % (1 <<< 20)
      some (own (changeNat r m fun _ => n))
    else some (own (changeNat r m fun _ => bigVals[r 18 % bigVals.size]!))
  | 5, _, some m =>
    some (own m)
  | 6, _, some m =>
    let k := 2 + r 19 % 12
    some { dest, msg := m, sigs := (List.range k).map fun j =>
      if j % 3 == 2 then .ready (ByteArray.mk (Array.replicate 64 j.toUInt8))
      else procs.sign m }
  | _, some (m, _), _ =>
    some (own (changeNat r m fun v => v + 1 + r 20 % 3))
  | _, _, _ => none

def byzantine {Cfg In Obs : Type} (p : Protocol Cfg In Obs) (z : Byz)
    (classify : ByteArray → String) : Protocol Cfg In Obs :=
  { Node := p.Node × ByzSt
    Params := p.Params
    makeParameters := p.makeParameters
    init := fun prm => (p.init prm, {})
    handle := fun (n, bs) procs op ev =>
      let (n', txs, obs) := p.handle n procs op ev
      if !z.any then ((n', bs), txs, obs)
      else if z.untilNs != 0 && procs.clock () ≥ z.untilNs then
        ((n', { bs with held := #[] }), bs.held.toList ++ txs, obs)
      else
        let bs := match ev with
          | .message m sigs => { bs with heard := bounded bs.heard bs.ctr (m, sigs) }
          | _ => bs
        let (out, bs) := txs.foldl (fun (out, bs) (tx : Transmission) =>
          let c := bs.ctr
          let r := rnd z.seed c
          let dests := if bs.dests.contains tx.dest then bs.dests
            else bounded bs.dests c tx.dest
          let bs1 := { bs with ctr := c + 1, pool := bounded bs.pool c tx.msg, dests }
          if z.dropKinds.contains (classify tx.msg) || addrMuted z tx.dest ||
              r 30 % 100 < z.dropRate then
            (out, { bs1 with dropped := bs1.dropped + 1 })
          else if r 31 % 100 < z.hold then
            (out, { bs1 with held := bs1.held.push tx, delayed := bs1.delayed + 1 })
          else if r 0 % 100 < z.mutate then
            match mutateMsg bs.pool r tx.msg with
            | none => (out, { bs1 with mutated := bs1.mutated + 1, dropped := bs1.dropped + 1 })
            | some b =>
              let sigs := tx.sigs.map fun _ => procs.sign b
              ({ tx with msg := b, sigs } :: out,
                { bs1 with mutated := bs1.mutated + 1 })
          else (tx :: out, bs1)) ([], bs)
        let r := rnd z.seed bs.ctr 40
        let (out, bs) :=
          if bs.held.size > 64 then (bs.held.toList.reverse ++ out, { bs with held := #[] })
          else if !bs.held.isEmpty && r % 4 == 0 then
            let i := r / 4 % bs.held.size
            (bs.held[i]! :: out, { bs with held := bs.held.eraseIdx! i })
          else (out, bs)
        let r := rnd z.seed bs.ctr 41
        let (out, bs) :=
          if r % 100 < z.inject then
            match PbftFuzz.E2E.inject z procs bs (rnd z.seed bs.ctr) with
            | some tx => (tx :: out, { bs with ctr := bs.ctr + 1, injected := bs.injected + 1 })
            | none => (out, bs)
          else (out, bs)
        ((n', bs), out.reverse, obs)
    showParams := p.showParams }

def byzProfile {N : Type} (prof : Profile N) (z : Byz) : Profile (N × ByzSt) :=
  { partNames := prof.partNames
    classify := prof.classify
    parts := fun (n, _) => prof.parts n
    watch := fun (n, bs) =>
      prof.watch n ++ (if !z.any then [] else
        [("byzmutated", bs.mutated / 100), ("byzdropped", bs.dropped / 100),
         ("byzinjected", bs.injected / 100), ("byzdelayed", bs.delayed / 100)]) }

structure TwinSt where
  ctr : Nat := 0
  routedA : Nat := 0
  routedB : Nat := 0

def twinOf (seed : Nat) (d : Runtime.Address) : Bool :=
  rnd seed (hash d).toNat 91 % 2 == 0

def twins {Cfg In Obs : Type} (p : Protocol Cfg In Obs) (seed untilNs : Nat)
    (alt : Nat → In → In) : Protocol Cfg In Obs :=
  { Node := p.Node × p.Node × TwinSt
    Params := p.Params
    makeParameters := p.makeParameters
    init := fun prm => (p.init prm, p.init prm, {})
    handle := fun (a, b, ts) procs op ev =>
      if untilNs != 0 && procs.clock () ≥ untilNs then
        let (a', txs, obs) := p.handle a procs op ev
        ((a', b, ts), txs, obs)
      else
        let c := ts.ctr
        let ts := { ts with ctr := c + 1 }
        let route := match ev, op with
          | .message .., none => rnd seed c 92 % 3
          | _, _ => 2
        let toA := route != 1
        let toB := route != 0
        let (a', txa, obs) := p.handle a procs op (if toA then ev else .interrupt)
        let (b', txb) := if toB then
            let (b', txb, _) := p.handle b procs (op.map (alt c)) ev
            (b', txb)
          else (b, [])
        let txs := txa.filter (fun tx => twinOf seed tx.dest) ++
          txb.filter (fun tx => !twinOf seed tx.dest)
        ((a', b', { ts with routedA := ts.routedA + (if toA then 1 else 0),
                            routedB := ts.routedB + (if toB then 1 else 0) }),
          txs, obs)
    showParams := p.showParams }

def twinsProfile {N : Type} (prof : Profile N) : Profile (N × N × TwinSt) :=
  { partNames := prof.partNames
    classify := prof.classify
    parts := fun (a, _, _) => prof.parts a
    watch := fun (a, _, ts) => prof.watch a ++
      [("twinA", ts.routedA / 1000), ("twinB", ts.routedB / 1000)] }

end PbftFuzz.E2E
