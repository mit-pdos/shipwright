import Server.Rsm

open Server

namespace PayBench

def mkKey (g : StdGen) : Runtime.PublicKey × StdGen := Id.run do
  let mut g := g
  let mut b := ByteArray.emptyWithCapacity 32
  for _ in [0:32] do
    let (x, g') := randNat g 0 255
    g := g'
    b := b.push x.toUInt8
  return (⟨b⟩, g)

structure Setup where
  n : Nat
  dir : Runtime.Directory.Indexed
  keys : Array Runtime.PublicKey
  init : Balances
  batches : Array (List ExecutorAPI.Command)

def R : Nat := 4
def B : Nat := 50

def setup (n : Nat) (nb : Nat) : Setup := Id.run do
  let mut g := mkStdGen (n * 7919 + 1)
  let mut es : Array (Runtime.PublicKey × Runtime.Address) := #[]
  for i in [0:n] do
    let (k, g') := mkKey g
    g := g'
    es := es.push (k, s!"node{i}")
  let dir := (Runtime.Directory.Indexed.ofEntries? es).get!
  let keys := dir.entries.map (·.1)
  let (init, _) := generateBalances (mkStdGen 5) keys.toList 1000000000
  let C := n - R
  let mut cnts : Array Nat := Array.replicate n 0
  let mut batches := #[]
  let mut j := 0
  for _ in [0:nb] do
    let mut cmds : Array ExecutorAPI.Command := #[]
    for _ in [0:B] do
      let src := R + j % C
      j := j + 1
      let (d, g') := randNat g 0 (n - 1)
      let (amt, g'') := randNat g' 1 100
      g := g''
      let c := cnts[src]!
      cnts := cnts.set! src (c + 1)
      cmds := cmds.push ((src, c), encodeTransaction (.pay keys[d]! amt.toUInt64))
    batches := batches.push cmds.toList
  return { n, dir, keys, init, batches }

abbrev A : ReplicationServiceAPI.App := Server.Rsm.toApp (paymentsApplication {})

def node0 (s : Setup) : ExecutorAPI.Node Balances Receipt :=
  { params := { init := s.init, allotment := 16, dir := s.dir, size := s.n,
                id := 0 },
    mach := s.init, recent := NatMap.empty, height := 0 }

@[noinline] def keep {α : Type} (a : α) : IO Unit := do
  let _ ← IO.mkRef a
  pure ()

def sizes (rs : List (ExecutorAPI.Key × Runtime.Message)) : Nat :=
  rs.foldl (fun a kr => a + kr.2.size + kr.1.2) 0

@[inline] def stepX (node : ExecutorAPI.Node Balances Receipt)
    (cmds : List ExecutorAPI.Command) :
    ExecutorAPI.Node Balances Receipt × List (ExecutorAPI.Key × Runtime.Message) :=
  let r := ExecutorAPI.nextR A node none cmds
  (r.2.1, r.2.2)

@[noinline] def stepOnce (shared : Bool) (node : ExecutorAPI.Node Balances Receipt)
    (cmds : List ExecutorAPI.Command) :
    IO (ExecutorAPI.Node Balances Receipt × Nat) := do
  if shared then
    let prev := node
    let r := stepX node cmds
    keep prev
    return (r.1, sizes r.2)
  else
    let r := stepX node cmds
    return (r.1, sizes r.2)

def execBench (s : Setup) (shared : Bool) (iters : Nat) :
    IO (Float × Float × Nat) := do
  let mut node := node0 s
  let mut chk := 0
  for i in [0:(s.batches.size * 2)] do
    let (n1, c) ← stepOnce false node s.batches[i % s.batches.size]!
    node := n1
    chk := chk + c
  let h0 ← IO.getNumHeartbeats
  let t0 ← IO.monoNanosNow
  for i in [0:iters] do
    let (n1, c) ← stepOnce shared node s.batches[i % s.batches.size]!
    node := n1
    chk := chk + c
  let t1 ← IO.monoNanosNow
  let h1 ← IO.getNumHeartbeats
  let pays := (iters * B).toFloat
  return ((t1 - t0).toFloat / pays, (h1 - h0).toFloat / pays,
    chk + node.mach.entries.length)

def snap (n : ExecutorAPI.Node Balances Receipt) : ByteArray :=
  ExecutorAPI.encodeSnapshot A.mcodec A.rcodec n.params.dir.size n.mach n.recent

def check (s : Setup) : IO Nat := do
  let mut bad := 0
  let mut node := node0 s
  let mut g := mkStdGen 99
  for i in [0:(s.batches.size * 3)] do
    let base := s.batches[i % s.batches.size]!
    let (stranger, g') := mkKey g
    g := g'
    let extra : List ExecutorAPI.Command :=
      [((R, 1000000 + i), encodeTransaction .read),
       ((R + 1 % (s.n - R), 2000000 + i), encodeTransaction (.pay stranger 3)),
       ((R, 3000000 + i), encodeTransaction (.pay s.keys[0]! 0xffffffffffff)),
       ((R, 4000000 + i), ByteArray.mk #[7])]
    let cmds := base ++ extra
    let (n2, rs) := stepX node cmds
    let d2 := ExecutorAPI.next A node cmds none
    let drs := ExecutorAPI.allResults A node none cmds
    let dsn := ExecutorAPI.snapshotAfter A node none cmds
    if !(n2 == d2) || !(rs == drs) || snap n2 != dsn then bad := bad + 1
    node := n2
  return bad

def fmt (x : Float) : String :=
  let r := (x * 10).round / 10
  toString r

end PayBench

open PayBench in
def main (args : List String) : IO Unit := do
  let reps := (args.head?.bind String.toNat?).getD 3
  let ns := [7, 135, 400]
  for n in ns do
    let s := setup n 64
    let bad ← check s
    IO.println s!"check n={n}: {bad} mismatches"
    if args.contains "check" then continue
    let steps := 400000 / B
    for _ in [0:reps] do
      for shared in [true, false] do
        let (t, a, c) ← execBench s shared steps
        IO.println s!"exec {if shared then "shared" else "unique"} n={n}: {fmt t} ns/pay {fmt a} allocs/pay {fmt (a * B.toFloat)} allocs/step (check {c % 1000})"
