import Framework.Server.Node
import FrameworkFuzz.NodeProto
import FrameworkFuzz.NodeByz

open Server Server.Node

namespace FuzzNode

structure NodeCfg where
  rt : Flags.Config := { outdir := "fuzz/out/tmp" }
  seed : Nat := 1
  inc : Nat := 0
  big : Nat := 5000
  gap : Nat := 4
  maxBody : Nat := 200000

def nodeFlags : List (Flags.Flag NodeCfg) :=
  Flags.runtimeFlags.map (Flags.Flag.lift (·.rt) fun c r => { c with rt := r }) ++
  [ .nat "seed" "fuzz seed" fun c v => { c with seed := v },
    .nat "inc" "incarnation (a fresh number at every start of a node id)"
      fun c v => { c with inc := v },
    .nat "big" "one message in N near maxFrame (0: never)"
      fun c v => { c with big := v },
    .nat "gap" "mean ms between workload inputs, halved"
      fun c v => { c with gap := v },
    .nat "maxbody" "the largest ordinary message body"
      fun c v => { c with maxBody := v } ]

def driver : Driver Obs where
  State := Nat
  init := 0
  observe := fun n _ reports => do
    for r in reports do
      match r with
      | .violation s =>
        Net.println s!"FUZZ VIOLATION t={← IO.monoMsNow} {s}"
        (← IO.getStdout).flush
        IO.Process.exit 1
      | .line s => Net.println s
      | .progress s => Net.println s!"fuzz progress t={← IO.monoMsNow} {s}"
    return some (n + 1)
  progress := id

def nodeMain (args : List String) : IO Unit := do
  let (c, set) ← Flags.parse "fuzznode node" nodeFlags args {}
  let rt := { c.rt with set }
  let (entry, num, addrbook, listen) ← cluster rt
  let ks ← keys rt entry num addrbook
  let mut fkeys := #[]
  for a in addrbook do
    let some (k, _) := ks.dir.entries.find? (·.2 == a)
      | throw (IO.userError s!"address {a} is not in the directory")
    fkeys := fkeys.push k
  let id := entry
  let fc : FuzzCfg := { num, id, seed := c.seed.toUInt64, inc := c.inc.toUInt64,
                        big := c.big, maxBody := c.maxBody,
                        keys := fkeys, addrs := addrbook }
  Net.println s!"fuzz start t={← IO.monoMsNow} node={id} inc={c.inc} \
    pool={rt.pool}"
  runNode rt ks entry num addrbook listen (protocol fc) fc driver (pure ()) fun load => do
    let _ ← IO.asTask (prio := .dedicated) do
      let g ← Fuzz.Gen.new (mix c.seed.toUInt64 (id.toUInt64 + 77 * c.inc.toUInt64))
      repeat
        unless ← load.offer (← g.u64) do break
        let w ← g.below (2 * c.gap + 1)
        if w > 0 then IO.sleep w.toUInt32
    return pure ()

end FuzzNode

def main (args : List String) : IO UInt32 := do
  match args with
  | "node" :: rest => FuzzNode.nodeMain rest; return 0
  | "byz" :: rest => FuzzByz.main rest
  | _ =>
    IO.eprintln "usage: fuzznode node <flags> | fuzznode byz <flags>"
    return 2
