import Framework.Server.Node
import Framework.Server.Workload

namespace Server.Node

def testMain {σ In Obs : Type} (prog label : String) (args : List String)
    (setup : Flags.Config → Keys → Nat → Nat → IO σ)
    (protocol : Runtime.Directory.Indexed → σ →
      Protocol Runtime.Directory.Indexed In Obs)
    (driver : σ → Queue Obs → Driver Obs)
    (workload : σ → Queue Obs → Load In → IO Bool) : IO Unit := do
  let (cfg, set) ← Flags.parse prog Flags.runtimeFlags args {}
  let cfg := { cfg with set }
  let (entry, num, addrbook, listen) ← cluster cfg
  let ks ← keys cfg entry num addrbook
  let s ← setup cfg ks entry num
  Workload.withVerdict entry label (driver s) (workload s)
    fun drv stopped load =>
      runNode cfg ks entry num addrbook listen (protocol ks.dir s) ks.dir drv
        stopped load

end Server.Node
