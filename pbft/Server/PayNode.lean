import Framework.Server.Bridge
import Framework.Server.Node
import Framework.Server.TestNode
import Lib4.Pbft3.PaymentsBuild
import Server.PayCodec

namespace Server.PayNode

open Server.Bridge

abbrev Payment := Runtime.PublicKey × PaymentsAPI.Amount

def initial : PaymentsAPI.Amount := 100

def balances (dir : Runtime.Directory.Indexed) : PaymentsAPI.Balances :=
  dir.entries.foldl (fun m (k, _) => Dafny.Map.insert m k initial) Dafny.Map.empty

def config (dir : Runtime.Directory.Indexed) :
    PaymentsMain.Config RSMMain.PrivConfig :=
  PaymentsMain.testConfig dir (balances dir)

def showParams (p : SimplePaymentsAPI.Parameters RSMImplementation.Private) :
    String :=
  s!"pay(size := {p.pay.size}, id := {p.pay.id})"

def protocol (dir : Runtime.Directory.Indexed) :
    Protocol Runtime.Directory.Indexed Payment (Option Bool) :=
  let (prog, queries) := PaymentsMain.build (Env := Env) (LazySig := LazySig)
    PayCodec.opcodec PayCodec.mcodec PayCodec.rcodec (config dir).service.init
  { Node := _
    Params := _
    makeParameters := fun d => PaymentsMain.makeRecord (config d)
    init := prog.init
    handle := fun node procs op ev =>
      let evt := toEvent ev
      let q := queries node { sys := queryProcedures procs, evt }
      let (node', env) := prog.handle node
        { sys := runtimeProcedures procs, env := #[],
          ctx := ⟨fun () => op⟩, evt }
      (node', env.toList, q.check ())
    showParams }

namespace Test

def payments : List (PaymentsAPI.Amount × Bool) :=
  [(30, true), (50, true), (50, false), (20, true), (1, false)]

def driver (output : Queue (Option Bool)) : Driver (Option Bool) where
  State := Unit
  init := ()
  observe := fun _ _ o => do
    if o.isSome then
      unless ← output.push o do return none
    return some ()

def workload (dir : Runtime.Directory.Indexed) (id : Nat) (output : Queue (Option Bool))
    (load : Node.Load Payment) : IO Bool := do
  if id != 0 then return true
  let mut ok := true
  for (amt, expect) in payments do
    unless ← load.offer (dir.key! 1, amt) do return false
    let .item got ← output.pop | return false
    unless got == some expect do ok := false
  return ok

end Test

open Server.Node Server.Net in
def main (args : List String) : IO Unit :=
  testMain "paynode" "pay" args
    (fun _ ks entry _ => do
      let some id := ks.dir.idOfKey? ks.key
        | die s!"node{entry}: not in the directory"
      unless PaymentsMain.checkParameters (config ks.dir) do
        die s!"node{entry}: the configuration fails \
          PaymentsMain.checkParameters"
      return (ks.dir, id))
    (fun dir _ => protocol dir) (fun _ => Test.driver)
    fun (dir, id) => Test.workload dir id

end Server.PayNode

def main (args : List String) : IO Unit := Server.PayNode.main args
