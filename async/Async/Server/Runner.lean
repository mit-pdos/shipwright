import Framework.Server.Node
import Framework.Server.TestNode
import Async.Link.TopLevel
import Async.Server.Bridge

namespace Async.Server.Runner

open _root_.Server (Protocol Driver Queue)
open _root_.Server.Bridge (LazySig Env)
open Async.ProofBuilderImplementation (DeploymentConditions)
open _root_.Runtime (NodeID)

def paramsOfKey {D Pub P : Type} (cond : DeploymentConditions D Pub P)
    (deployment : Runtime.Directory.Indexed → D) (d : Runtime.Directory.Indexed)
    (k : Runtime.PublicKey) : Option P :=
  match d.idOfKey? k with
  | some i => ((cond.makeParams (deployment d))[i]?).join
  | none => none

theorem idOfKey?_eq_rank? (d : Runtime.Directory.Indexed)
    (k : Runtime.PublicKey) : d.idOfKey? k = d.dir.rank? k := by
  rw [Runtime.Members.rank?, ← d.keys_ok, Runtime.Directory.Indexed.idOfKey?]
  rcases d with ⟨dir, ⟨es⟩, h1, h2⟩
  simp [List.idxOf?, List.findIdx?_map, Function.comp_def]

theorem paramsOfKey_eq {D Pub P : Type} (cond : DeploymentConditions D Pub P)
    (deployment : Runtime.Directory.Indexed → D) (d : Runtime.Directory.Indexed)
    (k : Runtime.PublicKey) :
    paramsOfKey cond deployment d k =
      (d.dir.rank? k).bind fun i =>
        ((cond.makeParams (deployment d))[i]?).join := by
  unfold paramsOfKey
  rw [idOfKey?_eq_rank?]
  cases d.dir.rank? k <;> rfl

structure Deployed (D Pub P N C Q In Obs : Type) where
  name : String
  build : Async.Runtime.Program P N Env C LazySig ×
    Async.Runtime.QueryHandler N LazySig Q
  cond : DeploymentConditions D Pub P
  deployment : Runtime.Directory.Indexed → D
  ctx : Option In → C
  observe : Async.Runtime.QueryProcedures LazySig → Q → Obs
  showParams : P → String

structure OneShot (In Obs : Type) where
  input : NodeID → Option In
  done : NodeID → Obs → Bool
  check : NodeID → Obs → Bool

def OneShot.workload {In Obs : Type} (t : OneShot In Obs) (id : NodeID)
    (output : Queue Obs) (load : _root_.Server.Node.Load In) : IO Bool := do
  if let some v := t.input id then
    unless ← load.offer v do return false
  let .item obs ← output.pop | return false
  return t.check id obs

open _root_.Server.Node _root_.Server.Net in
def Deployed.main {D Pub P N C Q In Obs : Type}
    (o : Deployed D Pub P N C Q In Obs) (t : OneShot In Obs) (args : List String) :
    IO Unit :=
  testMain s!"{o.name}node" o.name args
    (fun cfg ks entry num => do
      let some id :=
          ks.dir.idOfKey? ks.key | die s!"node{entry}: not in the directory"
      unless o.cond.checkParams (o.deployment ks.dir) do
        die s!"node{entry}: the deployment fails \
          {o.name.toUpper}Main.checkParameters"
      let tp ← Async.Server.Procs.TProcs.new
        (Async.Server.Bridge.thresholdKeys num id)
        (← _root_.Server.Procs.Pool.new cfg.pool)
      return (id, tp))
    (fun dir (_, tp) => Async.Server.Bridge.protocol o.build.1 o.build.2
      (Async.Server.Bridge.threshold tp dir) (paramsOfKey o.cond o.deployment)
      o.ctx o.observe o.showParams)
    (fun (id, _) => Driver.firstWhere (t.done id))
    fun (id, _) => t.workload id

end Async.Server.Runner
