import Async.Link.Spec
import Async.Link.TopLevel
import Async.Pbftaux.Spec.JoinNetwork2
import Framework.HonestNodeProof
import PB.Main
import PB.LB.Implementation

open Runtime (NodeID)

namespace LBMain

abbrev Parameters := LBAPI.Parameters

abbrev Node := LBImplementation.Node

structure Deployment where
  directory : Runtime.Directory.Indexed
  honest : List Bool
  sender : NodeID

def makeParameters (d : Deployment) : List (Option Parameters) :=
  Dafny.Seq.gen d.honest.length (fun (id : Fin d.honest.length) =>
    if d.honest[id] then
      some ({ sender := d.sender, dir := d.directory, id := id } : Parameters)
    else
      none)

def checkParameters (d : Deployment) : Bool :=
  d.honest.length == d.directory.size

def Environment (d : Deployment) : Prop :=
  Quorum.supermajority d.honest.length (Partition.count d.honest) = true

def conditions : Async.ProofBuilderImplementation.DeploymentConditions
    Deployment NodeID Parameters :=
  { NodeAssumptions := Environment, checkParams := checkParameters,
    makeParams := makeParameters, directoryOf := fun d => d.directory.dir,
    publicOf := fun d => d.sender }

def build {Env LazySig : Type} :=
  Async.ProgramBuilder.build
    (LBImplementation.program (Env := Env) (LazySig := LazySig))

def treeImplParamsOk (dir : Runtime.Directory)
    (params : List (Option Parameters)) : Prop :=
  Async.ProofBuilder.TreeAddEdgeImplParamsOk (fun _ _ => True)
    LBImplementation.pp
    (fun dir => Async.ProofBuilder.TreeFrom2ParamsOk (PBAPI.implParamsOkAt dir)
      (PBAPI.implParamsOkAt dir)) dir params

theorem makeParameters_length (d : Deployment) :
    (makeParameters d).length = d.honest.length := by
  simp [makeParameters]

theorem makeParameters_honest (d : Deployment) :
    (makeParameters d).map Option.isSome = d.honest := by
  apply List.ext_getElem
  · simp [makeParameters]
  · intro i h1 h2
    simp only [makeParameters, List.getElem_map, Dafny.Seq.getElem_gen]
    split <;> simp_all

theorem makeParameters_honestNode (d : Deployment) (i : Nat) (p : Parameters)
    (h : HonestNode (makeParameters d) i p) :
    p = { sender := d.sender, dir := d.directory, id := i } := by
  have hl : i < (makeParameters d).length := HonestNode.lt h
  rw [honestNode_iff_getElem!, getElem!_pos _ i hl] at h
  simp only [makeParameters, Dafny.Seq.getElem_gen] at h
  split at h
  · exact (Option.some.inj h).symm
  · exact absurd h (by simp)

theorem makeParameters_publicAt (d : Deployment) :
    ProofBuilder.Params.PublicAt LBAPI.Parameters.sender d.sender
      (makeParameters d) := by
  intro i p hp
  rw [makeParameters_honestNode d i p hp]

theorem makeParameters_implParamsOk (d : Deployment) (h : Environment d)
    (hc : checkParameters d = true) :
    LBAPI.implParamsOkAt d.directory.dir (makeParameters d) := by
  have hc : d.honest.length = d.directory.size := by
    simpa [checkParameters] using hc
  refine ⟨⟨fun i p hp => ?_, ?_⟩, fun i p hp => ?_⟩
  · rw [makeParameters_honestNode d i p hp, makeParameters_length]
    exact ⟨hc.symm, rfl⟩
  · rw [makeParameters_length, makeParameters_honest]
    exact h
  · rw [makeParameters_honestNode d i p hp]

def pbDeployment (d : Deployment) : PBMain.Deployment :=
  { directory := d.directory, honest := d.honest, sender := d.sender }

theorem computeParams0_makeParameters (d : Deployment) :
    JoinNetwork2.computeParams0
        (Async.ProofBuilder.mapParams LBImplementation.pp (makeParameters d)) =
      PBMain.makeParameters (pbDeployment d) := by
  apply List.ext_getElem
  · simp [JoinNetwork2.computeParams0, Async.ProofBuilder.mapParams,
      makeParameters, PBMain.makeParameters, pbDeployment]
  · intro i h1 h2
    simp only [JoinNetwork2.computeParams0, Async.ProofBuilder.mapParams,
      makeParameters, PBMain.makeParameters, pbDeployment,
      Dafny.Seq.getElem_gen]
    have hi : i < d.honest.length := by
      simpa [PBMain.makeParameters, pbDeployment] using h2
    by_cases hh : d.honest[i] = true <;>
      simp [hh, LBImplementation.pp, LBImplementation.pbParameters]

theorem computeParams1_makeParameters (d : Deployment) :
    JoinNetwork2.computeParams1
        (Async.ProofBuilder.mapParams LBImplementation.pp (makeParameters d)) =
      PBMain.makeParameters (pbDeployment d) := by
  apply List.ext_getElem
  · simp [JoinNetwork2.computeParams1, Async.ProofBuilder.mapParams,
      makeParameters, PBMain.makeParameters, pbDeployment]
  · intro i h1 h2
    simp only [JoinNetwork2.computeParams1, Async.ProofBuilder.mapParams,
      makeParameters, PBMain.makeParameters, pbDeployment,
      Dafny.Seq.getElem_gen]
    have hi : i < d.honest.length := by
      simpa [PBMain.makeParameters, pbDeployment] using h2
    by_cases hh : d.honest[i] = true <;>
      simp [hh, LBImplementation.pp, LBImplementation.pbParameters]

theorem makeParameters_treeImplParamsOk (d : Deployment) (h : Environment d)
    (hc : checkParameters d = true) :
    treeImplParamsOk d.directory.dir (makeParameters d) := by
  refine ⟨trivial, ?_, ?_⟩
  · rw [computeParams0_makeParameters]
    exact PBMain.makeParameters_implParamsOk (pbDeployment d) h hc
  · rw [computeParams1_makeParameters]
    exact PBMain.makeParameters_implParamsOk (pbDeployment d) h hc

theorem deployment_ok (d : Deployment) (h : Environment d)
    (hc : checkParameters d = true) :
    ProofBuilder.Params.PublicAt LBAPI.Parameters.sender (conditions.publicOf d)
        (conditions.makeParams d) ∧
      treeImplParamsOk (conditions.directoryOf d) (conditions.makeParams d) :=
  ⟨makeParameters_publicAt d, makeParameters_treeImplParamsOk d h hc⟩

end LBMain
