import Async.Link.TopLevel
import Framework.HonestNodeProof
import Framework.Quorum
import PB.Implementation
import PB.Alone.Implementation

open Runtime (NodeID)

namespace PBMain

abbrev Parameters := PBAPI.Parameters

abbrev Node := PBImplementation.Node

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
  Async.ProgramBuilder.build (PBAlone.program (Env := Env) (LazySig := LazySig))

def treeImplParamsOk (dir : Runtime.Directory)
    (params : List (Option Parameters)) : Prop :=
  Async.ProofBuilder.TreeAddEdgeImplParamsOk (fun _ _ => True) PBAlone.pp
    PBAPI.implParamsOkAt dir params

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
    ProofBuilder.Params.PublicAt PBAPI.Parameters.sender d.sender
      (makeParameters d) := by
  intro i p hp
  rw [makeParameters_honestNode d i p hp]

theorem makeParameters_implParamsOk (d : Deployment) (h : Environment d)
    (hc : checkParameters d = true) :
    PBAPI.implParamsOkAt d.directory.dir (makeParameters d) := by
  have hc : d.honest.length = d.directory.size := by
    simpa [checkParameters] using hc
  refine ⟨⟨fun i p hp => ?_, ?_⟩, fun i p hp => ?_⟩
  · rw [makeParameters_honestNode d i p hp, makeParameters_length]
    exact ⟨hc.symm, rfl⟩
  · unfold PBAPI.HonestQuorum
    rw [makeParameters_length, makeParameters_honest]
    exact h
  · rw [makeParameters_honestNode d i p hp]

theorem mapParams_id (params : List (Option Parameters)) :
    Async.ProofBuilder.mapParams PBAlone.pp params = params := by
  apply List.ext_getElem
  · simp [Async.ProofBuilder.mapParams]
  · intro i h1 h2
    simp only [Async.ProofBuilder.mapParams, Dafny.Seq.getElem_gen]
    split <;> simp_all [PBAlone.pp]

theorem deployment_ok (d : Deployment) (h : Environment d)
    (hc : checkParameters d = true) :
    ProofBuilder.Params.PublicAt PBAPI.Parameters.sender (conditions.publicOf d)
        (conditions.makeParams d) ∧
      treeImplParamsOk (conditions.directoryOf d) (conditions.makeParams d) :=
  ⟨makeParameters_publicAt d, trivial, by
    show PBAPI.implParamsOkAt d.directory.dir
      (Async.ProofBuilder.mapParams PBAlone.pp (makeParameters d))
    rw [mapParams_id]
    exact makeParameters_implParamsOk d h hc⟩

end PBMain
