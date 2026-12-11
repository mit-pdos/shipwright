import Async.Link.TopLevel
import Framework.HonestNodeProof
import ABC.AC.Implementation

open Runtime (NodeID)

namespace ACMain

abbrev Parameters := ACAPI.Parameters

abbrev Node := ACImplementation.Node

structure Deployment where
  directory : Runtime.Directory.Indexed
  honest : List Bool

def makeParameters (d : Deployment) : List (Option Parameters) :=
  Dafny.Seq.gen d.honest.length (fun (id : Fin d.honest.length) =>
    if d.honest[id] then
      some ({ dir := d.directory, id := id } : Parameters)
    else
      none)

def checkParameters (d : Deployment) : Bool :=
  d.honest.length == d.directory.size

def Environment (_d : Deployment) : Prop :=
  True

def conditions : Async.ProofBuilderImplementation.DeploymentConditions
    Deployment Unit Parameters :=
  { NodeAssumptions := Environment, checkParams := checkParameters,
    makeParams := makeParameters, directoryOf := fun d => d.directory.dir,
    publicOf := fun _ => () }

def build {Env LazySig : Type} :=
  Async.ProgramBuilder.build
    (ACImplementation.leaf (Env := Env) (LazySig := LazySig))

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
    p = { dir := d.directory, id := i } := by
  have hl : i < (makeParameters d).length := HonestNode.lt h
  rw [honestNode_iff_getElem!, getElem!_pos _ i hl] at h
  simp only [makeParameters, Dafny.Seq.getElem_gen] at h
  split at h
  · exact (Option.some.inj h).symm
  · exact absurd h (by simp)

theorem makeParameters_implParamsOk (d : Deployment)
    (hc : checkParameters d = true) :
    ACAPI.implParamsOkAt d.directory.dir (makeParameters d) := by
  have hc : d.honest.length = d.directory.size := by
    simpa [checkParameters] using hc
  refine ⟨fun i p hp => ?_, fun i p hp => ?_⟩
  · rw [makeParameters_honestNode d i p hp, makeParameters_length]
    exact ⟨hc.symm, rfl⟩
  · rw [makeParameters_honestNode d i p hp]

theorem deployment_ok (d : Deployment) (_h : Environment d)
    (hc : checkParameters d = true) :
    ProofBuilder.Params.PublicAt (fun _ : Parameters => ())
        (conditions.publicOf d) (conditions.makeParams d) ∧
      ACAPI.implParamsOkAt (conditions.directoryOf d)
        (conditions.makeParams d) :=
  ⟨fun _ _ _ => rfl, makeParameters_implParamsOk d hc⟩

end ACMain
