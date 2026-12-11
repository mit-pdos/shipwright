import Async.Link.Spec
import Async.Link.TopLevel
import Async.Link.ParamsProof
import Async.Pbftaux.Spec.JoinNetwork2
import Framework.HonestNodeProof
import ABC.ABC.Implementation

open Runtime (NodeID)

namespace ABCMain

abbrev Parameters := ABCAPI.Parameters

abbrev Node := ABCImplementation.Node

structure Deployment where
  directory : Runtime.Directory.Indexed
  honest : List Bool
  leader : NodeID

def makeParameters (d : Deployment) : List (Option Parameters) :=
  Dafny.Seq.gen d.honest.length (fun (id : Fin d.honest.length) =>
    if d.honest[id] then
      some ({ leader := d.leader, dir := d.directory, id := id } : Parameters)
    else
      none)

def checkParameters (d : Deployment) : Bool :=
  d.honest.length == d.directory.size

def Environment (_d : Deployment) : Prop :=
  True

def conditions : Async.ProofBuilderImplementation.DeploymentConditions
    Deployment NodeID Parameters :=
  { NodeAssumptions := Environment, checkParams := checkParameters,
    makeParams := makeParameters, directoryOf := fun d => d.directory.dir,
    publicOf := fun d => d.leader }

def build {Env LazySig : Type} :=
  Async.ProgramBuilder.build
    (ABCImplementation.program (Env := Env) (LazySig := LazySig))

def treeImplParamsOk (dir : Runtime.Directory)
    (params : List (Option Parameters)) : Prop :=
  Async.ProofBuilder.TreeAddEdgeImplParamsOk (fun _ _ => True)
    ABCImplementation.pp
    (fun dir => Async.ProofBuilder.TreeFrom2ParamsOk
      (Async.ProofBuilder.TreeAddEdgeImplParamsOk (fun _ _ => True)
        ConsensusImplementation.pp
        (fun dir => Async.ProofBuilder.TreeFrom2ParamsOk
          (DissemAPI.implParamsOkAt dir) (ACAPI.implParamsOkAt dir)) dir)
      (ACAPI.implParamsOkAt dir)) dir params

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
    p = { leader := d.leader, dir := d.directory, id := i } := by
  have hl : i < (makeParameters d).length := HonestNode.lt h
  rw [honestNode_iff_getElem!, getElem!_pos _ i hl] at h
  simp only [makeParameters, Dafny.Seq.getElem_gen] at h
  split at h
  · exact (Option.some.inj h).symm
  · exact absurd h (by simp)

theorem makeParameters_publicAt (d : Deployment) :
    ProofBuilder.Params.PublicAt ABCAPI.Parameters.leader d.leader
      (makeParameters d) := by
  intro i p hp
  rw [makeParameters_honestNode d i p hp]

theorem makeParameters_implParamsOk (d : Deployment)
    (hc : checkParameters d = true) :
    ABCAPI.implParamsOkAt d.directory.dir (makeParameters d) := by
  have hc : d.honest.length = d.directory.size := by
    simpa [checkParameters] using hc
  refine ⟨⟨fun i p hp => ?_, d.leader, makeParameters_publicAt d⟩,
    fun i p hp => ?_⟩
  · rw [makeParameters_honestNode d i p hp, makeParameters_length]
    exact ⟨hc.symm, rfl⟩
  · rw [makeParameters_honestNode d i p hp]

theorem identities_map {A B : Type} (sizeA idA : A → Nat) (sizeB idB : B → Nat)
    (f : A → B) (hs : ∀ a, sizeB (f a) = sizeA a) (hi : ∀ a, idB (f a) = idA a)
    (params : List (Option A))
    (h : ProofBuilder.Params.Identities sizeA idA params) :
    ProofBuilder.Params.Identities sizeB idB (params.map (Option.map f)) := by
  intro i p hp
  rw [honestNode_map] at hp
  obtain ⟨a, ha, rfl⟩ := hp
  rw [hs, hi, List.length_map]
  exact h i a ha

theorem directoryAt_map {A B : Type} (dirA : A → Runtime.Directory.Indexed)
    (dirB : B → Runtime.Directory.Indexed) (f : A → B)
    (hd : ∀ a, dirB (f a) = dirA a) (dir : Runtime.Directory)
    (params : List (Option A))
    (h : ProofBuilder.Params.DirectoryAt dirA dir params) :
    ProofBuilder.Params.DirectoryAt dirB dir (params.map (Option.map f)) := by
  intro i p hp
  rw [honestNode_map] at hp
  obtain ⟨a, ha, rfl⟩ := hp
  rw [hd]
  exact h i a ha

theorem implParamsOk_tree (dir : Runtime.Directory)
    (params : List (Option Parameters))
    (h : ABCAPI.implParamsOkAt dir params) : treeImplParamsOk dir params := by
  obtain ⟨⟨hid, -⟩, hdir⟩ := h
  refine ⟨trivial, ⟨trivial, ⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  all_goals first
    | (rw [Async.ProofBuilder.Params.mapParams_map,
        Async.ProofBuilder.Params.computeParams0_map,
        Async.ProofBuilder.Params.mapParams_map,
        Async.ProofBuilder.Params.computeParams0_map])
    | (rw [Async.ProofBuilder.Params.mapParams_map,
        Async.ProofBuilder.Params.computeParams0_map,
        Async.ProofBuilder.Params.mapParams_map,
        Async.ProofBuilder.Params.computeParams1_map])
    | (rw [Async.ProofBuilder.Params.mapParams_map,
        Async.ProofBuilder.Params.computeParams1_map])
  all_goals simp only [List.map_map, Option.map_comp_map]
  all_goals first
    | exact identities_map _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) params hid
    | exact directoryAt_map _ _ _ (fun _ => rfl) dir params hdir

theorem deployment_ok (d : Deployment) (_h : Environment d)
    (hc : checkParameters d = true) :
    ProofBuilder.Params.PublicAt ABCAPI.Parameters.leader
        (conditions.publicOf d) (conditions.makeParams d) ∧
      treeImplParamsOk (conditions.directoryOf d) (conditions.makeParams d) :=
  ⟨makeParameters_publicAt d,
    implParamsOk_tree _ _ (makeParameters_implParamsOk d hc)⟩

end ABCMain
