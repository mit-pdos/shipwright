import Lib4.ReplicatedLogService.AcceptPosition
import Lib4.ReplicatedLogService.CoreStep
import Lib4.ReplicatedLogService.CoreView.Obligations
import Lib4.ReplicatedLogService.CoreView.Tasks
import Lib4.ReplicatedLogService.CoreView.Transition
import Lib4.ReplicatedLogService.CoreView.Query
import Lib4.Pbft3.ReplicatedLogServiceJoin
import Framework.Pbftaux.AbstractProtocolImplementation

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ReplicatedLogServiceRestriction

variable {M P1 P2 P4 Nonce : Type}

def liftTask : ProofBuilder.AbstractTask Task → ProofBuilder.AbstractTask TaskJ
  | .stabilizeF => .stabilizeF
  | .tickF => .tickF
  | .extraF (.view (.view t)) => .extraF (.view (.view t))
  | .extraF (.view (.client (.view t))) => .extraF (.view (.client (.second t)))
  | .extraF (.view (.client (.client t))) => .extraF (.view (.client (.first t)))
  | .extraF (.client t) => .extraF (.client t)

noncomputable abbrev avxP (wf : Runtime.Message → Bool) :=
  aVxP (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf

theorem fair_other (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M)) (st : StateJ P1 P2 P4)
    (tr : TransitionJ P1 P2 P4 Nonce) (qy : Option ReplicatedLogServiceAPI.QueryJ)
    (c : ProofBuilder.AbstractTask Task)
    (h : ProofBuilder.Fair (vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).Tickp
      ((vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).Fair crypto codec pcJ)
      (liftTask c) st (rtrJ wf crypto codec tr qy)) :
    FairV wf pcJ cparams crypto codec c st tr qy := by
  rcases c with _ | _ | ((lt | (rt | ct)) | et)
  · exact h
  · exact ⟨h.1, tickV_of_tickp (Nonce := Nonce) wf codec st h.2⟩
  · exact h
  · exact h
  · exact h
  · exact h

def ChildParamsOk : List (Option ReplicatedLogServiceImplementation.Parameters3) → Prop :=
  ProofBuilder.TreeFrom2ParamsOk
      (ProofBuilder.TreeFrom2ParamsOk
        (ProofBuilder.Params.Agree SlotMultiviewAPI.Parameters.toPublicParameters)
        (ProofBuilder.Params.Agree
            (fun p : CoreAPI.Parameters => p.toPublicParameters)))
      (ProofBuilder.Params.Agree EpochMultiviewAPI.Parameters.toPublicParameters)

theorem mapParams_list_aux {A B : Type} (pp : A → B)
    (params : List (Option A)) :
    ProofBuilder.mapParams pp params = params.map (Option.map pp) := by
  apply List.ext_getElem
  · simp [ProofBuilder.mapParams]
  · intro i h1 h2
    simp only [ProofBuilder.mapParams, Dafny.Seq.getElem_gen, List.getElem_map]
    split <;> simp_all

theorem computeParams0_list_aux {A B : Type} (params : List (Option (A × B))) :
    JoinNetwork2.computeParams0 params = params.map (Option.map Prod.fst) := by
  apply List.ext_getElem
  · simp [JoinNetwork2.computeParams0]
  · intro i h1 h2
    simp only [JoinNetwork2.computeParams0, Dafny.Seq.getElem_gen,
        List.getElem_map]
    split <;> simp_all

theorem computeParams1_list_aux {A B : Type} (params : List (Option (A × B))) :
    JoinNetwork2.computeParams1 params = params.map (Option.map Prod.snd) := by
  apply List.ext_getElem
  · simp [JoinNetwork2.computeParams1]
  · intro i h1 h2
    simp only [JoinNetwork2.computeParams1, Dafny.Seq.getElem_gen,
        List.getElem_map]
    split <;> simp_all

theorem child_params_aux (aparams : List
    (Option ReplicatedLogServiceImplementation.ImplParameters)) :
    let cparams :=
      ProofBuilder.mapParams ReplicatedLogServiceImplementation.pp aparams
    JoinNetwork2.computeParams0 (JoinNetwork2.computeParams0 cparams) =
        aparams.map (Option.map
            (fun p => (ReplicatedLogServiceImplementation.pp p).1.1)) ∧
    JoinNetwork2.computeParams1 (JoinNetwork2.computeParams0 cparams) =
        aparams.map (Option.map
            (fun p => (ReplicatedLogServiceImplementation.pp p).1.2)) ∧
    JoinNetwork2.computeParams1 cparams = aparams.map
          (Option.map (fun p => (ReplicatedLogServiceImplementation.pp p).2)) :=
          by
  intro cparams
  simp only [cparams, mapParams_list_aux, computeParams0_list_aux,
    computeParams1_list_aux, List.map_map]
  refine ⟨?_, ?_, ?_⟩ <;> (congr 1; funext o; cases o <;> rfl)

theorem param_refinement
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (h : ProofBuilder.Params.Agree
        ReplicatedLogServiceAPI.Parameters.toPublicParameters aparams)
    (hI : ReplicatedLogServiceImplementation.implParamsOk aparams) :
    ChildParamsOk (ProofBuilder.mapParams ReplicatedLogServiceImplementation.pp
        aparams) := by
  obtain ⟨hl, hm, he⟩ := child_params_aux aparams
  unfold ChildParamsOk ProofBuilder.TreeFrom2ParamsOk
  dsimp only
  rw [hl, hm, he]
  obtain ⟨⟨id0, hid0, hs0, hinit⟩, -⟩ := ProofBuilder.Params.ParamsOkFull.old
    (ProofBuilder.Params.ParamsOkFull.of_parts
      (size := ReplicatedLogServiceAPI.Parameters.size)
      (id := ReplicatedLogServiceAPI.Parameters.id)
      (ProofBuilder.Params.exists_paramInit hI.2.1.exists h hI.2.2) hI.1 hI.2.1)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  ·
    refine ⟨(ReplicatedLogServiceImplementation.pp
      aparams[id0]!.get!).1.1.toPublicParameters, fun i p hp => ?_⟩
    obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hp
    obtain ⟨p1, p2, p3⟩ := hinit.get i ha.guard
    rw [honestNode_iff_getElem!.1 ha, Option.get!_some] at p1
    exact SlotMultiviewAPI.PublicParameters.ext
      (congrArg ReplicatedLogServiceImplementation.PrivateParameters.leader
          p1.2)
  ·
    refine ⟨(ReplicatedLogServiceImplementation.pp
      aparams[id0]!.get!).1.2.toPublicParameters, fun i p hp => ?_⟩
    obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hp
    obtain ⟨p1, p2, p3⟩ := hinit.get i ha.guard
    rw [honestNode_iff_getElem!.1 ha, Option.get!_some] at p1
    exact CoreAPI.PublicParameters.ext
      (congrArg ReplicatedLogServiceImplementation.PrivateParameters.cduration
          p1.2)
      (congrArg ReplicatedLogServiceAPI.PublicParameters.capacity p1.1)
      (congrArg ReplicatedLogServiceAPI.PublicParameters.allotment p1.1)
      (congrArg ReplicatedLogServiceImplementation.PrivateParameters.vduration
          p1.2)
      (congrArg ReplicatedLogServiceImplementation.PrivateParameters.leader
          p1.2)
      (congrArg ReplicatedLogServiceAPI.PublicParameters.period p1.1)
      (congrArg ReplicatedLogServiceAPI.PublicParameters.window p1.1)
      (congrArg ReplicatedLogServiceAPI.PublicParameters.issuers p1.1)
  ·
    refine ⟨(ReplicatedLogServiceImplementation.pp
      aparams[id0]!.get!).2.toPublicParameters, fun i p hp => ?_⟩
    obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hp
    obtain ⟨p1, p2, p3⟩ := hinit.get i ha.guard
    rw [honestNode_iff_getElem!.1 ha, Option.get!_some] at p1
    exact EpochMultiviewAPI.PublicParameters.ext
      (congrArg ReplicatedLogServiceImplementation.PrivateParameters.cduration
          p1.2)

theorem params_log (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters)) :
    JoinNetwork2.computeParams0 (JoinNetwork2.computeParams0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)) =
      JoinNetwork2.computeParams0 (JoinNetwork2.computeParams0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.pp aparams)) := by
  simp only [ProofBuilder.Params.computeParams0_map, ProofBuilder.Params.mapParams_map,
    List.map_map, Option.map_comp_map]
  rfl

theorem params_ep (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters)) :
    JoinNetwork2.computeParams1
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) =
      JoinNetwork2.computeParams1
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.pp aparams) := by
  simp only [ProofBuilder.Params.computeParams1_map, ProofBuilder.Params.mapParams_map,
    List.map_map, Option.map_comp_map]
  rfl

theorem params_core (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters)) :
    JoinNetwork2.computeParams1 (JoinNetwork2.computeParams0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)) =
      ProofBuilder.mapParams CoreView.pp (JoinNetwork2.computeParams1
        (JoinNetwork2.computeParams0
          (ProofBuilder.mapParams ReplicatedLogServiceImplementation.pp aparams))) := by
  simp only [ProofBuilder.Params.computeParams0_map, ProofBuilder.Params.computeParams1_map,
    ProofBuilder.Params.mapParams_map, List.map_map, Option.map_comp_map]
  rfl

theorem param_refinementJ {P2 Nonce : Type}
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (h : ProofBuilder.Params.Agree
        ReplicatedLogServiceAPI.Parameters.toPublicParameters aparams)
    (hI : ReplicatedLogServiceImplementation.implParamsOk aparams) :
    LogServiceJoin.ParamsOk (P2 := P2) (Nonce := Nonce)
      (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) := by
  have hold := param_refinement aparams h hI
  unfold ChildParamsOk ProofBuilder.TreeFrom2ParamsOk at hold
  unfold LogServiceJoin.ParamsOk ProofBuilder.TreeFrom2ParamsOk
  dsimp only at hold ⊢
  rw [params_log, params_ep, params_core, CoreView.cp0_eq, CoreView.cp1_eq]
  exact ⟨⟨hold.1.1, hold.1.2, hold.1.2⟩, hold.2⟩

end ReplicatedLogServiceRestriction
