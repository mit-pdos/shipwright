import Lib4.LogServiceChild.Fill
import Lib4.ReplicatedLogService.CoreViewProof

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractLogServiceChild

open ReplicatedLogServiceRestriction

variable {M P1 P2 P4 Nonce : Type}

theorem ls_step_of (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M)) (ast : State P1 P2 P4)
    (tr : TransitionC P1 P2 P4 Nonce) (w : Set (NodeID × NodeID))
    (qy : Option ReplicatedLogServiceAPI.QueryJ)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((J M P1 P2 P4 Nonce).Qyp crypto codec pcJ) (jSt ast) tr.base qy)
    (hcs : ProofBuilder.ContextStepAt (contextStep (M := M) (Nonce := Nonce) wf) crypto codec
      pcJ ast { base := tr.base, abs := { first := keepT tr.abs, second := w } }) :
    ∃ (trL : TransitionJ P1 P2 P4 Nonce) (qyL : Option ReplicatedLogServiceAPI.QueryJ),
      rtrJ wf crypto codec trL qyL =
        { base := ProofBuilder.restrictTransition (fun _ _ _ c => c) crypto codec
            (J M P1 P2 P4 Nonce).ctx0 qy tr.base, abs := tr.abs } ∧
      ProofBuilder.QueryValidity crypto codec ((J M P1 P2 P4 Nonce).Qyp crypto codec pcJ)
        (jSt ast) trL.base qyL ∧
      ∀ a, AbstractReplicatedLogService.ContextStep (aState wf codec (jSt ast))
        { base := trL.base, abs := a } := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g =>
    refine ⟨{ base := .global g, abs := abs }, qy, rfl, ?_, fun _ => trivial⟩
    exact hqv
  | local_ dest ctx l =>
    by_cases hl : dest < (jSt ast).nodes.length ∧ (jSt ast).nodes[dest]!.isSome = true
    · obtain ⟨q0, rfl⟩ := Option.isSome_iff_exists.1 (hqv.1.1 hl)
      obtain ⟨lsctx, q, hq, hok, hmsg, hctx⟩ := hcs hl
      refine ⟨{ base := .local_ dest lsctx l, abs := abs }, some q, ?_, ?_, ?_⟩
      · rw [event_ctx crypto dest ctx lsctx l] at hctx
        subst hctx
        simp only [rtrJ, ProofBuilder.restrictTransition]
      · refine ⟨⟨fun _ => rfl, fun _ => hl⟩, fun q' hq' => ?_⟩
        cases hq'
        show (J M P1 P2 P4 Nonce).Qyp crypto codec pcJ (jSt ast) dest _ q
        rw [event_ctx crypto dest lsctx ctx l]
        exact hq
      · intro a _
        exact ⟨hok, hmsg⟩
    · have hnone : qy = none := by
        cases qy with
        | none => rfl
        | some q => exact absurd (hqv.1.2 rfl) hl
      subst hnone
      let c0 : ReplicatedLogServiceAPI.Context := Classical.ofNonempty
      refine ⟨{ base := .local_ dest c0 l, abs := abs }, none, rfl, ?_, ?_⟩
      · refine ⟨⟨fun h => absurd h hl, fun h => absurd h (by simp)⟩, fun q' hq' => ?_⟩
        cases hq'
      · intro a ⟨n, hn⟩
        exfalso
        rw [aState_honest] at hn
        obtain ⟨n', hn', -⟩ := hn
        apply hl
        rcases h : (jSt ast).nodes[dest]? with _ | _ | m
        · rw [h] at hn'; cases hn'
        · rw [h] at hn'; cases hn'
        · have hlt : dest < (jSt ast).nodes.length := by
            by_contra hc
            rw [List.getElem?_eq_none (by omega)] at h; cases h
          refine ⟨hlt, ?_⟩
          rw [List.getElem?_eq_getElem hlt] at h
          rw [getElem!_pos _ dest hlt, Option.some.inj h]; rfl

def CGset (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (s : StateJ P1 P2 P4) : Set (NodeID × NodeID) :=
  {p | CurrentGoodAt wf pcJ codec s p.1 p.2}

def GEset (s : StateJ P1 P2 P4) : Set Nat := {e | GoodStatic s e}

noncomputable def childPost (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (pcJ : PrePrivateCallJ M P1 P2 P4) (st : StateJ P1 P2 P4) (tr : TransitionC P1 P2 P4 Nonce)
    (qy : Option ReplicatedLogServiceAPI.QueryJ) : StateJ P1 P2 P4 :=
  ProofBuilder.next (J M P1 P2 P4 Nonce).Tickp ((J M P1 P2 P4 Nonce).extra' crypto codec pcJ)
    ((J M P1 P2 P4 Nonce).node' crypto codec pcJ) st
    { base := ProofBuilder.restrictTransition (fun _ _ _ c => c) crypto codec
        (J M P1 P2 P4 Nonce).ctx0 qy tr.base, abs := tr.abs }

abbrev PfxL := Nat

def LessL : Order.T PfxL := Orders.Nat_

theorem lessL_wf : Order.WellFounded LessL := Orders.nat_spec

def through : Nat × ProofBuilder.AbstractTask ReplicatedLogServiceRestriction.Task →
    PfxL × ProofBuilder.AbstractTask TaskJ
  | (h, k) => (h, liftTask k)

noncomputable def armL (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (task : Task) (st : StateJ P1 P2 P4) :
    Nat × ProofBuilder.AbstractTask ReplicatedLogServiceRestriction.Task :=
  match task with
  | .goodF src at_ =>
    (if CurrentGoodAt wf pcJ codec st src at_ then
        sat ((gdTotal wf pcJ codec st src at_ : Int) + 1 - st.time)
      else 0, .tickF)
  | .badF src at_ => badMeasure wf st src at_
  | .slotF x num => (0, .extraF (.view (.client (.client (.syncF x num)))))

noncomputable def measureL (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (task : Task) (st : StateJ P1 P2 P4) :
    PfxL × ProofBuilder.AbstractTask TaskJ :=
  through (armL wf pcJ codec task st)

def refstL (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : StateJ P1 P2 P4) : ExtraState P1 P2 P4 :=
  { first := keepX st.extra, second := { good := CGset wf pcJ codec st, goodEpochs := GEset st } }

def istL (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : StateJ P1 P2 P4) : State P1 P2 P4 :=
  ⟨st.stable, st.delay, st.time, refstL wf pcJ codec st, st.nodes⟩

noncomputable def lowerRef (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (_params : List (Option ReplicatedLogServiceAPI.ParametersJ)) (_crypto : Cryptosystem Nonce) :
    ProofBuilder.AbstractEdge (ExtraStateJ P1 P2 P4) (ExtraState P1 P2 P4)
      (ExtraTransitionJ P1 P2 P4) (ExtraTransition P1 P2 P4) NodeJ NodeJ (Message M)
      ReplicatedLogServiceAPI.QueryJ ReplicatedLogServiceAPI.ContextJ Nonce TaskJ Task PfxL :=
  { pfx0 := 0,
    Less := LessL,
    refst := refstL wf pcJ,
    refn := fun _ _ _ n => n,
    reftr := fun crypto codec st tr qy =>
      { first := keepT tr.abs, second := CGset wf pcJ codec (childPost crypto codec pcJ st tr qy) },
    measure := measureL wf pcJ,
    Invar := Invar wf pcJ }

def ImplParamsOkL (params : List (Option ReplicatedLogServiceAPI.ParametersJ)) : Prop :=
  ∃ aparams, params = ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams ∧
    ProofBuilder.Params.HonestQuorum aparams

noncomputable def lowerEdge (wf : Runtime.Message → Bool) (pp0 : ReplicatedLogServiceAPI.ParametersJ) :
    ProofBuilder.Edge Nonce PfxL (sigJ (PrePrivateCallJ M P1 P2 P4) P1 P2 P4 (Message M))
      (SigI M P1 P2 P4) :=
  { ref := lowerRef wf,
    cspec := { ParamsOk := LogServiceJoin.ParamsOk (P2 := P2) (Nonce := Nonce),
               vx := LogServiceJoin.spec },
    aspec := proofSpec wf,
    apcall := fun pc => pc,
    prog := { pp0 := pp0, pp := fun p => p, ctx := fun _ _ _ c => c, qy := fun _ _ q => q },
    ImplParamsOk := fun _ params => ImplParamsOkL params,
    cContextStep := LogServiceJoin.contextStep,
    aContextStep := contextStep wf }

theorem lower_step_view (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M)) (st : StateJ P1 P2 P4)
    (tr : TransitionC P1 P2 P4 Nonce) (w : Set (NodeID × NodeID))
    (qy : Option ReplicatedLogServiceAPI.QueryJ)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((J M P1 P2 P4 Nonce).Qyp crypto codec pcJ) st tr.base qy)
    (hcs : ProofBuilder.ContextStepAt (contextStep (M := M) (Nonce := Nonce) wf) crypto codec
      pcJ (istL wf pcJ codec st) { base := tr.base, abs := { first := keepT tr.abs, second := w } }) :
    ∃ (trL : TransitionJ P1 P2 P4 Nonce) (qyL : Option ReplicatedLogServiceAPI.QueryJ),
      rtrJ wf crypto codec trL qyL =
        { base := ProofBuilder.restrictTransition (fun _ _ _ c => c) crypto codec
            (J M P1 P2 P4 Nonce).ctx0 qy tr.base, abs := tr.abs } ∧
      ProofBuilder.QueryValidity crypto codec ((J M P1 P2 P4 Nonce).Qyp crypto codec pcJ)
        st trL.base qyL ∧
      (∀ a, AbstractReplicatedLogService.ContextStep (aState wf codec st)
        { base := trL.base, abs := a }) ∧
      (childPost crypto codec pcJ st tr qy) =
        nextState wf pcJ cparams crypto codec st trL (qyL) ∧
      ProofBuilder.QueryValidity crypto codec
        ((cVx (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Qyp crypto codec
          pcJ) st trL.base (qyL) := by
  obtain ⟨trL, qyL, heq, hqvL, hcsL⟩ :=
    ls_step_of wf pcJ crypto codec (istL wf pcJ codec st) tr w qy hqv hcs
  refine ⟨trL, qyL, heq, hqvL, hcsL, ?_, hqvL⟩
  show _ = ProofBuilder.next _ _ _ st (rtrJ wf crypto codec trL qyL)
  rw [heq]
  rfl

theorem lower_init (st : StateJ P1 P2 P4) (wf : Runtime.Message → Bool)
    (pcJ : PrePrivateCallJ M P1 P2 P4) (codec : Codec.Bytes (Message M)) :
    EpochsOk (P1 := P1) (istL wf pcJ codec st) := by
  rintro ⟨h, hl, hs⟩ e
  exact good_exists st e h ⟨by simpa [istL] using hl, hs⟩

end AbstractLogServiceChild
