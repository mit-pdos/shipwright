import Lib4H.HotStuffLogService.Transition
import Lib4H.HotStuffLogService.QueryCond
import Lib4H.HotStuffLogService.Equiv
import Lib4H.HotStuffLogService.Params
import Framework.Link.AbstractProof

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

variable {M CS P1 P2 Nonce : Type}

noncomputable def aContextStep : (aSig M CS CL P1 P2).ContextStep Nonce :=
  some fun _ _ _ ast atr => AbstractReplicatedLogService.ContextStep ast atr

abbrev EdgeInv (M CS P1 P2 Nonce : Type) :=
  Cryptosystem Nonce → Codec.Bytes (Message M CS CL) → State P1 P2 → Prop

noncomputable def refinementI (I : EdgeInv M CS P1 P2 Nonce)
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce) :
    Edge M CS CL P1 P2 Nonce :=
  { refinement wf pcall0 params crypto with Invar := I }

theorem state_conditionI (I : EdgeInv M CS P1 P2 Nonce)
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (params : List (Option ImplParameters))
    (hinit : ∀ st, ChildInit pcall0 st → InitLinked (Nonce := Nonce) pcall0 st →
      I crypto codec st) :
    let ee := refinementI I wf pcall0 params crypto
    let cvx := childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)
    let avx := aVx (M := M) (CS := CS) (P1 := P1) (P2 := P2) (Nonce := Nonce)
      wf
    let cparams :=
      ProofBuilder.mapParams HotStuffLogServiceImplementation.pp params
    ProofBuilder.TransparentSemiReducedConditionsState crypto codec ee.refst
      ee.refn ee.Invar (ProofBuilder.InitAt cparams (cvx.Init pcall0 cparams))
      (ProofBuilder.PublicInit params
        (avx.Init (interpretPrivateCall wf pcall0) params))
      cvx.Tickp avx.Tickp := by
  intro ee cvx avx cparams st
  refine ⟨fun hi => ?_, fun _ => trivial⟩
  have h := ((state_condition wf pcall0 crypto codec params) st).1 hi
  exact ⟨hinit st (childInit_of (Nonce := Nonce) pcall0 cparams hi)
    (initLinked_of pcall0 params hi), h.2⟩

theorem query_conditionI (I : EdgeInv M CS P1 P2 Nonce)
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (params : List (Option ImplParameters))
    (hI : ∀ st, I crypto codec st → Invar wf pcall0 crypto codec st) :
    let ee := refinementI I wf pcall0 params crypto
    let cvx := childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)
    let avx := aVx (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf
    ProofBuilder.TransparentSemiReducedConditionsQuery crypto codec ee.Invar
      (cvx.Qyp crypto codec pcall0)
      (avx.Qyp crypto codec (interpretPrivateCall wf pcall0)) ee.refst ee.refn
      (HotStuffLogServiceImplementation.interface wf) := by
  intro ee cvx avx st id evt qy h
  exact query_condition wf pcall0 crypto codec params st id evt qy
    ⟨hI st h.1, h.2⟩

theorem transition_conditionI (I : EdgeInv M CS P1 P2 Nonce)
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (params : List (Option ImplParameters))
    (hIL : ∀ st, I crypto codec st → InvarL wf pcall0 crypto codec st)
    (hkept : ∀ st tr qy, I crypto codec st →
      LogFacts.QV pcall0 crypto codec st tr qy →
      InvarAuthStep.TargetCtx st tr.base →
      I crypto codec (nextState wf pcall0 crypto codec st tr qy)) :
    ProofBuilder.TransparentSemiReducedConditionsTransition crypto
    codec (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).ctx0
    (HotStuffLogServiceImplementation.context wf)
    (refinementI I wf pcall0 params crypto).Invar
    (refinementI I wf pcall0 params crypto).refst
    (refinementI I wf pcall0 params crypto).refn
    (refinementI I wf pcall0 params crypto).reftr
    ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).extra' crypto codec pcall0)
    ((aVx (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf).extra' crypto codec (interpretPrivateCall wf pcall0))
    ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).node' crypto codec pcall0)
    (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).Tickp
    ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).Qyp crypto codec pcall0)
    (fun ast atr => AbstractReplicatedLogService.ContextStep ast atr) := by
  intro st tr qy h
  obtain ⟨hI', hqv, hctx⟩ := h
  have hT := InvarAuthStep.targetCtx_of wf pcall0 params crypto codec st _ hctx
  exact ⟨hkept st tr qy hI' hqv hT,
    (transition_condition wf pcall0 crypto codec params st tr qy
      ⟨hIL st hI', hqv, hctx⟩).2⟩

theorem conditionsI [DecidableEq (Message M CS CL)]
    (I : EdgeInv M CS P1 P2 Nonce)
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (params : List (Option ImplParameters))
    (hinit : ∀ st, ChildInit pcall0 st → InitLinked (Nonce := Nonce) pcall0 st →
      I crypto codec st)
    (hIL : ∀ st, I crypto codec st → InvarL wf pcall0 crypto codec st)
    (hkept : ∀ st tr qy, I crypto codec st →
      LogFacts.QV pcall0 crypto codec st tr qy →
      InvarAuthStep.TargetCtx st tr.base →
      I crypto codec (nextState wf pcall0 crypto codec st tr qy))
    (hPCv : CtxPrepareCovers wf crypto codec I)
    (hER : CtxEntryReached wf crypto codec I) :
    ProofBuilder.TransparentSemiReducedConditions crypto codec
      (refinementI I wf pcall0 params crypto)
      (HotStuffLogServiceImplementation.context wf)
      (HotStuffLogServiceImplementation.interface wf)
      (ProofBuilder.mapParams HotStuffLogServiceImplementation.pp params)
      params
      (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2) (Nonce := Nonce))
      pcall0
      (aVx (M := M) (CS := CS) (P1 := P1) (P2 := P2) (Nonce := Nonce) wf)
      (interpretPrivateCall wf pcall0)
      childContextStep aContextStep := by
  have hInv : ∀ st, I crypto codec st → Invar wf pcall0 crypto codec st :=
    fun st h => (hIL st h).1.1
  refine ⟨Orders.nat_spec, ProofBuilder.relation_eq, ctxCompat wf codec,
    qyPreserved wf codec, ctxPreserved wf codec,
    ProofBuilder.queryValidCompatible_eq _,
    state_conditionI I wf pcall0 crypto codec params hinit,
    query_conditionI I wf pcall0 crypto codec params hInv,
    transition_conditionI I wf pcall0 crypto codec params hIL hkept,
    NodeCond.node_condition wf pcall0 crypto codec params I hInv,
    fun atask => atask.elim, ?_⟩
  exact contextDischarge_gen wf pcall0 params crypto codec I
    (fun st h => ⟨(hIL st h).1.1, (hIL st h).1.2.1⟩)
    (fun st h => (hIL st h).1.2.2) hPCv hER

end HotStuffLogServiceRestriction
