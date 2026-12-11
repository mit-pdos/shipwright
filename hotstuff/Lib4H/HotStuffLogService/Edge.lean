import Lib4H.HotStuffLogService.AcceptPositionS

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical
open ReplicatedLogServiceRestriction (toPos posState)

namespace HotStuffLogServiceRestriction

variable {M CS P1 P2 Nonce O : Type}

structure MeasureP (M CS P1 P2 O : Type) where
  Less : Order.T O
  less_wf : Order.WellFounded Less
  pfx0 : O
  measure : PrePrivateCall M CS CL P1 P2 → Codec.Bytes (Message M CS CL) →
    AbstractReplicatedLogService.Task → State P1 P2 →
      O × ProofBuilder.AbstractTask Task
  extra : Assemble.AuxInv M CS P1 P2

abbrev EdgeP (M CS P1 P2 Nonce O : Type) := ProofBuilder.AbstractEdge
  (ExtraState P1 P2)
  (AExtraState P1 P2)
  (ExtraTransition P1 P2)
  (AExtraTransition P1 P2)
  Node
  AbstractReplicatedLogService.Node
  (Message M CS CL)
  Query
  ReplicatedLogServiceAPI.Context
  Nonce
  Task
  AbstractReplicatedLogService.Task
  O

noncomputable def refinementP (LP : MeasureP M CS P1 P2 O)
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (params : List (Option ImplParameters)) (_crypto : Cryptosystem Nonce) :
    EdgeP M CS P1 P2 Nonce O :=
  { pfx0 := LP.pfx0,
    Less := LP.Less,
    refst := interpretExtra pcall0 params,
    refn := interpretNodeP,
    reftr := fun crypto codec st tr qy =>
      interpretTransition wf pcall0 crypto codec st tr qy,
    measure := LP.measure pcall0,
    Invar := Assemble.InvarJ LP.extra wf pcall0 }

noncomputable def childProofSpec :
    ProofBuilder.Spec (sig M CS CL P1 P2) Nonce :=
  { ParamsOk := ChildParamsOk, vx := childSpec }

noncomputable def proofP (LP : MeasureP M CS P1 P2 O)
    (wf : Runtime.Message → Bool) :
    ProofBuilder.Edge Nonce O (sig M CS CL P1 P2)
      (AbstractReplicatedLogService.sig
        (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters)
        (Codec.Bytes (Message M CS CL) →
          AbstractReplicatedLogService.PrivateCall (Private P1 P2))
        (Private P1 P2) (Message M CS CL)) :=
  { ref := refinementP LP wf,
    cspec := childProofSpec,
    aspec := AbstractReplicatedLogService.proofSpec wf,
    apcall := interpretPrivateCallP wf,
    prog := HotStuffLogServiceImplementation.edge wf,
    ImplParamsOk := HotStuffLogServiceImplementation.implParamsOk,
    cContextStep := childContextStep,
    aContextStep := AbstractReplicatedLogService.contextStep }

def TaskCondP (LP : MeasureP M CS P1 P2 O) (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) : Prop :=
  let ee := refinementP LP wf pcall0 params crypto
  let cvx := childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
    (Nonce := Nonce)
  let avx := aVxP (M := M) (CS := CS) (P1 := P1) (P2 := P2) (Nonce := Nonce)
    wf
  ProofBuilder.TransparentSemiReducedConditionsTransitionTask crypto codec
    cvx.ctx0 (HotStuffLogServiceImplementation.context wf) ee.Invar ee.Less
    ee.refst ee.refn ee.reftr ee.measure (cvx.extra' crypto codec pcall0)
    (cvx.node' crypto codec pcall0) cvx.Tickp (cvx.Qyp crypto codec pcall0)
    (cvx.Fair crypto codec pcall0)
    (avx.Fair crypto codec (interpretPrivateCallP wf pcall0))
    (fun ast atr => AbstractReplicatedLogService.ContextStep ast atr)

abbrev CtxCoversP (LP : MeasureP M CS P1 P2 O) (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) : Prop :=
  Assemble.CtxCoversJ LP.extra wf pcall0 crypto codec

theorem proofP_okFor_of [DecidableEq (Message M CS CL)]
    (LP : MeasureP M CS P1 P2 O) (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes (Message M CS CL))
    (params : List (Option ImplParameters))
    (hk : Assemble.AuxKept (Nonce := Nonce) LP.extra wf)
    (htask : ImplParamsOk (crypto.directory addr) params →
      TaskCondP LP wf pcall0 params crypto codec)
    (hctx : ImplParamsOk (crypto.directory addr) params →
      CtxCoversP LP wf pcall0 crypto codec) :
    ProofBuilder.EdgeOkFor (proofP (Nonce := Nonce) LP wf) pcall0 crypto addr
      codec params := by
  intro hI
  have eP : ∀ st, ProofBuilder.semiInterpretStateExtra codec
      ((proofP (Nonce := Nonce) LP wf).ref pcall0 params crypto).refst
      ((proofP (Nonce := Nonce) LP wf).ref pcall0 params crypto).refn st =
      posState (aState pcall0 params codec st) :=
    fun st => aStateP_eq pcall0 params codec st
  obtain ⟨hpar, hL⟩ := Assemble.ledger_okFor_J LP.extra wf pcall0 crypto addr
    codec params hk (hctx hI) hI
  obtain ⟨-, hrel, hqcc, hqep, hcep, -, hS, hQ, hTr, hN, -, hCx⟩ := hL
  refine ⟨hpar, LP.less_wf, hrel, hqcc, hqep, hcep,
    ProofBuilder.queryValidCompatible_eq _, ?_, ?_, ?_, ?_, htask hI, ?_⟩
  ·
    intro st
    refine ⟨fun hi => ?_, fun _ => trivial⟩
    obtain ⟨hinv, hpub, hinit⟩ := (hS st).1 hi
    refine ⟨hinv, ?_⟩
    rw [eP]
    exact ⟨hpub, init_pos _ hinit⟩
  ·
    intro st id evt qy h
    have hold : HSLedgerLogService.QueryValid wf
        (interpretPrivateCall wf pcall0 codec) (aState pcall0 params codec st)
        id evt (HotStuffLogServiceImplementation.interface wf codec evt qy) :=
      hQ st id evt qy h
    show AbstractReplicatedLogService.QueryValid wf
      (interpretPrivateCallP wf pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec (interpretExtra pcall0 params)
        interpretNodeP st) id evt
      (HotStuffLogServiceImplementation.interface wf codec evt qy)
    rw [aStateP_eq]
    unfold AbstractReplicatedLogService.QueryValid
    unfold HSLedgerLogService.QueryValid at hold
    rw [show (posState (aState pcall0 params codec st)).nodes =
      (aState pcall0 params codec st).nodes.map (Option.map toPos) from rfl,
      ifHonest_map]
    rcases hn : (aState pcall0 params codec st).nodes[id]? with _ | _ | a
    · simp only [ifHonest, hn]
    · simp only [ifHonest, hn]
    simp only [ifHonest, hn] at hold ⊢
    obtain ⟨cn, hcn, rfl⟩ := (aState_honest pcall0 params codec st id a).1 hn
    exact queryValidHelper_pos wf _ _ _ id evt _ _ (h.1.1.2.2 id cn hcn) hold
      (fun chk => advance_at wf pcall0 params codec st id cn hcn evt chk)
  ·
    intro st tr qy h
    obtain ⟨hI', hqv, hcs⟩ := h
    have hcs' := (contextStepP_iff pcall0 params codec st _).1 hcs
    obtain ⟨hinv', heq⟩ := hTr st tr qy ⟨hI', hqv, hcs'⟩
    refine ⟨hinv', heq.trans ?_⟩
    show HSLedgerLogService.nextBase wf (interpretPrivateCall wf pcall0 codec)
        crypto (aState pcall0 params codec st) _ =
      AbstractReplicatedLogService.nextBase wf
        (interpretPrivateCallP wf pcall0 codec) crypto
        (ProofBuilder.semiInterpretStateExtra codec
          (interpretExtra pcall0 params) interpretNodeP st) _
    rw [aStateP_eq, nextBase_pos wf _ _ crypto _ _
      (stepFacts_of wf pcall0 crypto codec params st tr qy _ hI'.1 hqv)]
    rfl
  ·
    intro st tr qy id h
    obtain ⟨hI', hqv, hid, hids, hcs⟩ := h
    have hcs' := (contextStepP_iff pcall0 params codec st _).1 hcs
    have hold := hN st tr qy id ⟨hI', hqv, hid, hids, hcs'⟩
    have hhon : HonestNode (aState pcall0 params codec st).nodes id
        (interpretNode codec st id (st.nodes[id]!.get hids)) :=
      (aState_honest pcall0 params codec st id _).2
        ⟨_, honestNode_iff_get.2 ⟨⟨hid, hids⟩, rfl⟩, rfl⟩
    have hsf := stepFacts_of wf pcall0 crypto codec params st tr qy
      (interpretTransition wf pcall0 crypto codec st tr qy) hI'.1 hqv
    revert hold
    rcases tr with ⟨_ | ⟨dest, ctx, l⟩, abs⟩
    · intro hold
      exact congrArg toPos hold
    · intro hold
      dsimp only at hold ⊢
      refine (congrArg toPos hold).trans ?_
      have e := nextNode_pos wf _ (interpretPrivateCallP wf pcall0 codec) crypto
        _ _ id _ hhon hsf
      rw [← aStateP_eq] at e
      exact e
  ·
    intro st tr qy h
    obtain ⟨hI', hqv, hcs⟩ := h
    exact hCx st tr qy
      ⟨hI', hqv, (contextStepP_iff pcall0 params codec st _).1 hcs⟩

end HotStuffLogServiceRestriction
