import Lib4.EphemeralBroadcast.Extra

open Runtime (NodeID Time)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace EphemeralBroadcastRestriction

theorem measure_commit {P1 P2 P3 Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractEphemeralBroadcast.Task) (st : State P1 P2 P3)
    (h : (computeCommitSend st.nodes).isSome ∧
      UnanimousCommit st.nodes (computeCommitSend st.nodes).get!) :
    measure_ codec atask st =
      (0, .extraF (.commit { dest := atask.dest })) := by
  unfold measure_
  simp only [h, and_self, ↓reduceIte]

theorem measure_prepare {P1 P2 P3 Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractEphemeralBroadcast.Task) (st : State P1 P2 P3)
    (hc : ¬ ((computeCommitSend st.nodes).isSome ∧
      UnanimousCommit st.nodes (computeCommitSend st.nodes).get!))
    (h : (computePrepareSend st.nodes).isSome ∧
      UnanimousPrepare st.nodes (computePrepareSend st.nodes).get!) :
    measure_ codec atask st = (1 +
          (if SeqUtil.find (nodesCommitSendsNone st.nodes) <
          st.nodes.length then
        st.nodes.length - SeqUtil.find (nodesCommitSendsNone st.nodes) else 0),
       .extraF (.prepare
           { dest := SeqUtil.find (nodesCommitSendsNone st.nodes) })) := by
  unfold measure_
  simp only [hc, h, and_self, ↓reduceIte]

theorem measure_else {P1 P2 P3 Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractEphemeralBroadcast.Task) (st : State P1 P2 P3)
    (hc : ¬ ((computeCommitSend st.nodes).isSome ∧
      UnanimousCommit st.nodes (computeCommitSend st.nodes).get!))
    (h : ¬ ((computePrepareSend st.nodes).isSome ∧
      UnanimousPrepare st.nodes (computePrepareSend st.nodes).get!)) :
    measure_ codec atask st = (2 + st.nodes.length +
        (if SeqUtil.find (nodesPrepareSendsNone st.nodes) < st.nodes.length
        then st.nodes.length - SeqUtil.find
              (nodesPrepareSendsNone st.nodes) else 0), .extraF (.preprepare
           { dest := SeqUtil.find (nodesPrepareSendsNone st.nodes) })) := by
  unfold measure_
  simp only [hc, h, ↓reduceIte]

theorem not_fair_cond {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : AbstractEphemeralBroadcast.Task)
    (st : AbstractEphemeralBroadcast.State Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce)
    (h : ¬ AbstractEphemeralBroadcast.FairHelper pcall crypto
        codec task st tr) :
    task.dest < st.nodes.length ∧ st.nodes[task.dest]!.isSome ∧
    st.nodes[task.dest]!.get!.ccert.isNone ∧
      ¬ st.nodes[task.dest]!.get!.retired ∧ st.extra.send.isSome ∧
    st.extra.send.get!.2.isSome ∧ st.extra.deadline.isSome ∧ st.extra.pstable ∧
    st.stable ∧ (∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome →
      ¬ c.checkTimedOut () ∧ ¬ c.retire () ∧ ¬ st.nodes[d]!.get!.retired) := by
  rw [AbstractEphemeralBroadcast.fairHelper_old] at h
  unfold AbstractEphemeralBroadcast.FairProxy at h
  split_ifs at h with hd
  · simp only [not_imp] at h
    obtain ⟨⟨h1, h2, h2', h3, h4, h5, h6, h8, h9⟩, -⟩ := h
    refine ⟨hd.1, hd.2, h2, h2', h3, h4, h5, h6, h8, ?_⟩
    intro d c l hb hdd
    have h9' := of_decide_eq_true h9
    simp only [hb] at h9'
    exact h9' hdd
  · exact absurd trivial h

theorem interpretNodes_get {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (st : State P1 P2 P3) (i : Nat) (h : st.nodes[i]!.isSome) :
    (ProofBuilder.semiInterpretNodes interpretNode codec st)[i]!.get! =
      interpretNodeHelper st.nodes[i]!.get! := by
  rw [getElem!_interpretNodes]
  cases hn : st.nodes[i]! with
  | none => rw [hn] at h; cases h
  | some n => rfl

theorem interpretNodes_isSome {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (st : State P1 P2 P3) (i : Nat) :
    (ProofBuilder.semiInterpretNodes interpretNode codec st)[i]!.isSome =
      st.nodes[i]!.isSome := by
  rw [getElem!_interpretNodes]
  cases st.nodes[i]! <;> rfl

theorem restrict3_local {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : Context) (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce)
    (qy : Option Query) (d : Nat) (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l) :
    ∃ ctx : Context, (AbstractProtocol3.transition3 codec ctx0 st
        (⟨ProofBuilder.restrictTransition
          EphemeralBroadcastImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
              (ExtraTransition P1 P2 P3))).base =
        AbstractProtocol3.lockstep3 codec (.local_ d ctx l) ∧
      ∀ q, qy = some q → d < st.nodes.length ∧ st.nodes[d]!.isSome →
        ctx = EphemeralBroadcastImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c := by
  by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
  · refine ⟨match qy with
      | some q => EphemeralBroadcastImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c
      | none => ctx0, ?_, ?_⟩
    · simp
        only [AbstractProtocol3.transition3, AbstractProtocol3.wrapTransition,
        ProofBuilder.restrictTransition, hb, hd, and_self, ↓reduceIte]
      cases qy <;> rfl
    · intro q hq _; subst hq; rfl
  · refine ⟨ctx0, ?_, fun _ _ h => absurd h hd⟩
    simp only [AbstractProtocol3.transition3, AbstractProtocol3.wrapTransition,
      ProofBuilder.restrictTransition, hb]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hd)]

theorem restrict3_global {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : Context) (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce)
    (qy : Option Query)
    (g : EnumeratedNetwork.GlobalTransition) (hb : tr.base = .global g) :
      (AbstractProtocol3.transition3 codec ctx0 st
        (⟨ProofBuilder.restrictTransition
          EphemeralBroadcastImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
              (ExtraTransition P1 P2 P3))).base = .global g := by
  simp only [AbstractProtocol3.transition3, AbstractProtocol3.wrapTransition,
    ProofBuilder.restrictTransition, hb, AbstractProtocol3.lockstep3]

theorem unanimousCommit_next_latch {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome →
      ∃ q, qy = some q) (h : (computeCommitSend st.nodes).isSome ∧
      UnanimousCommit st.nodes (computeCommitSend st.nodes).get!) :
    (computeCommitSend (next pcall crypto codec ctx0 st tr qy).nodes).isSome ∧
      UnanimousCommit (next pcall crypto codec ctx0 st tr qy).nodes
        (computeCommitSend
            (next pcall crypto codec ctx0 st tr qy).nodes).get! := by
  have F := nextNodes_node_facts pcall crypto codec ctx0 st tr qy hq
  have hcs := computeCommitSend_next pcall crypto codec ctx0 st tr qy
    (fun i hi hn hs => (F i ⟨hi, hn⟩).2.1 hs) h.1
  rw [hcs]
  refine ⟨h.1, fun i hi => ?_⟩
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1] at hi ⊢
  have hi' : i < st.nodes.length ∧ st.nodes[i]!.isSome := by
    rw [nextNodes_length, nextNodes_isSome] at hi; exact hi
  obtain ⟨u1, u2⟩ := h.2 i hi'
  rw [(F i hi').2.1 u1]; exact ⟨u1, u2⟩

theorem unanimousPrepare_next_latch {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome →
      ∃ q, qy = some q) (h : (computePrepareSend st.nodes).isSome ∧
      UnanimousPrepare st.nodes (computePrepareSend st.nodes).get!) :
    (computePrepareSend (next pcall crypto codec ctx0 st tr qy).nodes).isSome ∧
      UnanimousPrepare (next pcall crypto codec ctx0 st tr qy).nodes
        (computePrepareSend
            (next pcall crypto codec ctx0 st tr qy).nodes).get! := by
  have F := nextNodes_node_facts pcall crypto codec ctx0 st tr qy hq
  have hcs := computePrepareSend_next pcall crypto codec ctx0 st tr qy
    (fun i hi hn hs => (F i ⟨hi, hn⟩).1 hs) h.1
  rw [hcs]
  refine ⟨h.1, fun i hi => ?_⟩
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1] at hi ⊢
  have hi' : i < st.nodes.length ∧ st.nodes[i]!.isSome := by
    rw [nextNodes_length, nextNodes_isSome] at hi; exact hi
  obtain ⟨u1, u2⟩ := h.2 i hi'
  rw [(F i hi').1 u1]; exact ⟨u1, u2⟩

theorem reachable_task_unanimousCommit {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (atask : AbstractEphemeralBroadcast.Task) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (id : NodeID)

    (h1 : Invar crypto codec st)
    (hnr : ¬ SomeRetired st.nodes)
    (hnret : match tr.base with
      | .local_ dest ctx _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome →
          ¬ ctx.retire () = true
      | .global _ => True)
    (h3 :
      let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
        (Nonce := Nonce)
      let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      ProofBuilder.QueryValidity crypto codec (AbstractProtocol3.QueryOk
            (spec1.Qyp crypto (AbstractProtocol3.codec1 codec) pcall0.pp)
            (spec2.Qyp crypto (AbstractProtocol3.codec2 codec) pcall0.p)
            (spec3.Qyp crypto (AbstractProtocol3.codec3 codec) pcall0.c)) st
          tr.base qy)
    (h5 : let csend := computeCommitSend st.nodes;
      csend.isSome ∧ UnanimousCommit st.nodes csend.get!) :
    let spec1 :=
        AbstractPreprepare.spec (Private := P1) (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩

    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let atr : AbstractEphemeralBroadcast.Transition (Private P1 P2 P3) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }

    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy

    let brtr :=
      ProofBuilder.restrictTransition EphemeralBroadcastImplementation.context
      crypto codec ctx0 qy tr.base
    let rtr :
        AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2 P3) :=
      { base := brtr, abs := tr.abs }

    let tickp := AbstractProtocol3.And_ spec1.Tickp spec2.Tickp spec3.Tickp
    let fair := AbstractProtocol3.Fair codec ctx0
          (spec1.Fair crypto (AbstractProtocol3.codec1 codec) pcall0.pp)
          (spec2.Fair crypto (AbstractProtocol3.codec2 codec) pcall0.p)
          (spec3.Fair crypto (AbstractProtocol3.codec3 codec) pcall0.c)

    let avv := interpretPrivateCall pcall0

    let (amu, ctask) := measure_ codec atask st
    let (amu', ctask') := measure_ codec atask st'

    AbstractEphemeralBroadcast.Fair (avv codec) crypto codec atask ast atr ∨
    amu' < amu ∨
    (¬ ProofBuilder.Fair tickp fair ctask st rtr ∧ amu = amu' ∧
      ctask = ctask') := by
  intro spec1 spec2 spec3 ctx0 ast atr pcall st' brtr rtr tickp fair avv
  obtain ⟨hcs, hcu⟩ := h5
  have hqs := queryValidity_some crypto codec _ st tr.base qy h3
  have h5' :=
      unanimousCommit_next_latch pcall crypto codec ctx0 st tr qy hqs ⟨hcs, hcu⟩
  rw [measure_commit codec atask st ⟨hcs, hcu⟩,
      measure_commit codec atask st' h5']
  dsimp only
  by_cases hF :
      AbstractEphemeralBroadcast.Fair (avv codec) crypto codec atask ast atr
  · exact Or.inl hF
  refine Or.inr (Or.inr ⟨fun hC => hF ?_, rfl, rfl⟩)
  change AbstractEphemeralVote.FairHelper
    (pcall0.c (AbstractProtocol3.codec3 codec)) crypto
    (AbstractProtocol3.codec3 codec) ⟨atask.dest⟩ (AbstractProtocol3.state3 st)
    (AbstractProtocol3.transition3 codec ctx0 st rtr) at hC
  have hni := h1.nodes
  have hlenA : ast.nodes.length = st.nodes.length :=
      ProofBuilder.semiInterpretNodes_spec _ _ _
  show AbstractEphemeralBroadcast.FairHelper (avv codec) crypto
      codec atask ast atr
  rw [AbstractEphemeralBroadcast.fairHelper_old]
  intro validLocal
  split
  swap
  · trivial
  rename_i hdv
  unfold AbstractEphemeralBroadcast.FairProxy
  intro node csend evt
  rintro ⟨-, hcc, -, -, -, hdl, hps, -, -⟩
  have hd : atask.dest < st.nodes.length ∧ st.nodes[atask.dest]!.isSome := by
    refine ⟨hlenA ▸ hdv.1, ?_⟩
    have h' : (ProofBuilder.semiInterpretNodes interpretNode codec
        st)[atask.dest]!.isSome := hdv.2
    rwa [interpretNodes_isSome] at h'
  have hnA : ast.nodes[atask.dest]!.get! =
      interpretNodeHelper st.nodes[atask.dest]!.get! :=
    interpretNodes_get codec st atask.dest hd.2
  have hcc' : st.nodes[atask.dest]!.get!.c.recv.isNone := by
    have h' : (ast.nodes[atask.dest]!.get!).ccert.isNone := hcc
    rw [hnA] at h'; exact h'
  have hcdl : st.extra.c.deadline.isSome := by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hdl
    obtain ⟨-, -,
        h3 | ⟨-, hn, -⟩ | ⟨-, hn, -⟩⟩ := interpretDeadline_some_cases _ _ _ w hw
    · rw [h3]; rfl
    · exact absurd ⟨hcs, hcu⟩ hn
    · exact absurd ⟨hcs, hcu⟩ hn
  have hpst : InterpretProtocolStableLive st :=
    (of_decide_eq_true hps : InterpretProtocolStable st).resolve_left hnr
  have hm3 : match (AbstractProtocol3.transition3 codec ctx0 st rtr).base with
      | .local_ dest ctx _ => dest = atask.dest → ¬ ctx.retire () = true
      | .global _ => True := by
    rcases hb : tr.base with g | ⟨d, c, l⟩
    · rw
        [show (AbstractProtocol3.transition3 codec ctx0 st rtr).base =
          .global g from
        restrict3_global crypto codec ctx0 st tr qy g hb]; trivial
    · obtain ⟨ctx, hrb, hctx⟩ :=
          restrict3_local crypto codec ctx0 st tr qy d c l hb
      obtain ⟨l', hl', -⟩ := lockstep3_local codec d ctx l
      rw [show (AbstractProtocol3.transition3 codec ctx0 st rtr).base =
           _ from hrb, hl']
      intro hdd
      subst hdd
      obtain ⟨q, hq, -⟩ :=
          queryOk_dest pcall0 crypto cparams codec st tr qy _ c l h3 hb hd
      rw [hctx q hq hd]
      have := hnret; rw [hb] at this; exact this hd
  have hC' := AbstractEphemeralVote.fairHelper_old hC
      ⟨show atask.dest < (AbstractProtocol3.nodes3 st.nodes).length by
      rw [← AbstractProtocol3.nodes3_spec]; exact hd.1,
    show (AbstractProtocol3.nodes3 st.nodes)[atask.dest]!.isSome by
      rw [getElem!_nodes3]; simpa using hd.2,
    show (AbstractProtocol3.nodes3 st.nodes)[atask.dest]!.get!.recv.isNone by
      rw [nodes3_get]; exact hcc',
    show (AbstractProtocol3.nodes3 st.nodes)[atask.dest]!.get!.retired =
        false by
      rw [nodes3_get]
      cases hr : st.nodes[atask.dest]!.get!.c.retired
      · rfl
      · exact absurd ⟨atask.dest, hd.1, hd.2, Or.inr (Or.inr hr)⟩ hnr,
    show (AbstractEphemeralVote.computeSend
        (AbstractProtocol3.nodes3 st.nodes)).isSome by
      rw [computeSend_nodes3]; exact hcs,
    show AbstractEphemeralVote.UnanimousSend (AbstractProtocol3.nodes3 st.nodes)
        (AbstractEphemeralVote.computeSend
            (AbstractProtocol3.nodes3 st.nodes)) by
      rw [AbstractEphemeralVote.unanimousSend_iff]
      intro i ⟨hi, his⟩
      rw [← AbstractProtocol3.nodes3_spec] at hi
      rw [getElem!_nodes3] at his
      have his' : st.nodes[i]!.isSome := by simpa using his
      rw [nodes3_get, computeSend_nodes3]
      obtain ⟨hu1, hu2⟩ := hcu i ⟨hi, his'⟩
      calc _ = some (st.nodes[i]!.get!.c.send.get!) :=
            (Option.some_get! _ hu1).symm
        _ = _ := by rw [hu2]; exact Option.some_get! _ hcs,
    hcdl, hpst.2.2.1, hm3⟩
  have hcs_eq : AbstractEphemeralBroadcast.computeCommitSend ast.nodes =
      computeCommitSend st.nodes := computeCommitSend_interpret codec st
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · have hrb :
        (AbstractProtocol3.transition3 codec ctx0 st rtr).base = .global g :=
      restrict3_global crypto codec ctx0 st tr qy g hb
    rw [hrb] at hC'
    exact hC'.elim
  obtain ⟨ctx, hrb, hctx⟩ := restrict3_local crypto codec ctx0 st tr qy d c l hb
  replace hrb : (AbstractProtocol3.transition3 codec ctx0 st rtr).base = _ :=
      hrb
  obtain ⟨l', hl', -⟩ := lockstep3_local codec d ctx l
  have hmv := hC'
  rw [hrb, hl'] at hC'
  cases l' with
  | interrupt => exact False.elim hC'.1
  | timeout t => exact False.elim hC'.1
  | message cr src m ps =>
  obtain ⟨-, -, hdd, hmv'⟩ := hC'
  replace hdd : d = atask.dest := hdd
  have hdA : atask.dest = d := hdd.symm
  rw [hdA] at hd hnA hcc'
  obtain ⟨-, -, hll⟩ :=
      lockstep3_message_inv codec d ctx l d ctx.c cr src m ps hl'
  obtain ⟨q, hq, -, -, -⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h3 hb hd
  have hctxq := hctx q hq hd
  subst hctxq
  unfold AbstractEphemeralVote.MessageVoteReceiveOk at hmv'
  rw [hrb, hl'] at hmv'
  have hacc0 : AbstractEphemeralVote.AcceptCertificateHelper
      (AbstractProtocol3.codec3 codec)
      (EphemeralBroadcastAPI.checkViewProof c.unseal_) pcall.c st.extra.c.priv
      (AbstractEphemeralVote.computeSend (AbstractProtocol3.nodes3 st.nodes))
      (AbstractProtocol3.nodes3 st.nodes).length
      (AbstractProtocol3.nodes3 st.nodes)[atask.dest]!.get!
      d m (EnumeratedNetwork.signMessages crypto ps src) := hmv'
  rw [computeSend_nodes3, ← AbstractProtocol3.nodes3_spec, nodes3_get, hdA]
      at hacc0
  have hatrb :
      atr.base = .local_ d c (.message cr src m ps) := by rw [← hll]; exact hb
  have he : evt = .message m (EnumeratedNetwork.signMessages crypto ps src) := by
    show EnumeratedNetwork.transitionEvent crypto atr.base = _
    rw [hatrb]; rfl
  rw [hll]
  refine ⟨trivial, hdd, ?_⟩
  unfold AbstractEphemeralBroadcast.CommitReceiveTransitionOk
  rw [he]
  have hph_eq : ∀ msg sigs,
      (avv codec).phase (EphemeralBroadcastAPI.checkViewProof c.unseal_)
      ast.extra.priv d msg sigs = interpretPhaseHelper codec pcall
        (EphemeralBroadcastAPI.checkViewProof c.unseal_)
          (interpretPrivate st) d msg sigs :=
    fun _ _ => rfl
  have hcsend : csend = computeCommitSend st.nodes := hcs_eq
  obtain ⟨mm, hm⟩ := decode3_commit codec m hacc0.2.1.1
  have hph := interpretPhase_commit codec pcall
    (EphemeralBroadcastAPI.checkViewProof c.unseal_) st d m _ hd hacc0
  refine ⟨by simp [hm], by rw [hcsend]; exact hacc0.1, ?_, ?_, ?_, ?_⟩
  · rw [hph_eq, hph]; trivial
  · rw [hph_eq, hph, hcsend]; exact hacc0.2.2.2.2.2
  · intro hv
    exfalso
    have hpv : st.nodes[d]!.get!.p.vproof.isSome := by
      rw [(hni d hd).vproofEq]; exact hacc0.2.2.1
    have hv' : (node.vproof).isNone := hv
    have hnv : node.vproof = st.nodes[d]!.get!.p.vproof := by
      show (ast.nodes[atask.dest]!.get!).vproof = _
      rw [hdA, hnA]; rfl
    rw [hnv] at hv'
    cases hx : st.nodes[d]!.get!.p.vproof
    · rw [hx] at hpv; exact absurd hpv (by simp)
    · rw [hx] at hv'; exact absurd hv' (by simp)
  · show (ast.nodes[atask.dest]!.get!).ccert.isNone
    rw [hdA, hnA]; exact hcc'

theorem restrict2_local {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : Context) (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce)
    (qy : Option Query) (d : Nat) (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l) :
    ∃ ctx : Context, (AbstractProtocol3.transition2 codec ctx0 st
        (⟨ProofBuilder.restrictTransition
          EphemeralBroadcastImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
              (ExtraTransition P1 P2 P3))).base =
        AbstractProtocol3.lockstep2 codec (.local_ d ctx l) ∧
      ∀ q, qy = some q → d < st.nodes.length ∧ st.nodes[d]!.isSome →
        ctx = EphemeralBroadcastImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c := by
  by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
  · refine ⟨match qy with
      | some q => EphemeralBroadcastImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c
      | none => ctx0, ?_, ?_⟩
    · simp
        only [AbstractProtocol3.transition2, AbstractProtocol3.wrapTransition,
        ProofBuilder.restrictTransition, hb, hd, and_self, ↓reduceIte]
      cases qy <;> rfl
    · intro q hq _; subst hq; rfl
  · refine ⟨ctx0, ?_, fun _ _ h => absurd h hd⟩
    simp only [AbstractProtocol3.transition2, AbstractProtocol3.wrapTransition,
      ProofBuilder.restrictTransition, hb]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hd)]

theorem restrict2_global {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : Context) (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce)
    (qy : Option Query)
    (g : EnumeratedNetwork.GlobalTransition) (hb : tr.base = .global g) :
      (AbstractProtocol3.transition2 codec ctx0 st
        (⟨ProofBuilder.restrictTransition
          EphemeralBroadcastImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
              (ExtraTransition P1 P2 P3))).base = .global g := by
  simp only [AbstractProtocol3.transition2, AbstractProtocol3.wrapTransition,
    ProofBuilder.restrictTransition, hb, AbstractProtocol3.lockstep2]

theorem nodesCommitSendsNone_at (nodes : List (Option Node)) (i : Nat)
    (hi : i < nodes.length) : (nodesCommitSendsNone nodes)[i]! =
      (nodes[i]!.isSome && nodes[i]!.get!.c.send.isNone) := by
  rw [getElem!_pos _ i (by simpa [nodesCommitSendsNone] using hi),
      getElem!_pos nodes i hi]
  simp [nodesCommitSendsNone, Dafny.Seq.getElem_gen]

theorem nodesPrepareSendsNone_at (nodes : List (Option Node)) (i : Nat)
    (hi : i < nodes.length) : (nodesPrepareSendsNone nodes)[i]! =
      (nodes[i]!.isSome && nodes[i]!.get!.p.send.isNone) := by
  rw [getElem!_pos _ i (by simpa [nodesPrepareSendsNone] using hi),
      getElem!_pos nodes i hi]
  simp [nodesPrepareSendsNone, Dafny.Seq.getElem_gen]

theorem find_mono (p p' : List Bool) (hl : p'.length = p.length)
    (h : ∀ i, i < p.length → p'[i]! = true → p[i]! = true) :
    SeqUtil.find p ≤ SeqUtil.find p' := by
  have h1 := SeqUtil.find_spec p
  have h2 := SeqUtil.find_spec p'
  by_cases hlt : SeqUtil.find p' < p'.length
  · have ht : p'[SeqUtil.find p']! = true := by
      rw [getElem!_pos p' _ hlt]; exact h2.2 hlt
    exact SeqUtil.find_le_of_getElem! p _ (by omega) (h _ (by omega) ht)
  · omega

theorem find_at (p : List Bool) (h : SeqUtil.find p < p.length) :
    p[SeqUtil.find p]! = true := by
  rw [getElem!_pos p _ h]; exact (SeqUtil.find_spec p).2 h

theorem commit_sends_none_next {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (i : Nat)
    (hi : i < st.nodes.length)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ∃ q, qy = some q) (h : (nodesCommitSendsNone
        (next pcall crypto codec ctx0 st tr qy).nodes)[i]! = true) :
    (nodesCommitSendsNone st.nodes)[i]! = true := by
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1] at h
  rw [nodesCommitSendsNone_at _ i (by rw [nextNodes_length]; exact hi),
      nextNodes_isSome] at h
  rw [nodesCommitSendsNone_at _ i hi]
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  by_contra hc
  have hs : st.nodes[i]!.get!.c.send.isSome := by
    cases hx : st.nodes[i]!.get!.c.send
    · rw [hx] at hc; exact absurd rfl hc
    · rfl
  have := h.2
  rw [(nextNodes_node_facts pcall crypto codec ctx0 st tr qy hq i
      ⟨hi, h.1⟩).2.1 hs] at this
  exact hc this

theorem prepare_sends_none_next {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (i : Nat)
    (hi : i < st.nodes.length)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ∃ q, qy = some q) (h : (nodesPrepareSendsNone
        (next pcall crypto codec ctx0 st tr qy).nodes)[i]! = true) :
    (nodesPrepareSendsNone st.nodes)[i]! = true := by
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1] at h
  rw [nodesPrepareSendsNone_at _ i (by rw [nextNodes_length]; exact hi),
      nextNodes_isSome] at h
  rw [nodesPrepareSendsNone_at _ i hi]
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  by_contra hc
  have hs : st.nodes[i]!.get!.p.send.isSome := by
    cases hx : st.nodes[i]!.get!.p.send
    · rw [hx] at hc; exact absurd rfl hc
    · rfl
  have := h.2
  rw [(nextNodes_node_facts pcall crypto codec ctx0 st tr qy hq i
      ⟨hi, h.1⟩).1 hs] at this
  exact hc this

theorem find_before (p : List Bool) (i : Nat) (h : i < SeqUtil.find p) :
    p[i]! = false := by
  have hl := (SeqUtil.find_spec p).1
  rw [getElem!_pos p i (by omega)]
  exact SeqUtil.find_at p i h

theorem unanimousCommit_of_all {P1 P2 P3 Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State P1 P2 P3) (h1 : Invar crypto codec st)
    (hall : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
        st.nodes[i]!.get!.c.send.isSome) : (computeCommitSend st.nodes).isSome ∧
      UnanimousCommit st.nodes (computeCommitSend st.nodes).get! := by
  have hni := h1.nodes
  have hsm := h1.honest
  have hpos :
      Partition.count (AbstractEphemeralBroadcast.seqHonest st.nodes) > 0 := by
    exact hsm
  have hall' : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
      st.nodes[i]!.get!.c.send = some (computePrepareSend st.nodes).get! := by
    intro i hi hs
    have hcs := hall i hi hs
    obtain ⟨-, he⟩ := (hni i ⟨hi, hs⟩).cSendQuorum hcs
    rw [← Option.some_get! _ hcs, he]
  have hcv : computeCommitSend st.nodes =
      some (computePrepareSend st.nodes).get! := by
    rw [computeCommitSend_by]
    exact computeSendBy_unanimous (·.c.send) st.nodes _ hall' hpos
  rw [hcv]
  refine ⟨rfl, fun i hi => ?_⟩
  rw [hall' i hi.1 hi.2]
  exact ⟨rfl, rfl⟩

theorem reachable_task_unanimousPrepare {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (atask : AbstractEphemeralBroadcast.Task) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (id : NodeID)

    (hok : Sane st)
    (hnr : ¬ SomeRetired st.nodes)
    (hnret : match tr.base with
      | .local_ dest ctx _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome →
          ¬ ctx.retire () = true
      | .global _ => True)
    (h3 :
      let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
        (Nonce := Nonce)
      let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      ProofBuilder.QueryValidity crypto codec (AbstractProtocol3.QueryOk
            (spec1.Qyp crypto (AbstractProtocol3.codec1 codec) pcall0.pp)
            (spec2.Qyp crypto (AbstractProtocol3.codec2 codec) pcall0.p)
            (spec3.Qyp crypto (AbstractProtocol3.codec3 codec) pcall0.c)) st
          tr.base qy)
    (h4 :
      let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
        (Nonce := Nonce)
      let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
      let st' := next (applyCodec pcall0 codec) crypto codec ctx0 st tr qy
      Invar crypto codec st' ∧
      InterpretProtocolStableNodes st'.nodes)
    (h5 : let csend := computeCommitSend st.nodes;
      ¬ (csend.isSome ∧ UnanimousCommit st.nodes csend.get!))
    (h6 : let psend := computePrepareSend st.nodes;
      psend.isSome ∧ UnanimousPrepare st.nodes psend.get!) :
    let spec1 :=
        AbstractPreprepare.spec (Private := P1) (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩

    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let atr : AbstractEphemeralBroadcast.Transition (Private P1 P2 P3) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }

    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy

    let brtr :=
      ProofBuilder.restrictTransition EphemeralBroadcastImplementation.context
      crypto codec ctx0 qy tr.base
    let rtr :
        AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2 P3) :=
      { base := brtr, abs := tr.abs }

    let tickp := AbstractProtocol3.And_ spec1.Tickp spec2.Tickp spec3.Tickp
    let fair := AbstractProtocol3.Fair codec ctx0
          (spec1.Fair crypto (AbstractProtocol3.codec1 codec) pcall0.pp)
          (spec2.Fair crypto (AbstractProtocol3.codec2 codec) pcall0.p)
          (spec3.Fair crypto (AbstractProtocol3.codec3 codec) pcall0.c)

    let avv := interpretPrivateCall pcall0

    let (amu, ctask) := measure_ codec atask st
    let (amu', ctask') := measure_ codec atask st'

    AbstractEphemeralBroadcast.Fair (avv codec) crypto codec atask ast atr ∨
    amu' < amu ∨
    (¬ ProofBuilder.Fair tickp fair ctask st rtr ∧ amu = amu' ∧
      ctask = ctask') := by
  intro spec1 spec2 spec3 ctx0 ast atr pcall st' brtr rtr tickp fair avv
  by_cases hF :
      AbstractEphemeralBroadcast.Fair (avv codec) crypto codec atask ast atr
  · exact Or.inl hF
  obtain ⟨-, -, -, -, -, -, hdl, hps, -, -⟩ := not_fair_cond _ _ _ _ _ _ hF
  have hpst : InterpretProtocolStableLive st :=
    (of_decide_eq_true hps : InterpretProtocolStable st).resolve_left hnr
  have hqs := queryValidity_some crypto codec _ st tr.base qy h3
  have hlen' : st'.nodes.length = st.nodes.length := by
    show (next pcall crypto codec ctx0 st tr qy).nodes.length = _
    rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1, nextNodes_length]
  by_cases hc' : (computeCommitSend st'.nodes).isSome ∧
      UnanimousCommit st'.nodes (computeCommitSend st'.nodes).get!
  · rw [measure_prepare codec atask st h5 h6,
        measure_commit codec atask st' hc']
    dsimp only
    right; left; omega
  have hp' :=
      unanimousPrepare_next_latch pcall crypto codec ctx0 st tr qy hqs h6
  rw [measure_prepare codec atask st h5 h6, measure_prepare codec
      atask st' hc' hp']
  dsimp only
  right
  rw [hlen']
  have hlc : (nodesCommitSendsNone st.nodes).length = st.nodes.length :=
    (nodesCommitSendsNone_spec _).symm
  have hlc' : (nodesCommitSendsNone st'.nodes).length = st.nodes.length := by
    rw [← nodesCommitSendsNone_spec, hlen']
  have hc0 : SeqUtil.find (nodesCommitSendsNone st.nodes) <
      st.nodes.length := by
    by_contra hge
    apply h5
    apply unanimousCommit_of_all crypto codec st hok
    intro i hi hs
    have hf := find_before (nodesCommitSendsNone st.nodes) i (by omega)
    rw [nodesCommitSendsNone_at _ i hi, hs] at hf
    simpa using hf
  have hmono : SeqUtil.find (nodesCommitSendsNone st.nodes) ≤
      SeqUtil.find (nodesCommitSendsNone st'.nodes) :=
    find_mono _ _ (by rw [hlc, hlc'])
      (fun i hi h => commit_sends_none_next pcall crypto codec ctx0 st tr qy i
        (by omega) hqs h)
  by_cases heq : SeqUtil.find (nodesCommitSendsNone st'.nodes) =
      SeqUtil.find (nodesCommitSendsNone st.nodes)
  swap
  · left
    have : SeqUtil.find (nodesCommitSendsNone st.nodes) <
        SeqUtil.find (nodesCommitSendsNone st'.nodes) :=
          lt_of_le_of_ne hmono (Ne.symm heq)
    split_ifs <;> omega
  right
  refine ⟨?_, by rw [heq], by rw [heq]⟩
  intro hC
  set cid0 := SeqUtil.find (nodesCommitSendsNone st.nodes) with hcid0
  change AbstractEphemeralVote.FairHelper
    (pcall0.p (AbstractProtocol3.codec2 codec)) crypto
    (AbstractProtocol3.codec2 codec) ⟨cid0⟩ (AbstractProtocol3.state2 st)
    (AbstractProtocol3.transition2 codec ctx0 st rtr) at hC
  have hct : (nodesCommitSendsNone st.nodes)[cid0]! = true :=
      find_at _ (by omega)
  rw [nodesCommitSendsNone_at _ _ hc0] at hct
  simp only [Bool.and_eq_true] at hct
  obtain ⟨hcs0, hcn0⟩ := hct
  have hd : cid0 < st.nodes.length ∧ st.nodes[cid0]!.isSome := ⟨hc0, hcs0⟩
  have hpr0 : st.nodes[cid0]!.get!.p.recv.isNone := by
    cases hx : st.nodes[cid0]!.get!.p.recv
    · rfl
    · have := (hpst.2.2.2.1 cid0 hd).2 (by rw [hx]; rfl)
      rw [this] at hcn0; exact absurd hcn0 (by simp)
  have hpdl : st.extra.p.deadline.isSome := by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hdl
    obtain ⟨-, -, h3' | ⟨-, -, p, hp, -⟩ | ⟨-, -, -, hn6, -⟩⟩ :=
      interpretDeadline_some_cases _ _ _ w hw
    · exfalso; apply h5
      have := hok.cDeadline (by rw [h3']; rfl)
      exact ⟨this.2.2.2.1, this.2.2.2.2⟩
    · rw [hp]; rfl
    · exact absurd h6 hn6
  have hm2 : match (AbstractProtocol3.transition2 codec ctx0 st rtr).base with
      | .local_ dest ctx _ => dest = cid0 → ¬ ctx.retire () = true
      | .global _ => True := by
    rcases hb : tr.base with g | ⟨d, c, l⟩
    · rw
        [show (AbstractProtocol3.transition2 codec ctx0 st rtr).base =
          .global g from
        restrict2_global crypto codec ctx0 st tr qy g hb]; trivial
    · obtain ⟨ctx, hrb, hctx⟩ :=
          restrict2_local crypto codec ctx0 st tr qy d c l hb
      obtain ⟨l', hl', -⟩ := lockstep2_local codec d ctx l
      rw [show (AbstractProtocol3.transition2 codec ctx0 st rtr).base =
           _ from hrb, hl']
      intro hdd
      subst hdd
      obtain ⟨q, hq, -⟩ :=
          queryOk_dest pcall0 crypto cparams codec st tr qy _ c l h3 hb hd
      rw [hctx q hq hd]
      have := hnret; rw [hb] at this; exact this hd
  have hC' := AbstractEphemeralVote.fairHelper_old hC
      ⟨show cid0 < (AbstractProtocol3.nodes2 st.nodes).length by
      rw [← AbstractProtocol3.nodes2_spec]; exact hd.1,
    show (AbstractProtocol3.nodes2 st.nodes)[cid0]!.isSome by
      rw [getElem!_nodes2]; simpa using hd.2,
    show (AbstractProtocol3.nodes2 st.nodes)[cid0]!.get!.recv.isNone by
      rw [nodes2_get]; exact hpr0,
    show (AbstractProtocol3.nodes2 st.nodes)[cid0]!.get!.retired = false by
      rw [nodes2_get]
      cases hr : st.nodes[cid0]!.get!.p.retired
      · rfl
      · exact absurd ⟨cid0, hd.1, hd.2, Or.inr (Or.inl hr)⟩ hnr,
    show (AbstractEphemeralVote.computeSend
        (AbstractProtocol3.nodes2 st.nodes)).isSome by
      rw [computeSend_nodes2]; exact h6.1,
    show AbstractEphemeralVote.UnanimousSend (AbstractProtocol3.nodes2 st.nodes)
        (AbstractEphemeralVote.computeSend
            (AbstractProtocol3.nodes2 st.nodes)) by
      rw [AbstractEphemeralVote.unanimousSend_iff]
      intro i ⟨hi, his⟩
      rw [← AbstractProtocol3.nodes2_spec] at hi
      rw [getElem!_nodes2] at his
      have his' : st.nodes[i]!.isSome := by simpa using his
      rw [nodes2_get, computeSend_nodes2]
      obtain ⟨hu1, hu2⟩ := h6.2 i ⟨hi, his'⟩
      calc _ = some (st.nodes[i]!.get!.p.send.get!) :=
            (Option.some_get! _ hu1).symm
        _ = _ := by rw [hu2]; exact Option.some_get! _ h6.1,
    hpdl, hpst.2.1, hm2⟩
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · have hrb :
        (AbstractProtocol3.transition2 codec ctx0 st rtr).base = .global g :=
      restrict2_global crypto codec ctx0 st tr qy g hb
    rw [hrb] at hC'
    exact hC'.elim
  obtain ⟨ctx, hrb, hctx⟩ := restrict2_local crypto codec ctx0 st tr qy d c l hb
  replace hrb : (AbstractProtocol3.transition2 codec ctx0 st rtr).base = _ :=
      hrb
  obtain ⟨l', hl', -⟩ := lockstep2_local codec d ctx l
  rw [hrb, hl'] at hC'
  cases l' with
  | interrupt => exact False.elim hC'.1
  | timeout t => exact False.elim hC'.1
  | message cr src m ps =>
  obtain ⟨-, -, hdd, hmv'⟩ := hC'
  replace hdd : d = cid0 := hdd
  obtain ⟨-, -, hll⟩ :=
      lockstep2_message_inv codec d ctx l d ctx.p cr src m ps hl'
  rw [← hdd] at hd
  obtain ⟨q, hq, -, hq2, -⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h3 hb hd
  have hctxq := hctx q hq hd
  subst hctxq
  unfold AbstractEphemeralVote.MessageVoteReceiveOk at hmv'
  rw [hrb, hl'] at hmv'
  have hacc0 : AbstractEphemeralVote.AcceptCertificateHelper
      (AbstractProtocol3.codec2 codec)
      (EphemeralBroadcastAPI.checkViewProof c.unseal_) pcall.p st.extra.p.priv
      (AbstractEphemeralVote.computeSend (AbstractProtocol3.nodes2 st.nodes))
      (AbstractProtocol3.nodes2 st.nodes).length
      (AbstractProtocol3.nodes2 st.nodes)[cid0]!.get!
      d m (EnumeratedNetwork.signMessages crypto ps src) := hmv'
  rw [computeSend_nodes2, ← AbstractProtocol3.nodes2_spec, nodes2_get, ← hdd]
      at hacc0
  have hb2 : (transition2 crypto codec tr ctx0 (some q)).base =
      .local_ d (EphemeralBroadcastImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c).p
          (.message cr src m ps) := by
    rw [transition2_local crypto codec tr ctx0 q d c l hb]
    exact hl'
  have hcert := hq2.2.2.2.2.2.2.2.2.2.1 d m (EnumeratedNetwork.signMessages crypto ps src)
    hacc0.2.1.2.2.1 hacc0.2.2.2.2.1
  have hrec := vote_nextNodeLocal_recv_accept pcall.p crypto
    (AbstractProtocol3.codec2 codec)
    (computePrepareSend st.nodes) st.extra.p st.nodes.length st.time
    (transition2 crypto codec tr ctx0 (some q)) st.nodes[d]!.get!.p
    (fun hr => by
      have hr' := (transition2_retiring crypto codec tr ctx0 q d c _ st hb).1 hr
      unfold RetiringStep at hr'; rw [hb] at hr'
      have := hnret; rw [hb] at this; exact this hd hr'.1)
    d _ cr src m ps
    hb2 hacc0 hcert
  have hR : st'.nodes[d]! = some ⟨
        AbstractPreprepare.nextNodeLocal crypto codec pcall.pp st.extra.pp
          (decide (LeaderOkC st)) (leader st) st.time
          (transition1 crypto codec tr ctx0 (some q)) st.nodes[d]!.get!.pp,
        AbstractEphemeralVote.nextNodeLocal pcall.p crypto
          (AbstractProtocol3.codec2 codec) (computePrepareSend st.nodes)
            st.extra.p st.nodes.length
          st.time (transition2 crypto codec tr ctx0 (some q))
            st.nodes[d]!.get!.p,
        AbstractEphemeralVote.nextNodeLocal pcall.c crypto
          (AbstractProtocol3.codec3 codec) (computeCommitSend st.nodes)
            st.extra.c st.nodes.length
          st.time (transition3 crypto codec tr ctx0 (some q))
            st.nodes[d]!.get!.c⟩ := by
    show (next pcall crypto codec ctx0 st tr qy).nodes[d]! = _
    rw [hq, (next_nodes_extra pcall crypto codec ctx0 st tr (some q)).1,
      nextNodes_local pcall crypto codec ctx0 st tr (some q) d c l hb
        hd, getElem!_def,
      List.getElem?_set_self hd.1]
  have hd' : d < st'.nodes.length ∧ st'.nodes[d]!.isSome := by
    rw [hlen', hR]; exact ⟨hd.1, rfl⟩
  have hrs : st'.nodes[d]!.get!.p.recv.isSome := by
    rw [hR, Option.get!_some]
    show (AbstractEphemeralVote.nextNodeLocal _ _ _ _ _ _ _ _ _).recv.isSome
    rw [hrec]; rfl
  have hsend' := (h4.2 d hd').2 hrs
  have hct' : (nodesCommitSendsNone st'.nodes)[SeqUtil.find
      (nodesCommitSendsNone st'.nodes)]! =
      true := find_at _ (by rw [hlc']; omega)
  rw [heq, ← hdd, nodesCommitSendsNone_at _ _ hd'.1, hsend'] at hct'
  simp at hct'

theorem restrict1_local {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : Context) (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce)
    (qy : Option Query) (d : Nat) (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l) :
    ∃ ctx : Context, (AbstractProtocol3.transition1 codec ctx0 st
        (⟨ProofBuilder.restrictTransition
          EphemeralBroadcastImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
              (ExtraTransition P1 P2 P3))).base =
        AbstractProtocol3.lockstep1 codec (.local_ d ctx l) ∧
      ∀ q, qy = some q → d < st.nodes.length ∧ st.nodes[d]!.isSome →
        ctx = EphemeralBroadcastImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c := by
  by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
  · refine ⟨match qy with
      | some q => EphemeralBroadcastImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c
      | none => ctx0, ?_, ?_⟩
    · simp
        only [AbstractProtocol3.transition1, AbstractProtocol3.wrapTransition,
        ProofBuilder.restrictTransition, hb, hd, and_self, ↓reduceIte]
      cases qy <;> rfl
    · intro q hq _; subst hq; rfl
  · refine ⟨ctx0, ?_, fun _ _ h => absurd h hd⟩
    simp only [AbstractProtocol3.transition1, AbstractProtocol3.wrapTransition,
      ProofBuilder.restrictTransition, hb]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hd)]

theorem restrict1_global {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : Context) (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce)
    (qy : Option Query)
    (g : EnumeratedNetwork.GlobalTransition) (hb : tr.base = .global g) :
      (AbstractProtocol3.transition1 codec ctx0 st
        (⟨ProofBuilder.restrictTransition
          EphemeralBroadcastImplementation.context crypto codec
          ctx0 qy tr.base, tr.abs⟩ : AbstractNetwork.Transition Context Nonce
              (ExtraTransition P1 P2 P3))).base = .global g := by
  simp only [AbstractProtocol3.transition1, AbstractProtocol3.wrapTransition,
    ProofBuilder.restrictTransition, hb, AbstractProtocol3.lockstep1]

theorem lockstep1_message_inv {M1 M2 M3 C1 C2 C3 Nonce : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (d : Nat)
    (ctx : JoinProgram3.X3 C1 C2 C3)
    (l : EnumeratedNetwork.LocalTransition Nonce) (d' : Nat) (ctx' : C1)
    (cr : Time) (src : NodeID) (m : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (h : AbstractProtocol3.lockstep1 codec (.local_ d ctx l) = .local_ d' ctx'
        (.message cr src m ps)) :
    d' = d ∧ ctx' = ctx.pp ∧ l = .message cr src m ps := by
  unfold AbstractProtocol3.lockstep1 at h
  cases l with
  | message => dsimp only at h; split_ifs at h <;> simp_all
  | _ => simp_all

theorem unanimousPrepare_of_all {P1 P2 P3 Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State P1 P2 P3)
    (h1 : Invar crypto codec st) (hsend : st.extra.pp.send.isSome)
    (hall : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
        st.nodes[i]!.get!.p.send.isSome) :
    (computePrepareSend st.nodes).isSome ∧
      UnanimousPrepare st.nodes (computePrepareSend st.nodes).get! := by
  have hall' : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
      st.nodes[i]!.get!.p.send = some st.extra.pp.send.get!.1 := by
    intro i hi hs
    have hps := hall i hi hs
    rw [← Option.some_get! _ hps, (h1.ctxNodes i ⟨hi, hs⟩).pSendProposal
        ⟨h1.ppSendLeader hsend, hsend, hps⟩]
  have hpv : computePrepareSend st.nodes = some st.extra.pp.send.get!.1 :=
    computeSendBy_unanimous (·.p.send) st.nodes _ hall' h1.honest
  rw [hpv]
  refine ⟨rfl, fun i hi => ?_⟩
  rw [hall' i hi.1 hi.2]
  exact ⟨rfl, rfl⟩

theorem reachable_task {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (atask : AbstractEphemeralBroadcast.Task) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (id : NodeID)

    (hok : Sane st)
    (hbcs : BroadcastContextStep codec st tr)
    (h3 :
      let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
        (Nonce := Nonce)
      let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      ProofBuilder.QueryValidity crypto codec (AbstractProtocol3.QueryOk
            (spec1.Qyp crypto (AbstractProtocol3.codec1 codec) pcall0.pp)
            (spec2.Qyp crypto (AbstractProtocol3.codec2 codec) pcall0.p)
            (spec3.Qyp crypto (AbstractProtocol3.codec3 codec) pcall0.c)) st
          tr.base qy)
    (h4 :
      let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
        (Nonce := Nonce)
      let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
      let st' := next (applyCodec pcall0 codec) crypto codec ctx0 st tr qy
      Invar crypto codec st') :
    let spec1 :=
        AbstractPreprepare.spec (Private := P1) (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩

    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let atr : AbstractEphemeralBroadcast.Transition (Private P1 P2 P3) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }

    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy

    let brtr :=
      ProofBuilder.restrictTransition EphemeralBroadcastImplementation.context
      crypto codec ctx0 qy tr.base
    let rtr :
        AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2 P3) :=
      { base := brtr, abs := tr.abs }

    let tickp := AbstractProtocol3.And_ spec1.Tickp spec2.Tickp spec3.Tickp
    let fair := AbstractProtocol3.Fair codec ctx0
          (spec1.Fair crypto (AbstractProtocol3.codec1 codec) pcall0.pp)
          (spec2.Fair crypto (AbstractProtocol3.codec2 codec) pcall0.p)
          (spec3.Fair crypto (AbstractProtocol3.codec3 codec) pcall0.c)

    let avv := interpretPrivateCall pcall0

    let (amu, ctask) := measure_ codec atask st
    let (amu', ctask') := measure_ codec atask st'

    AbstractEphemeralBroadcast.Fair (avv codec) crypto codec atask ast atr ∨
    amu' < amu ∨
    (¬ ProofBuilder.Fair tickp fair ctask st rtr ∧ amu = amu' ∧
      ctask = ctask') := by
  have hlatch : LatchStep st tr := hbcs.1
  intro spec1 spec2 spec3 ctx0 ast atr pcall st' brtr rtr tickp fair avv
  by_cases hF :
      AbstractEphemeralBroadcast.Fair (avv codec) crypto codec atask ast atr
  · exact Or.inl hF
  obtain ⟨-, -, -, -, hsnd, hsnd2, hdl, hps, -, hvl⟩ :=
      not_fair_cond _ _ _ _ _ _ hF
  have hlenA : ast.nodes.length = st.nodes.length :=
      ProofBuilder.semiInterpretNodes_spec _ _ _
  have hqs := queryValidity_some crypto codec _ st tr.base qy h3
  have hnr : ¬ SomeRetired st.nodes := by
    intro hsr
    have hdl' : (interpretDeadline st.delay st.extra st.nodes).isSome := hdl
    unfold interpretDeadline at hdl'
    simp only [hsr, ↓reduceIte] at hdl'
    split_ifs at hdl' <;> simp at hdl'
  have hnret : match tr.base with
      | .local_ dest ctx _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome →
                               ¬ ctx.retire () = true
      | .global _ => True := by
    rcases hb : tr.base with g | ⟨d, c, l⟩
    · trivial
    · intro hd
      exact (hvl d c l hb ⟨by rw [hlenA]; exact hd.1, by
        show (ProofBuilder.semiInterpretNodes interpretNode codec st)[d]!.isSome
        rw [interpretNodes_isSome]; exact hd.2⟩).2.1
  have hnrs : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ¬ RetiringStep st tr := by
    intro d c l hb hd hr
    unfold RetiringStep at hr; rw [hb] at hr
    have := hnret; rw [hb] at this; exact this hd hr.1
  have hnr' : ¬ SomeRetired st'.nodes := by
    rintro ⟨i, hi1, hi2, hi3⟩
    have hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr qy :=
      (next_nodes_extra pcall crypto codec ctx0 st tr qy).1
    rw [hN] at hi1 hi2 hi3
    rw [nextNodes_length] at hi1
    rw [nextNodes_isSome] at hi2
    rcases nextNodes_getElem! pcall crypto codec ctx0 st tr qy
        i with he | ⟨c, l, hb, hd, -, -⟩
    · rw [he] at hi3; exact hnr ⟨i, hi1, hi2, hi3⟩
    · have := ((nextNodes_node_facts pcall crypto codec ctx0 st tr qy hqs i
        ⟨hi1, hi2⟩).2.2.2 (hnrs i c l hb ⟨hi1, hi2⟩)).1 hi3
      exact hnr ⟨i, hi1, hi2, this⟩
  have hpst : InterpretProtocolStableLive st :=
    (of_decide_eq_true hps : InterpretProtocolStable st).resolve_left hnr
  have hlen' : st'.nodes.length = st.nodes.length := by
    show (next pcall crypto codec ctx0 st tr qy).nodes.length = _
    rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1, nextNodes_length]
  have hPS' : InterpretProtocolStableNodes st'.nodes := by
    rcases hb : tr.base with g | ⟨d, c, l⟩
    · exact protocolStable_nodes_next pcall0 crypto cparams codec
        st tr qy hok h3 (by rw [hb]; trivial) hpst.2.2.2.1 hbcs hnr
          (by unfold RetiringStep; rw [hb]; exact fun h => h)
    · by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
      · have hto := (hvl d c l hb ⟨by rw [hlenA]; exact hd.1, by
          show (ProofBuilder.semiInterpretNodes
                                       interpretNode codec st)[d]!.isSome
          rw [interpretNodes_isSome]; exact hd.2⟩)
        exact protocolStable_nodes_next pcall0 crypto cparams
          codec st tr qy hok h3
          (by rw [hb]; exact hto.1) hpst.2.2.2.1 hbcs hnr (hnrs d c l hb hd)
      · have : st'.nodes = st.nodes := by
          show (next pcall crypto codec ctx0 st tr qy).nodes = _
          rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1,
            nextNodes_noop pcall crypto codec ctx0 st tr qy
              (by rw [hb]; exact hd)]
        rw [this]; exact hpst.2.2.2.1
  by_cases hcU : (computeCommitSend st.nodes).isSome ∧
      UnanimousCommit st.nodes (computeCommitSend st.nodes).get!
  · exact reachable_task_unanimousCommit pcall0 crypto cparams codec atask st tr
      qy id hok hnr hnret h3 hcU
  by_cases hpU : (computePrepareSend st.nodes).isSome ∧
      UnanimousPrepare st.nodes (computePrepareSend st.nodes).get!
  · exact reachable_task_unanimousPrepare pcall0 crypto cparams codec atask st
      tr qy id hok hnr hnret h3 ⟨h4, hPS'⟩ hcU hpU
  have hpps : st.extra.pp.send.isSome :=
      (interpretSend_proof st).1 ⟨hsnd, hsnd2⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hdl
  obtain ⟨-, hlead, hdcase⟩ := interpretDeadline_some_cases _ _ _ w hw
  have hlead' : EphemeralBroadcastRestriction.leader st < st.nodes.length ∧
      st.nodes[EphemeralBroadcastRestriction.leader st]!.isSome := hlead
  have hppdl : st.extra.pp.deadline.isSome := by
    rcases hdcase with h3' | ⟨-, -, p, hp, -⟩ | ⟨-, -, -, -, pp, hpp, -⟩
    · exfalso; apply hcU
      have := hok.cDeadline (by rw [h3']; rfl)
      exact ⟨this.2.2.2.1, this.2.2.2.2⟩
    · exfalso; apply hpU
      have := hok.pDeadline (by rw [hp]; rfl)
      exact ⟨this.2.2.2.1, this.2.2.2.2⟩
    · rw [hpp]; rfl
  by_cases hc' : (computeCommitSend st'.nodes).isSome ∧
      UnanimousCommit st'.nodes (computeCommitSend st'.nodes).get!
  · rw [measure_else codec atask st hcU hpU, measure_commit codec atask st' hc']
    dsimp only
    right; left; omega
  by_cases hp' : (computePrepareSend st'.nodes).isSome ∧
      UnanimousPrepare st'.nodes (computePrepareSend st'.nodes).get!
  · rw [measure_else codec atask st hcU hpU, measure_prepare codec
        atask st' hc' hp']
    dsimp only
    right; left
    rw [hlen']
    split_ifs <;> omega
  rw [measure_else codec atask st hcU hpU, measure_else codec atask st' hc' hp']
  dsimp only
  right
  rw [hlen']
  have hlp : (nodesPrepareSendsNone st.nodes).length = st.nodes.length :=
    (nodesPrepareSendsNone_spec _).symm
  have hlp' : (nodesPrepareSendsNone st'.nodes).length = st.nodes.length := by
    rw [← nodesPrepareSendsNone_spec, hlen']
  have hp0 : SeqUtil.find (nodesPrepareSendsNone st.nodes) <
      st.nodes.length := by
    by_contra hge
    apply hpU
    apply unanimousPrepare_of_all crypto codec st hok hpps
    intro i hi hs
    have hf := find_before (nodesPrepareSendsNone st.nodes) i (by omega)
    rw [nodesPrepareSendsNone_at _ i hi, hs] at hf
    simpa using hf
  have hmono : SeqUtil.find (nodesPrepareSendsNone st.nodes) ≤
      SeqUtil.find (nodesPrepareSendsNone st'.nodes) :=
    find_mono _ _ (by rw [hlp, hlp'])
      (fun i hi h => prepare_sends_none_next pcall crypto codec ctx0 st tr qy i
        (by omega) hqs h)
  by_cases heq : SeqUtil.find (nodesPrepareSendsNone st'.nodes) =
      SeqUtil.find (nodesPrepareSendsNone st.nodes)
  swap
  · left
    have : SeqUtil.find (nodesPrepareSendsNone st.nodes) <
        SeqUtil.find (nodesPrepareSendsNone st'.nodes) :=
          lt_of_le_of_ne hmono (Ne.symm heq)
    split_ifs <;> omega
  right
  refine ⟨?_, by rw [heq], by rw [heq]⟩
  intro hC
  set pid0 := SeqUtil.find (nodesPrepareSendsNone st.nodes) with hpid0
  change AbstractPreprepare.FairHelper crypto (AbstractProtocol3.codec1 codec)
    (pcall0.pp (AbstractProtocol3.codec1 codec)) ⟨pid0⟩
      (AbstractProtocol3.state1 st)
    (AbstractProtocol3.transition1 codec ctx0 st rtr) at hC
  have hpt : (nodesPrepareSendsNone st.nodes)[pid0]! = true :=
      find_at _ (by omega)
  rw [nodesPrepareSendsNone_at _ _ hp0] at hpt
  simp only [Bool.and_eq_true] at hpt
  obtain ⟨hps0, hpn0⟩ := hpt
  have hd : pid0 < st.nodes.length ∧ st.nodes[pid0]!.isSome := ⟨hp0, hps0⟩
  have hppr0 : st.nodes[pid0]!.get!.pp.recv.isNone := by
    cases hx : st.nodes[pid0]!.get!.pp.recv
    · rfl
    · have := (hpst.2.2.2.1 pid0 hd).1 (by rw [hx]; rfl)
      rw [this] at hpn0; exact absurd hpn0 (by simp)
  have hl1 : (AbstractProtocol3.state1 st).nodes.length = st.nodes.length :=
    (AbstractProtocol3.nodes1_spec st.nodes).symm
  have hL1 : AbstractPreprepare.leader (AbstractProtocol3.state1 st) =
      EphemeralBroadcastRestriction.leader st := by
    unfold AbstractPreprepare.leader EphemeralBroadcastRestriction.leader; rw
        [hl1]; rfl
  have a1 : pid0 < (AbstractProtocol3.state1 st).nodes.length := by
    rw [hl1]; exact hd.1
  have a2 : (AbstractProtocol3.state1 st).nodes[pid0]!.isSome := by
    show (AbstractProtocol3.nodes1 st.nodes)[pid0]!.isSome
    rw [getElem!_nodes1]; simpa using hd.2
  have a3 : (AbstractProtocol3.state1 st).nodes[pid0]!.get!.recv.isNone := by
    show (AbstractProtocol3.nodes1 st.nodes)[pid0]!.get!.recv.isNone
    rw [nodes1_get]; exact hppr0
  have a4 : AbstractPreprepare.leader (AbstractProtocol3.state1 st) <
      (AbstractProtocol3.state1 st).nodes.length := by
        rw [hL1, hl1]; exact hlead'.1
  have a5 : (AbstractProtocol3.state1 st).nodes[AbstractPreprepare.leader
      (AbstractProtocol3.state1 st)]!.isSome := by
    rw [hL1]
    show
        (AbstractProtocol3.nodes1 st.nodes)[EphemeralBroadcastRestriction.leader
        st]!.isSome
    rw [getElem!_nodes1]; simpa using hlead'.2
  have a6 : (AbstractProtocol3.state1 st).nodes[AbstractPreprepare.leader
      (AbstractProtocol3.state1 st)]!.get!.retired = false := by
    rw [hL1]
    show
        (AbstractProtocol3.nodes1 st.nodes)[EphemeralBroadcastRestriction.leader
        st]!.get!.retired = false
    rw [nodes1_get]
    cases hr :
        st.nodes[EphemeralBroadcastRestriction.leader st]!.get!.pp.retired
    · rfl
    · exact absurd ⟨EphemeralBroadcastRestriction.leader st, hlead'.1,
          hlead'.2, Or.inl hr⟩ hnr
  have a3' :
      (AbstractProtocol3.state1 st).nodes[pid0]!.get!.retired = false := by
    show (AbstractProtocol3.nodes1 st.nodes)[pid0]!.get!.retired = false
    rw [nodes1_get]
    cases hr : st.nodes[pid0]!.get!.pp.retired
    · rfl
    · exact absurd ⟨pid0, hd.1, hd.2, Or.inl hr⟩ hnr
  have hnd1 : ∃ node, HonestNode (AbstractProtocol3.state1 st).nodes pid0 node ∧
      node.recv.isNone = true ∧ node.retired = false :=
    ⟨_, honestNode_iff_get!.2 ⟨a1, a2, rfl⟩, a3, a3'⟩
  have hlk1 : AbstractPreprepare.LeaderOk (AbstractProtocol3.state1 st) :=
    ⟨_, honestNode_iff_get!.2 ⟨a4, a5, rfl⟩, a6⟩
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · have hrb :
        (AbstractProtocol3.transition1 codec ctx0 st rtr).base = .global g :=
      restrict1_global crypto codec ctx0 st tr qy g hb
    have hC' := hC ⟨hnd1, hlk1, hpps, hppdl, by rw [hrb]; trivial⟩
    rw [hrb] at hC'
    exact hC'
  obtain ⟨ctx, hrb, hctx⟩ := restrict1_local crypto codec ctx0 st tr qy d c l hb
  replace hrb : (AbstractProtocol3.transition1 codec ctx0 st rtr).base = _ :=
      hrb
  obtain ⟨l', hl', -⟩ := lockstep1_local codec d ctx l
  have hC' := hC ⟨hnd1, hlk1, hpps, hppdl, by
    rw [hrb, hl']
    intro hdv
    replace hdv := honestNode_iff_guard.1 hdv
    have hd1 : d < st.nodes.length ∧ st.nodes[d]!.isSome := by
      refine ⟨by rw [← hl1]; exact hdv.1, ?_⟩
      have h' : (AbstractProtocol3.nodes1 st.nodes)[d]!.isSome := hdv.2
      rw [getElem!_nodes1] at h'; simpa using h'
    obtain ⟨q, hq, -, -, -⟩ :=
        queryOk_dest pcall0 crypto cparams codec st tr qy d c l h3 hb hd1
    rw [hctx q hq hd1]
    have hv := hvl d c l hb ⟨by rw [hlenA]; exact hd1.1, by
      show (ProofBuilder.semiInterpretNodes interpretNode codec st)[d]!.isSome
      rw [interpretNodes_isSome]; exact hd1.2⟩
    exact hv.2.1⟩
  rw [hrb, hl'] at hC'
  cases l' with
  | interrupt =>
     exact False.elim (hC'.2 _ (honestNode_iff_get!.2 ⟨a1, a2, rfl⟩))
  | timeout t =>
     exact False.elim (hC'.2 _ (honestNode_iff_get!.2 ⟨a1, a2, rfl⟩))
  | message cr src m ps =>
  obtain ⟨hdd, hacc⟩ := hC'
  replace hdd : d = pid0 := hdd
  obtain ⟨-, -, hll⟩ :=
      lockstep1_message_inv codec d ctx l d ctx.pp cr src m ps hl'
  rw [← hdd] at hd
  obtain ⟨q, hq, -, -, -⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h3 hb hd
  have hctxq := hctx q hq hd
  subst hctxq
  have hacc0 : AbstractPreprepare.AcceptMessage (AbstractProtocol3.codec1 codec)
      c.unseal_ pcall.pp
      st.extra.pp true (AbstractProtocol3.nodes1 st.nodes)[pid0]!.get! d
      (.message m (EnumeratedNetwork.signMessages crypto ps src)) :=
    hacc _ (honestNode_iff_get!.2 ⟨a1, a2, rfl⟩)
  rw [nodes1_get, ← hdd] at hacc0
  have ha := acceptMessage_codec1 codec _ _ _ _ _ _ _ hacc0
  have hb1 : (transition1 crypto codec tr ctx0 (some q)).base =
      .local_ d (EphemeralBroadcastImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c).pp
          (.message cr src m ps) := by
    rw [transition1_local crypto codec tr ctx0 q d c l hb]
    exact hl'
  have hlok : decide (LeaderOkC st) = true := decide_eq_true
      ⟨hlead'.1, hlead'.2,
        fun hr => hnr ⟨EphemeralBroadcastRestriction.leader st, hlead'.1,
        hlead'.2, Or.inl hr⟩⟩
  have hrec :=
    preprepare_nextNodeLocal_accept crypto codec pcall.pp st.extra.pp true
    (EphemeralBroadcastRestriction.leader st)
    st.time (transition1 crypto codec tr ctx0 (some q)) st.nodes[d]!.get!.pp d _
      cr src m ps hb1 ha
    (fun hr => hnrs d c l hb hd
        ((transition1_retiring crypto codec tr ctx0 q d c l st hb).1 hr))
  have hR : st'.nodes[d]! = some ⟨
        AbstractPreprepare.nextNodeLocal crypto codec pcall.pp st.extra.pp
          (decide (LeaderOkC st)) (EphemeralBroadcastRestriction.leader st)
            st.time
          (transition1 crypto codec tr ctx0 (some q)) st.nodes[d]!.get!.pp,
        AbstractEphemeralVote.nextNodeLocal pcall.p crypto
          (AbstractProtocol3.codec2 codec) (computePrepareSend st.nodes)
            st.extra.p st.nodes.length
          st.time (transition2 crypto codec tr ctx0 (some q))
            st.nodes[d]!.get!.p,
        AbstractEphemeralVote.nextNodeLocal pcall.c crypto
          (AbstractProtocol3.codec3 codec) (computeCommitSend st.nodes)
            st.extra.c st.nodes.length
          st.time (transition3 crypto codec tr ctx0 (some q))
            st.nodes[d]!.get!.c⟩ := by
    show (next pcall crypto codec ctx0 st tr qy).nodes[d]! = _
    rw [hq, (next_nodes_extra pcall crypto codec ctx0 st tr (some q)).1,
      nextNodes_local pcall crypto codec ctx0 st tr (some q) d c l hb
        hd, getElem!_def,
      List.getElem?_set_self hd.1]
  have hd' : d < st'.nodes.length ∧ st'.nodes[d]!.isSome := by
    rw [hlen', hR]; exact ⟨hd.1, rfl⟩
  have hrs : st'.nodes[d]!.get!.pp.recv.isSome := by
    rw [hR, Option.get!_some]
    show (AbstractPreprepare.nextNodeLocal _ _ _ _ _ _ _ _ _).recv.isSome
    rw [hlok, hrec]; rfl
  have hsend' := (hPS' d hd').1 hrs
  have hpt' : (nodesPrepareSendsNone st'.nodes)[SeqUtil.find
      (nodesPrepareSendsNone st'.nodes)]! =
      true := find_at _ (by rw [hlp']; omega)
  rw [heq, ← hdd, nodesPrepareSendsNone_at _ _ hd'.1, hsend'] at hpt'
  simp at hpt'

end EphemeralBroadcastRestriction
