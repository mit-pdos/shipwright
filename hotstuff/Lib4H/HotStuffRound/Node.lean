import Lib4H.HotStuffRound.Extra

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffRoundRestriction

theorem abstract_nextNodeLocal_vproof {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (hk : ¬ AbstractHotStuffRound.Broken sp.extra sp.node tr)
    (hr : ¬ AbstractHotStuffRound.Retiring sp.time tr) :
    (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr).vproof =
      AbstractHotStuffRound.nextNodeViewProof pcall crypto codec sp tr := by
  obtain ⟨base, abs⟩ := tr
  unfold AbstractHotStuffRound.nextNodeLocal
  simp only [hk, not_false_eq_true, ↓reduceIte]
  unfold AbstractHotStuffRound.nextNodeRule
  simp only [hr, ↓reduceIte]
  rcases base with g | ⟨dest, ctx, _ | _ | ⟨cr, src, msg, ps⟩⟩
  · rfl
  all_goals simp
      only [EnumeratedNetwork.transitionEvent,
      apply_ite AbstractHotStuffRound.Node.vproof, ite_self]
  generalize pcall.phase _ _ _ _ _ = ph
  cases ph <;> simp only [ite_self]

theorem abstract_nextNodeViewProof_keep {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (h : sp.node.vproof.isSome) :
    AbstractHotStuffRound.nextNodeViewProof pcall crypto codec sp tr =
      sp.node.vproof := by
  unfold AbstractHotStuffRound.nextNodeViewProof
  split
  next d c l hb =>
    dsimp only
    have hw : ¬ AbstractHotStuffRound.InterruptWakeTransitionOk sp.size
        sp.node tr := by
      unfold AbstractHotStuffRound.InterruptWakeTransitionOk
      rw [hb]
      rintro ⟨-, -, h', -⟩
      cases hx : sp.node.vproof <;> simp_all
    split_ifs
    · unfold AbstractHotStuffRound.nextMessageViewProof
      split
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => by
          have := h'.2; cases hx : sp.node.vproof <;> simp_all))]
      · rfl
    · rfl
  · rfl

theorem vph_prepare {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4)
    (u : PreprepareAPI.UnsealQ) (st : State P1 P2 P3 P4) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature) (m : M2)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (h0 : st.nodes[d]!.get!.second.p.vproof = none)
    (hdec : codec.dec msg = some (.second (.preprepare m))) :
    interpretViewProofHelper codec pcall u (interpretPrivate st) d msg sigs =
      if EntersView (codecP codec) (HotStuffRoundAPI.checkViewProof u)
          pcall.second.pp st.extra.second.pp.params
          st.extra.second.pp.priv st.nodes.length
          st.nodes[d]!.get!.second.pp d msg sigs then
        some (AbstractRelayedVote.messageProof pcall.second.pp msg sigs)
      else none := by
  unfold interpretViewProofHelper interpretPrivate
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by simp [hdec], hd⟩),
    ite_eq_left_of_eq_true _ _ (eq_true (by rw [h0]; rfl))]
  simp only [hdec, true_and, Bool.false_eq_true, false_and, ↓reduceIte]

theorem vph_precommit {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4)
    (u : PreprepareAPI.UnsealQ) (st : State P1 P2 P3 P4) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature) (m : M3)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (h0 : st.nodes[d]!.get!.second.p.vproof = none)
    (hdec : codec.dec msg = some (.second (.prepare m))) :
    interpretViewProofHelper codec pcall u (interpretPrivate st) d msg sigs =
      if EntersView (codecPC codec) (HotStuffRoundAPI.checkViewProof u)
          pcall.second.p st.extra.second.p.params
          st.extra.second.p.priv st.nodes.length
          st.nodes[d]!.get!.second.p d msg sigs then
        some (AbstractRelayedVote.messageProof pcall.second.p msg sigs)
      else none := by
  unfold interpretViewProofHelper interpretPrivate
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by simp [hdec], hd⟩),
    ite_eq_left_of_eq_true _ _ (eq_true (by rw [h0]; rfl))]
  simp only [hdec, true_and, Bool.false_eq_true, false_and, ↓reduceIte]

theorem vph_commit {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4)
    (u : PreprepareAPI.UnsealQ) (st : State P1 P2 P3 P4) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature) (m : M4)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (h0 : st.nodes[d]!.get!.second.p.vproof = none)
    (hdec : codec.dec msg = some (.second (.commit m))) :
    interpretViewProofHelper codec pcall u (interpretPrivate st) d msg sigs =
      if EntersView (codecC codec) (HotStuffRoundAPI.checkViewProof u)
          pcall.second.c st.extra.second.c.params
          st.extra.second.c.priv st.nodes.length
          st.nodes[d]!.get!.second.c d msg sigs then
        some (AbstractRelayedVote.messageProof pcall.second.c msg sigs)
      else none := by
  unfold interpretViewProofHelper interpretPrivate
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by simp [hdec], hd⟩),
    ite_eq_left_of_eq_true _ _ (eq_true (by rw [h0]; rfl))]
  simp only [hdec, true_and, Bool.false_eq_true, false_and, ↓reduceIte]

theorem pph_none {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4)
    (u : PreprepareAPI.UnsealQ) (st : State P1 P2 P3 P4) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature)
    (hdec : ∀ m, codec.dec msg ≠ some (.first m)) :
    interpretPreprepareProofHelper codec pcall u (interpretPrivate st) d msg
      sigs = none := by
  unfold interpretPreprepareProofHelper
  rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
  rintro ⟨-, h, -⟩
  revert h
  cases hx : codec.dec msg with
  | none => simp
  | some x =>
    cases x with
    | first m => exact absurd hx (hdec m)
    | _ => simp

theorem interpretPreprepareProof_some' {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4)
    (u : PreprepareAPI.UnsealQ) (st : State P1 P2 P3 P4) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature) (m : M1)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hdec : codec.dec msg = some (.first m))
    (hacc : _root_.AbstractPreprepare.AcceptMessage (codecPP codec) u
      pcall.first st.extra.first (decide (LeaderOkC st))
      st.nodes[d]!.get!.first d (.message msg sigs)) :
    interpretPreprepareProofHelper codec pcall u
      (interpretPrivate st) d msg sigs =
        some (pcall.first.decode msg).get! := by
  unfold interpretPreprepareProofHelper interpretPrivate
  dsimp only
  have hacc' : _root_.AbstractPreprepare.AcceptMessage (codecPP codec) u
      pcall.first st.extra.first
      (decide (LeaderOkNodes (leader st) st.nodes)) st.nodes[d]!.get!.first d
      (.message msg sigs) := hacc
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by simp [hdec], by simp [hdec], hd⟩),
    ite_eq_left_of_eq_true _ _ (eq_true hacc')]

theorem qv_decodeExclusive {Private Message : Type}
    {vv : AbstractRelayedVote.PrivateCall Private} {codec : Codec.Bytes Message}
    {st : AbstractRelayedVote.State Private} {id : NodeID} {evt : Event}
    {query : RelayedVoteAPI.Query}
    (h : AbstractRelayedVote.QueryValidHelper vv codec st id evt query) :
    AbstractRelayedVote.DecodeExclusive vv := by
  unfold AbstractRelayedVote.QueryValidHelper at h
  repeat (first | exact h.1 | replace h := h.2)

theorem qv_fromLeaderHeld {Private Message : Type}
    {vv : AbstractRelayedVote.PrivateCall Private} {codec : Codec.Bytes Message}
    {st : AbstractRelayedVote.State Private} {id : NodeID} {evt : Event}
    {query : RelayedVoteAPI.Query}
    (h : AbstractRelayedVote.QueryValidHelper vv codec st id evt query) :
    AbstractRelayedVote.FromLeaderHeld vv st := by
  unfold AbstractRelayedVote.QueryValidHelper at h
  repeat (first | exact h.2 | replace h := h.2)

theorem messageProof_cert {Private : Type}
    (vv : AbstractRelayedVote.PrivateCall Private)
    (hx : AbstractRelayedVote.DecodeExclusive vv) (msg : Runtime.Message)
    (sigs : List Signature) (hc : (vv.decodeCert msg sigs).isSome) :
    AbstractRelayedVote.messageProof vv msg sigs =
      (vv.decodeCert msg sigs).get!.2.2.get! := by
  unfold AbstractRelayedVote.messageProof
  have : (vv.decode msg sigs).isSome = false := by
    cases h : (vv.decode msg sigs).isSome
    · rfl
    · have := hx msg sigs h
      rw [Option.isNone_iff_eq_none] at this
      rw [this] at hc; cases hc
  rw [this]; rfl

theorem messageProof_vote {Private : Type}
    (vv : AbstractRelayedVote.PrivateCall Private) (msg : Runtime.Message)
    (sigs : List Signature) (hd : (vv.decode msg sigs).isSome) :
    AbstractRelayedVote.messageProof vv msg sigs =
      (vv.decode msg sigs).get!.proof.get! := by
  unfold AbstractRelayedVote.messageProof
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd)]

theorem pp_cert_fresh {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (d : Nat) (evt : Event) (q : Query)
    (c : HotStuffRoundAPI.Context) (hq2 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.pp (codecP codec)) (codecP codec)
        (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)) d evt
        q.second.pp) (hpc : st.extra.second.pp.ctxok)
    (hpr : ¬ st.nodes[d]!.get!.second.pp.retired = true)
    (h0 : st.nodes[d]!.get!.second.pp.vproof = none)
    (hs : (q.second.pp.nowSendableMessage
      (HotStuffRoundAPI.checkViewProof c.unseal_)).isSome) :
    ∃ msg sigs, evt = .message msg sigs ∧
      AbstractRelayedVote.AcceptCertificateMessageHelper (codecP codec)
        (RelayedVoteAPI.checkViewProof c.unseal_)
        (pcall0.second.pp (codecP codec)) st.extra.second.pp.params
        st.extra.second.pp.priv st.nodes.length st.nodes[d]!.get!.second.pp
        d msg sigs ∧ (q.second.pp.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_)).get!.2.1 =
        AbstractRelayedVote.messageProof (pcall0.second.pp (codecP codec))
          msg sigs := by
  obtain ⟨hiff, hval⟩ := AbstractRelayedVote.nowSendableMessageOkAt_old.1
    (qv2_send pcall0 codec st d evt q hq2 hpc hpr
      (HotStuffRoundAPI.checkViewProof c.unseal_))
  have hn := hiff.1 hs
  have hv := (hval hs).2.1
  simp only [AbstractProtocol3.state1, AbstractProtocol2Sum.state2,
    nodes2_get] at hn hv
  simp only [← AbstractProtocol3.nodes1_spec,
    ← AbstractProtocol2Sum.nodes2_spec] at hn
  obtain ⟨-, -, hm⟩ := hn
  cases evt with
  | message msg sigs =>
    rcases hm with h | h
    · have := h.2.2.1; rw [h0] at this; cases this
    · refine ⟨msg, sigs, rfl, h.2.1, ?_⟩
      rw [hv, h0]
      rfl
  | _ => exact hm.elim

theorem v_proof_dest {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)
    (atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce)
    (hb : tr.base = .local_ d c l) (hatr : atr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hni : NodesInvar st) (hnret : ¬ RetiredAt st.nodes[d]!.get!)
    (hpctx : st.extra.second.pp.ctxok = true)
    (hk3 : ¬ AbstractRelayedVote.Broken st.extra.second.p
      st.nodes[d]!.get!.second.p (transition3 crypto codec tr ctx0 (some q)))
    (hnr3 : ¬ AbstractRelayedVote.Retiring st.time
        (transition3 crypto codec tr ctx0 (some q)))
    (hq1 : _root_.AbstractPreprepare.QueryValidHelper (codecPP codec)
        (pcall0.first (codecPP codec)) (AbstractProtocol2Sum.state1 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first)
    (hq2 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.pp (codecP codec)) (codecP codec)
        (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.pp)
    (hq3 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.p (codecPC codec)) (codecPC codec)
        (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.p)
    (hq4 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.c (codecC codec)) (codecC codec)
        (AbstractProtocol3.state3 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.c) :
    (AbstractRelayedVote.nextNodeLocal (applyCodec pcall0 codec).second.p
      crypto (codecPC codec) (computePrecommitSend st.nodes) st.extra.second.p
        st.nodes.length st.time (transition3 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.p).vproof =
    AbstractHotStuffRound.nextNodeViewProof
      (interpretPrivateCall pcall0 codec) crypto codec
      (AbstractHotStuffRound.proxy c.unseal_ (interpretPrivateCall pcall0 codec)
          crypto (ProofBuilder.semiInterpretStateExtra codec
            interpretExtraState interpretNode st)
          (interpretNodeHelper st.nodes[d]!.get!)) atr := by
  set sp := AbstractHotStuffRound.proxy c.unseal_
    (interpretPrivateCall pcall0 codec) crypto
    (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st)
    (interpretNodeHelper st.nodes[d]!.get!) with hsp
  have hspn : sp.node.vproof = st.nodes[d]!.get!.second.p.vproof := rfl
  obtain ⟨o2, -, o4, -⟩ := hni d hd
  by_cases hv : st.nodes[d]!.get!.second.p.vproof.isSome
  · rw [vote_nextNodeLocal_vproof_keep _ _ _ _ _ _ _ _ _ hk3 hnr3 hv,
      abstract_nextNodeViewProof_keep _ _ _ _ _ (by rw [hspn]; exact hv), hspn]
  have h0 : st.nodes[d]!.get!.second.p.vproof = none :=
      Option.not_isSome_iff_eq_none.mp hv
  have h0p : st.nodes[d]!.get!.second.pp.vproof = none := by rw [o2]; exact h0
  have hps0 : st.nodes[d]!.get!.second.p.send = none := by
    cases hx : st.nodes[d]!.get!.second.p.send with
    | none => rfl
    | some _ => exact absurd (o4 hnret (by rw [hx]; rfl)) hv
  have hpr : ¬ st.nodes[d]!.get!.second.pp.retired = true :=
    fun h => hnret (Or.inr (Or.inl h))
  have htr3 := transition3_local crypto codec tr ctx0 q d c l hb
  have hsize : sp.size = st.nodes.length :=
      ProofBuilder.semiInterpretNodes_spec _ _ _
  have hspn0 : sp.node.vproof = none := by rw [hspn, h0]
  have hcert := pp_cert_fresh pcall0 codec st d
    (EnumeratedNetwork.transitionEvent crypto tr.base) q c hq2 hpctx hpr h0p
  unfold AbstractHotStuffRound.nextNodeViewProof
  rw [hatr]
  dsimp only
  cases l with
  | timeout t =>
    have h2 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
        (HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c).second.p
          (.timeout t) := by
      rw [htr3]; rfl
    rw [vote_nextNodeLocal_vproof_timeout _ _ _ _ _ _ _ _ _ hk3 hnr3 d _ t h2,
        h0]
    have hw : ¬ AbstractHotStuffRound.InterruptWakeTransitionOk sp.size
        sp.node atr := by
      unfold AbstractHotStuffRound.InterruptWakeTransitionOk
      rw [hatr]; simp
    simp only [EnumeratedNetwork.transitionEvent, hw, ↓reduceIte]
    rw [hspn, h0]
  | interrupt =>
    have he : EnumeratedNetwork.transitionEvent crypto tr.base =
        .interrupt := by rw [hb]; rfl
    have hpp : q.first.nowSendableMessage c.unseal_ () = none := by
      cases hx : q.first.nowSendableMessage c.unseal_ () with
      | none => rfl
      | some _ =>
        obtain ⟨msg, sigs, -, he', -⟩ :=
            pp_send_spec pcall0 crypto codec st tr q d c hq1 (by simp [hx])
        rw [he] at he'; cases he'
    have hppc : q.second.pp.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_) = none := by
      cases hx : q.second.pp.nowSendableMessage
          (HotStuffRoundAPI.checkViewProof c.unseal_) with
      | none => rfl
      | some _ =>
        obtain ⟨msg, sigs, he', -⟩ := hcert (by rw [hx]; rfl)
        rw [he] at he'; cases he'
    have hcv : ∀ v pf, HotStuffRoundImplementation.precommitInterruptHelper
        q c .interrupt ≠ .send v pf := by
      intro v pf h
      have := (precommitInterruptHelper_send q c _ v pf h).1
      rw [hppc] at this; simp at this
    have h2 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.precommitContext q c .interrupt)
          .interrupt := by
      rw [htr3, he]; rfl
    rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk3 hnr3
        d _ h2 hcv h0]
    show (match HotStuffRoundImplementation.precommitInterruptHelper q c
        .interrupt with
      | .wake pf v o => some (pf, v, o) | _ => none) = _
    simp only [EnumeratedNetwork.transitionEvent]
    unfold AbstractHotStuffRound.InterruptWakeTransitionOk
    rw [hatr, hspn0, hsize]
    unfold HotStuffRoundImplementation.precommitInterruptHelper
      HotStuffRoundImplementation.laterInterruptHelper
    cases hci : c.interrupt () with
    | send v pf oc =>
      simp [hci, hd.1, HotStuffRoundImplementation.isWakeInterrupt,
        HotStuffRoundImplementation.interruptWake]
    | wake pf =>
      simp only [hci, hd.1, HotStuffRoundImplementation.isWakeInterrupt,
        HotStuffRoundImplementation.interruptWake]
      cases c.unseal_ pf () <;> simp
    | noop =>
      simp [hci, hppc, hpp, HotStuffRoundImplementation.isWakeInterrupt,
        HotStuffRoundImplementation.isMessage]
  | message cr src msg ps =>
    have he : EnumeratedNetwork.transitionEvent crypto tr.base =
        .message msg (EnumeratedNetwork.signMessages crypto ps src) :=
            by rw [hb]; rfl
    have hpv := p_view_spec pcall0 crypto codec st tr q d c hq2
    have hcv := c_view_spec pcall0 crypto codec st tr q d c hq4
    rw [he] at hpv hcv
    have hpvs :=
        (AbstractRelayedVote.nowEnterViewOkAt_old.1 (hq2.2.1 c.unseal_)).2
    have hcvs :=
        (AbstractRelayedVote.nowEnterViewOkAt_old.1 (hq4.2.1 c.unseal_)).2
    rw [he] at hpvs hcvs
    have hpview : (∀ m, codec.dec msg ≠ some (.second (.preprepare m))) →
        q.second.pp.nowEnterView c.unseal_ = none := by
      intro hn
      cases hx : q.second.pp.nowEnterView c.unseal_ with
      | none => rfl
      | some _ =>
        obtain ⟨-, -, -, hm⟩ := hpv.mp (by simp [hx])
        have hd2 : ((codecP codec).dec msg).isSome := by
          rcases hm with h | h
          · exact h.2.1
          · exact h.1
        obtain ⟨m, hm'⟩ := decode2_prepare codec msg hd2
        exact absurd hm' (hn m)
    have hcview : (∀ m, codec.dec msg ≠ some (.second (.commit m))) →
        q.second.c.nowEnterView c.unseal_ = none := by
      intro hn
      cases hx : q.second.c.nowEnterView c.unseal_ with
      | none => rfl
      | some _ =>
        obtain ⟨-, -, -, hm⟩ := hcv.mp (by simp [hx])
        have hd2 : ((codecC codec).dec msg).isSome := by
          rcases hm with h | h
          · exact h.2.1
          · exact h.1
        obtain ⟨m, hm'⟩ := decode4_commit codec msg hd2
        exact absurd hm' (hn m)
    have hppsend : (∀ m, codec.dec msg ≠ some (.first m)) →
        q.first.nowSendableMessage c.unseal_ () = none := by
      intro hn
      cases hx : q.first.nowSendableMessage c.unseal_ () with
      | none => rfl
      | some _ =>
        obtain ⟨msg', sigs', m, he', hm, -⟩ :=
          pp_send_spec pcall0 crypto codec st tr q d c hq1 (by simp [hx])
        rw [he] at he'
        simp only [Runtime.Event.message.injEq] at he'
        obtain ⟨rfl, -⟩ := he'
        exact absurd hm (hn m)
    have hppcert : (∀ m, codec.dec msg ≠ some (.second (.preprepare m))) →
        q.second.pp.nowSendableMessage
          (HotStuffRoundAPI.checkViewProof c.unseal_) = none := by
      intro hn
      cases hx : q.second.pp.nowSendableMessage
          (HotStuffRoundAPI.checkViewProof c.unseal_) with
      | none => rfl
      | some _ =>
        obtain ⟨msg', sigs', he', hacm, -⟩ := hcert (by rw [hx]; rfl)
        rw [he] at he'
        simp only [Runtime.Event.message.injEq] at he'
        obtain ⟨rfl, -⟩ := he'
        obtain ⟨m, hm'⟩ := decode2_prepare codec msg hacm.1
        exact absurd hm' (hn m)
    have hVP :
        (interpretPrivateCall pcall0 codec).vproof c.unseal_ sp.extra.priv d msg
        (EnumeratedNetwork.signMessages crypto ps src) =
            interpretViewProofHelper codec
          (applyCodec pcall0 codec) c.unseal_ (interpretPrivate st) d msg
            (EnumeratedNetwork.signMessages crypto ps src) := rfl
    have hPP :
        (interpretPrivateCall pcall0 codec).pproof c.unseal_ sp.extra.priv d msg
        (EnumeratedNetwork.signMessages crypto ps src) =
          interpretPreprepareProofHelper codec
          (applyCodec pcall0 codec) c.unseal_ (interpretPrivate st) d msg
          (EnumeratedNetwork.signMessages crypto ps src) := rfl
    simp only [EnumeratedNetwork.transitionEvent, ↓reduceIte]
    unfold AbstractHotStuffRound.nextMessageViewProof
    simp only [hspn0, Option.isNone_none, and_true]
    rw [hVP, hPP]
    rcases hdec : codec.dec msg with _ | (m | (m | m | m))
    ·
      have hn1 : ∀ m, codec.dec msg ≠ some (.first m) := by simp [hdec]
      have hn2 : ∀ m, codec.dec msg ≠ some (.second (.preprepare m)) := by
        simp [hdec]
      have hn3 : ∀ m, codec.dec msg ≠ some (.second (.commit m)) := by
        simp [hdec]
      have hP : (HotStuffRoundImplementation.precommitContext q c
          (.message msg (EnumeratedNetwork.signMessages crypto ps
              src))).interrupt () =
            .noop := by
        show HotStuffRoundImplementation.precommitInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
        unfold HotStuffRoundImplementation.precommitInterruptHelper
          HotStuffRoundImplementation.laterInterruptHelper
        simp [HotStuffRoundImplementation.isWakeInterrupt,
          HotStuffRoundImplementation.isMessage,
          HotStuffRoundImplementation.enterEither, hppcert hn2, hpview hn2,
          hcview hn3, hppsend hn1]
      have h2 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              .interrupt := by
        rw [htr3, he]
        simp [AbstractProtocol3.lockstep2, AbstractProtocol2Sum.lockstep2, hdec]
        rfl
      rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk3 hnr3 d _ h2
          (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0, hP]
      simp
    ·
      have hn2 : ∀ m', codec.dec msg ≠ some (.second (.preprepare m')) := by
        simp [hdec]
      have hn3 : ∀ m', codec.dec msg ≠ some (.second (.commit m')) := by
        simp [hdec]
      have hv :
          interpretViewProofHelper codec (applyCodec pcall0 codec) c.unseal_
          (interpretPrivate st) d msg
              (EnumeratedNetwork.signMessages crypto ps src) =
            none := by
        unfold interpretViewProofHelper; simp [hdec]
      have h2 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              .interrupt := by
        rw [htr3, he,
          (lockstep_preprepare codec d _ cr src msg ps m hdec).2.2.1]
        rfl
      rw [hv]
      simp only [Option.isSome_none, Bool.false_eq_true, false_and,
        ↓reduceIte, Option.isSome_some]
      by_cases hgo : ¬ c.stopped () = true ∧
          (q.first.nowSendableMessage c.unseal_ ()).isSome
      · obtain ⟨hto, hs⟩ := hgo
        obtain ⟨s, hsx⟩ := Option.isSome_iff_exists.mp hs
        obtain ⟨msg', sigs', m', he', -, hu, hget⟩ :=
          pp_send_spec pcall0 crypto codec st tr q d c hq1 hs
        rw [he] at he'
        simp only [Runtime.Event.message.injEq] at he'
        obtain ⟨rfl, rfl⟩ := he'
        rw [hsx, Option.get!_some] at hget
        have hP : (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps
                src))).interrupt () =
            .wake s.2.2 s.1 s.2.1 := by
          show HotStuffRoundImplementation.precommitInterruptHelper q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold HotStuffRoundImplementation.precommitInterruptHelper
            HotStuffRoundImplementation.laterInterruptHelper
          simp [HotStuffRoundImplementation.isWakeInterrupt,
            HotStuffRoundImplementation.isMessage,
            HotStuffRoundImplementation.enterEither, hppcert hn2, hpview hn2,
            hcview hn3, hto, hsx]
        rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk3 hnr3 d _
            h2 (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0, hP]
        have hacc :=
            ((AbstractPreprepare.nowSendable_old (hq1.1 c.unseal_)).1.mp hs).2.2
        rw [leaderok_state1, he] at hacc
        simp only [AbstractProtocol2Sum.state1, nodes1_get] at hacc
        have hpp :=
          interpretPreprepareProof_some' codec (applyCodec pcall0 codec)
          c.unseal_ st d msg (EnumeratedNetwork.signMessages crypto ps src) m
              hd hdec hacc
        rw [hpp]
        have hu2 : (c.unseal_ ((applyCodec pcall0 codec).first.decode
            msg).get! ()).isSome = true := hu
        simp only [Option.isSome_some, Option.get!_some, hu2, hto]
        rw [hget]
        rfl
      · have hP : (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps
                src))).interrupt () =
              .noop := by
          show HotStuffRoundImplementation.precommitInterruptHelper q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold HotStuffRoundImplementation.precommitInterruptHelper
            HotStuffRoundImplementation.laterInterruptHelper
          rcases not_and_or.mp hgo with h | h
          · simp at h
            simp [HotStuffRoundImplementation.isWakeInterrupt,
              HotStuffRoundImplementation.isMessage,
              HotStuffRoundImplementation.enterEither,
              hpview hn2, hcview hn3, h]
          · simp at h
            simp [HotStuffRoundImplementation.isWakeInterrupt,
              HotStuffRoundImplementation.isMessage,
              HotStuffRoundImplementation.enterEither, hppcert hn2,
              hpview hn2, hcview hn3, h]
        rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk3 hnr3 d _
            h2 (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0, hP]
        have hcond : ¬ ((interpretPreprepareProofHelper codec
            (applyCodec pcall0 codec) c.unseal_ (interpretPrivate st) d msg
              (EnumeratedNetwork.signMessages crypto ps src)).isSome = true ∧
            (c.unseal_ (interpretPreprepareProofHelper codec
              (applyCodec pcall0 codec) c.unseal_ (interpretPrivate st) d msg
                (EnumeratedNetwork.signMessages crypto ps src)).get!
                    ()).isSome =
              true ∧ ¬ c.stopped () = true) := by
          rintro ⟨hs, -, hto⟩
          apply hgo
          refine ⟨hto, ?_⟩
          unfold interpretPreprepareProofHelper interpretPrivate at hs
          dsimp only at hs
          split_ifs at hs with h1 h2
          · refine (AbstractPreprepare.nowSendable_old
                (hq1.1 c.unseal_)).1.mpr ⟨?_, ?_, ?_⟩
            · simp only [AbstractProtocol2Sum.state1,
                  ← AbstractProtocol2Sum.nodes1_spec]; exact hd.1
            · simp only [AbstractProtocol2Sum.state1, getElem!_sumNodes1,
                  Option.isSome_map]; exact hd.2
            · rw [leaderok_state1, he]
              simp only [AbstractProtocol2Sum.state1, nodes1_get]
              exact h2
          · cases hs
          · cases hs
        rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    ·
      have hn1 : ∀ m', codec.dec msg ≠ some (.first m') := by simp [hdec]
      have hn3 : ∀ m', codec.dec msg ≠ some (.second (.commit m')) := by
        simp [hdec]
      have h2 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              .interrupt := by
        rw [htr3, he, (lockstep_prepare codec d _ cr src msg ps m hdec).2.2.1]
        rfl
      rw [vph_prepare codec (applyCodec pcall0 codec) c.unseal_ st d msg
        _ m hd h0 hdec,
        pph_none codec (applyCodec pcall0 codec) c.unseal_ st d msg _ hn1]
      simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte]
      have hEVq : EntersView (codecP codec)
          (HotStuffRoundAPI.checkViewProof c.unseal_)
          (applyCodec pcall0 codec).second.pp st.extra.second.pp.params
          st.extra.second.pp.priv st.nodes.length st.nodes[d]!.get!.second.pp
          d msg (EnumeratedNetwork.signMessages crypto ps src) ↔
          (q.second.pp.nowEnterView c.unseal_).isSome := by
        rw [hpv]
        exact ⟨fun h => ⟨hd.1, hd.2, h.1, h.2⟩, fun h => ⟨h.2.2.1, h.2.2.2⟩⟩
      by_cases hc1 : ¬ c.stopped () = true ∧ (q.second.pp.nowSendableMessage
          (HotStuffRoundAPI.checkViewProof c.unseal_)).isSome
      · obtain ⟨msg', sigs', he', hacm, hpf⟩ := hcert hc1.2
        rw [he] at he'
        simp only [Runtime.Event.message.injEq] at he'
        obtain ⟨rfl, rfl⟩ := he'
        obtain ⟨s, hsx⟩ := Option.isSome_iff_exists.mp hc1.2
        rw [hsx, Option.get!_some] at hpf
        have hP : (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps
                src))).interrupt () =
              .send s.1 s.2.1 := by
          show HotStuffRoundImplementation.precommitInterruptHelper q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold HotStuffRoundImplementation.precommitInterruptHelper
            HotStuffRoundImplementation.laterInterruptHelper
          simp [HotStuffRoundImplementation.isWakeInterrupt, hc1.1, hsx]
        have hEV : EntersView (codecP codec)
            (HotStuffRoundAPI.checkViewProof c.unseal_)
            (applyCodec pcall0 codec).second.pp st.extra.second.pp.params
            st.extra.second.pp.priv st.nodes.length
            st.nodes[d]!.get!.second.pp d msg
              (EnumeratedNetwork.signMessages crypto ps src) :=
          ⟨by rw [h0p]; rfl, Or.inr hacm⟩
        have hmp := messageProof_cert (pcall0.second.pp (codecP codec))
          (qv_decodeExclusive hq2) msg
              (EnumeratedNetwork.signMessages crypto ps src)
          hacm.2.1
        have hu : (c.unseal_ s.2.1 ()).isSome := by
          rw [hpf, hmp]
          rcases hacm.2.2.2.2.1 with h | h
          · rw [h0p] at h; cases h
          · exact h.2
        rw [vote_nextNodeLocal_vproof_send _ _ _ _ _ _ _ _ _ hk3 hnr3 d _ s.1
            s.2.1 h2 hP hps0 h0 hu,
          ite_eq_left hEV]
        have hpf' : AbstractRelayedVote.messageProof
            (applyCodec pcall0 codec).second.pp msg
              (EnumeratedNetwork.signMessages crypto ps src) = s.2.1 := hpf.symm
        rw [hpf']
        simp only [Option.isSome_some, Option.get!_some, hu, and_self,
          ↓reduceIte]
        rfl
      · by_cases hw : (q.second.pp.nowEnterView c.unseal_).isSome
        · obtain ⟨w, hwx⟩ := Option.isSome_iff_exists.mp hw
          have hP : (HotStuffRoundImplementation.precommitContext q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps
                  src))).interrupt ()
                = .wake w.1 w.2.1 w.2.2 := by
            show HotStuffRoundImplementation.precommitInterruptHelper q c
                (.message msg
                    (EnumeratedNetwork.signMessages crypto ps src)) = _
            unfold HotStuffRoundImplementation.precommitInterruptHelper
              HotStuffRoundImplementation.laterInterruptHelper
            rcases not_and_or.mp hc1 with h | h
            · simp at h
              simp [HotStuffRoundImplementation.isWakeInterrupt,
                HotStuffRoundImplementation.isMessage,
                HotStuffRoundImplementation.enterEither, hwx, h]
            · simp at h
              simp [HotStuffRoundImplementation.isWakeInterrupt,
                HotStuffRoundImplementation.isMessage,
                HotStuffRoundImplementation.enterEither, hwx, h]
          rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk3 hnr3 d
              _ h2 (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0, hP,
            ite_eq_left (hEVq.mpr hw)]
          obtain ⟨e1, e2, e3, e4⟩ := hpvs hw
          rw [hwx, Option.get!_some] at e1 e3 e4
          dsimp only at e1 e2 e3 e4
          have e1' : AbstractRelayedVote.messageProof
              (applyCodec pcall0 codec).second.pp msg
              (EnumeratedNetwork.signMessages crypto ps src) = w.1 := e1.symm
          have e1'' : AbstractRelayedVote.messageProof
              (pcall0.second.pp (codecP codec)) msg
              (EnumeratedNetwork.signMessages crypto ps src) = w.1 := e1.symm
          rw [e1''] at e2 e3 e4
          rw [e1']
          simp only [Option.isSome_some, Option.get!_some, e2, and_self,
            ↓reduceIte]
          rw [e3, e4]
        · have hnone : q.second.pp.nowEnterView c.unseal_ = none :=
            Option.not_isSome_iff_eq_none.mp hw
          have hP : (HotStuffRoundImplementation.precommitContext q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps
                  src))).interrupt ()
                = .noop := by
            show HotStuffRoundImplementation.precommitInterruptHelper q c
                (.message msg
                    (EnumeratedNetwork.signMessages crypto ps src)) = _
            unfold HotStuffRoundImplementation.precommitInterruptHelper
              HotStuffRoundImplementation.laterInterruptHelper
            rcases not_and_or.mp hc1 with h | h
            · simp at h
              simp [HotStuffRoundImplementation.isWakeInterrupt,
                HotStuffRoundImplementation.isMessage,
                HotStuffRoundImplementation.enterEither, hnone, h,
                hcview hn3]
            · simp at h
              simp [HotStuffRoundImplementation.isWakeInterrupt,
                HotStuffRoundImplementation.isMessage,
                HotStuffRoundImplementation.enterEither, hnone, h,
                hcview hn3, hppsend hn1]
          rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk3 hnr3 d
              _ h2 (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0, hP,
            ite_eq_right (fun h => hw (hEVq.mp h))]
          simp
    ·
      have hn1 : ∀ m', codec.dec msg ≠ some (.first m') := by simp [hdec]
      have h2 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              (.message cr src msg ps) := by
        rw [htr3, he, (lockstep_precommit codec d _ cr src msg ps m hdec).2.2.1]
        rfl
      rw [vph_precommit codec (applyCodec pcall0 codec) c.unseal_ st d msg
        _ m hd h0 hdec,
        pph_none codec (applyCodec pcall0 codec) c.unseal_ st d msg _ hn1]
      simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte]
      by_cases hav : AbstractRelayedVote.AcceptVoteHelper (codecPC codec)
          (RelayedVoteAPI.checkViewProof c.unseal_)
          (applyCodec pcall0 codec).second.p st.extra.second.p.params
          st.extra.second.p.priv st.nodes.length st.nodes[d]!.get!.second.p
          d msg (EnumeratedNetwork.signMessages crypto ps src)
      ·
        exact absurd hav.2.2.2.2.2 (by rw [h0]; simp)
      · by_cases hcm : AbstractRelayedVote.AcceptCertificateMessageHelper
            (codecPC codec) (RelayedVoteAPI.checkViewProof c.unseal_)
            (applyCodec pcall0 codec).second.p st.extra.second.p.params
            st.extra.second.p.priv st.nodes.length st.nodes[d]!.get!.second.p
            d msg (EnumeratedNetwork.signMessages crypto ps src)
        · have hmp := messageProof_cert (applyCodec pcall0 codec).second.p
            (qv_decodeExclusive hq3) msg _ hcm.2.1
          have hu : (c.unseal_ ((applyCodec pcall0 codec).second.p.decodeCert
              msg (EnumeratedNetwork.signMessages crypto ps src)).get!.2.2.get!
              ()).isSome := by
            rcases hcm.2.2.2.2.1 with h | h
            · rw [h0] at h; cases h
            · exact h.2
          rw [vote_nextNodeLocal_vproof_msg_cert _ _ _ _ _ _ _ _ _ hk3 hnr3 d
              _ cr src msg ps h2 hav hcm h0,
            ite_eq_left (show EntersView (codecPC codec)
              (HotStuffRoundAPI.checkViewProof c.unseal_)
              (applyCodec pcall0 codec).second.p st.extra.second.p.params
              st.extra.second.p.priv st.nodes.length
              st.nodes[d]!.get!.second.p d msg
              (EnumeratedNetwork.signMessages crypto ps src) from
                ⟨by rw [h0]; rfl, Or.inr hcm⟩), hmp]
          simp only [Option.isSome_some, Option.get!_some, hu, and_self,
            ↓reduceIte]
          rfl
        · rw [vote_nextNodeLocal_vproof_msg_reject _ _ _ _ _ _ _ _ _ hk3 hnr3
              d _ cr src msg ps h2 hav hcm,
            ite_eq_right (show ¬ EntersView (codecPC codec)
              (HotStuffRoundAPI.checkViewProof c.unseal_)
              (applyCodec pcall0 codec).second.p st.extra.second.p.params
              st.extra.second.p.priv st.nodes.length
              st.nodes[d]!.get!.second.p d msg
              (EnumeratedNetwork.signMessages crypto ps src) from fun h => by
                rcases h.2 with h' | h'
                · exact hav h'
                · exact hcm h')]
          simp only [Option.isSome_none, Bool.false_eq_true, false_and,
            ↓reduceIte]
          exact h0
    ·
      have hn1 : ∀ m', codec.dec msg ≠ some (.first m') := by simp [hdec]
      have hn2 : ∀ m', codec.dec msg ≠ some (.second (.preprepare m')) := by
        simp [hdec]
      have h2 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              .interrupt := by
        rw [htr3, he, (lockstep_commit codec d _ cr src msg ps m hdec).2.2.1]
        rfl
      rw [vph_commit codec (applyCodec pcall0 codec) c.unseal_ st d msg _ m
        hd h0 hdec,
        pph_none codec (applyCodec pcall0 codec) c.unseal_ st d msg _ hn1]
      simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte]
      have hEVq : EntersView (codecC codec)
          (HotStuffRoundAPI.checkViewProof c.unseal_)
          (applyCodec pcall0 codec).second.c st.extra.second.c.params
          st.extra.second.c.priv st.nodes.length st.nodes[d]!.get!.second.c
          d msg (EnumeratedNetwork.signMessages crypto ps src) ↔
          (q.second.c.nowEnterView c.unseal_).isSome := by
        rw [hcv]
        exact ⟨fun h => ⟨hd.1, hd.2, h.1, h.2⟩, fun h => ⟨h.2.2.1, h.2.2.2⟩⟩
      by_cases hw : (q.second.c.nowEnterView c.unseal_).isSome
      · obtain ⟨w, hwx⟩ := Option.isSome_iff_exists.mp hw
        have hP : (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps
                src))).interrupt ()
              = .wake w.1 w.2.1 w.2.2 := by
          show HotStuffRoundImplementation.precommitInterruptHelper q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold HotStuffRoundImplementation.precommitInterruptHelper
            HotStuffRoundImplementation.laterInterruptHelper
          simp [HotStuffRoundImplementation.isWakeInterrupt,
            HotStuffRoundImplementation.isMessage,
            HotStuffRoundImplementation.enterEither, hwx, hppcert hn2,
            hpview hn2]
        rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk3 hnr3 d
            _ h2 (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0, hP,
          ite_eq_left (hEVq.mpr hw)]
        obtain ⟨e1, e2, e3, e4⟩ := hcvs hw
        rw [hwx, Option.get!_some] at e1 e3 e4
        dsimp only at e1 e2 e3 e4
        have e1' : AbstractRelayedVote.messageProof
            (applyCodec pcall0 codec).second.c msg
            (EnumeratedNetwork.signMessages crypto ps src) = w.1 := e1.symm
        have e1'' : AbstractRelayedVote.messageProof
            (pcall0.second.c (codecC codec)) msg
            (EnumeratedNetwork.signMessages crypto ps src) = w.1 := e1.symm
        rw [e1''] at e2 e3 e4
        rw [e1']
        simp only [Option.isSome_some, Option.get!_some, e2, and_self,
          ↓reduceIte]
        rw [e3, e4]
      · have hnone : q.second.c.nowEnterView c.unseal_ = none :=
          Option.not_isSome_iff_eq_none.mp hw
        have hP : (HotStuffRoundImplementation.precommitContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps
                src))).interrupt ()
              = .noop := by
          show HotStuffRoundImplementation.precommitInterruptHelper q c
              (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold HotStuffRoundImplementation.precommitInterruptHelper
            HotStuffRoundImplementation.laterInterruptHelper
          simp [HotStuffRoundImplementation.isWakeInterrupt,
            HotStuffRoundImplementation.isMessage,
            HotStuffRoundImplementation.enterEither, hnone, hppcert hn2,
            hpview hn2, hppsend hn1]
        rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hk3 hnr3 d
            _ h2 (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0, hP,
          ite_eq_right (fun h => hw (hEVq.mp h))]
        simp

theorem abstract_nextNodeLocal_retiring {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (hk : ¬ AbstractHotStuffRound.Broken sp.extra sp.node tr)
    (hr : AbstractHotStuffRound.Retiring sp.time tr) :
    let n' := AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr
    n'.vproof = none ∧ n'.pcert = none ∧ n'.pccert = none ∧ n'.ccert = none ∧
      n'.precv = none ∧ n'.pvote = sp.node.pvote ∧
      n'.pcvote = sp.node.pcvote ∧ n'.cvote = sp.node.cvote ∧
      n'.retired = (sp.node.retired || sp.node.pvote.isSome ||
        sp.node.pcvote.isSome || sp.node.cvote.isSome ||
        (match tr.base with
          | .local_ dest _ _ =>
            sp.leaderok && decide
              (dest = AbstractHotStuffRound.leader sp.extra.params sp.size)
              && sp.extra.send.isSome
          | .global _ => false) || tr.abs.retired) := by
  intro n'
  have hn' :
      n' = AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr :=
      rfl
  clear_value n'
  subst hn'
  unfold AbstractHotStuffRound.nextNodeLocal
  simp only [hk, not_false_eq_true, ↓reduceIte]
  unfold AbstractHotStuffRound.nextNodeRule
  simp only [hr, ↓reduceIte]
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨dest, ctx, l⟩
  · exact absurd hr (by simp [AbstractHotStuffRound.Retiring])
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem abstract_nextNodeViewProof_timeout {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce) (d : Nat)
    (c : HotStuffRoundAPI.Context) (t : Time)
    (hb : tr.base = .local_ d c (.timeout t)) :
    AbstractHotStuffRound.nextNodeViewProof pcall crypto codec sp tr =
      sp.node.vproof := by
  have hw : ¬ AbstractHotStuffRound.InterruptWakeTransitionOk sp.size
      sp.node tr := by
    unfold AbstractHotStuffRound.InterruptWakeTransitionOk; rw [hb]; simp
  unfold AbstractHotStuffRound.nextNodeViewProof
  rw [hb]
  simp only [EnumeratedNetwork.transitionEvent, hw, ↓reduceIte]

theorem abs_not_broken {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce)
    (atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce)
    (hatr : atr.base = tr.base) (hs : Sane st) (hl : LatchStep st tr) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    ¬ AbstractHotStuffRound.Broken (interpretExtraState codec st)
      (interpretNodeHelper st.nodes[d]!.get!) atr := by
  unfold AbstractHotStuffRound.Broken
  rintro (h | ⟨-, h⟩)
  · simp [interpretExtraState, hs] at h
  · apply h
    unfold AbstractHotStuffRound.RetireOk
    rw [hatr, hb]
    intro hr
    exact latchStep_local st tr d c l hl hb hd
        (by simpa [interpretNodeHelper] using hr)

theorem abs_retiring_iff {P1 P2 P3 P4 Nonce : Type} (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce)
    (atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce)
    (hatr : atr.base = tr.base) :
    AbstractHotStuffRound.Retiring st.time atr ↔ RetiringStep st tr := by
  unfold AbstractHotStuffRound.Retiring RetiringStep
  rw [hatr]
  generalize tr.base = b
  rcases b with g | ⟨d, c, l⟩
  · simp
  · cases l <;> simp

theorem reachable_node_next_viewProof {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (id : NodeID)

    (h1 : Invar crypto codec st)
    (hlatch : LatchStep st tr)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h3 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let qyp := AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c))
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy)
    (h4 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩

    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }

    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy

    (interpretNode codec st' id st'.nodes[id]!.get!).vproof =
      (AbstractHotStuffRound.nextNode (interpretPrivateCall pcall0 codec)
        crypto codec ast atr id
        (interpretNode codec st id st.nodes[id]!.get!)).vproof := by
  intro spec1 spec2 spec3 spec4 ctx0 ast atr pcall st'
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h4; exact h4.elim
  have hatr : atr.base = tr.base := rfl
  have hNN : AbstractHotStuffRound.nextNode (interpretPrivateCall pcall0 codec)
      crypto codec ast atr id (interpretNode codec st id st.nodes[id]!.get!) =
      if id = d then AbstractHotStuffRound.nextNodeLocal
                      (interpretPrivateCall pcall0 codec)
        crypto codec (AbstractHotStuffRound.proxy c.unseal_
                      (interpretPrivateCall pcall0 codec)
          crypto ast (interpretNodeHelper st.nodes[id]!.get!)) atr
      else interpretNodeHelper st.nodes[id]!.get! := by
    show (match atr.base with
      | .local_ dest ctx _ => if id = dest then _ else _
      | .global _ => _) = _
    rw [hatr, hb]
    rfl
  rw [hNN]
  by_cases hid : id = d
  · subst hid
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    obtain ⟨q, hq, hq1, hq2, hq3, hq4⟩ :=
        queryOk_dest pcall0 crypto cparams codec st tr qy id c l h3 hb h2
    subst hq
    have hs : Sane st := h1
    have hk := abs_not_broken codec st tr atr hatr hs hlatch id c l hb h2
    show st'.nodes[id]!.get!.second.p.vproof = _
    rw [(next_nodes_extra pcall crypto codec ctx0 st tr (some q)).1]
    by_cases hrs : RetiringStep st tr
    ·
      rw [((nextNodes_dest_retired pcall crypto codec ctx0 st tr q id c l hs
        hlatch hb h2).1 hrs).2.2.2.1]
      exact ((abstract_nextNodeLocal_retiring _ _ _ _ _ hk
        ((abs_retiring_iff st tr atr hatr).2 hrs)).1).symm
    rw [abstract_nextNodeLocal_vproof _ _ _ _ _ hk
        (fun h => hrs ((abs_retiring_iff st tr atr hatr).1 h))]
    by_cases hr0 : RetiredAt st.nodes[id]!.get!
    ·
      obtain ⟨t, ht⟩ := retired_timeout st tr id c l hlatch hb h2 hr0 hrs
      subst ht
      have hcs2 := (vote_contextStepOk_local pcall0 crypto cparams codec st tr q
        id c (.timeout t) hs.2.2.2.2.1 hlatch h3 hb).1
      rw [pNodeAt_local st tr id c _ hb h2] at hcs2
      rw [(nextNodes_dest_timeout pcall crypto codec ctx0 st tr q id c t hs
        hlatch hb h2 hrs hcs2).2.2.1,
        abstract_nextNodeViewProof_timeout _ _ _ _ _ id c t (by rw [hatr, hb])]
      rfl
    · rw [nextNodes_local pcall crypto codec ctx0 st tr (some q) id c l hb h2]
      simp only [getElem!_set_same _ _ _ h2.1, Option.get!_some]
      exact v_proof_dest pcall0 crypto codec ctx0 st tr q id c l atr hb
        (by rw [hatr, hb]) h2 h1.1 hr0 hs.2.2.2.2.1
          (not_broken_children crypto codec st tr ctx0 q id c l hs
            hlatch hb h2).2.1
        (fun h => hrs
            ((transition3_retiring crypto codec tr ctx0 q id c l st hb).1 h))
          hq1 hq2 hq3 hq4
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hid)]
    show st'.nodes[id]!.get!.second.p.vproof =
      st.nodes[id]!.get!.second.p.vproof
    rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1,
      nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy id
        (by rw [hb]; exact Ne.symm hid)]

theorem reachable_node_next_local_commit_certificate
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (id : NodeID)

    (h1 : Invar crypto codec st)
    (hlatch : LatchStep st tr)
    (hret : match tr.base with
      | .local_ dest ctx l =>
        ¬ (dest = id ∧ ctx.retire () = true ∧
            (match l with | .timeout t => t ≤ st.time | _ => True))
      | .global _ => True)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h3 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let qyp := AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c))
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy)
    (h4 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩

    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }

    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy

    (interpretNode codec st' id st'.nodes[id]!.get!).ccert =
      (AbstractHotStuffRound.nextNode (interpretPrivateCall pcall0 codec)
        crypto codec ast atr id
        (interpretNode codec st id st.nodes[id]!.get!)).ccert := by
  intro spec1 spec2 spec3 spec4 ctx0 ast atr pcall st'
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h4; exact h4.elim
  have hatr : atr.base = tr.base := rfl
  have hNN : AbstractHotStuffRound.nextNode (interpretPrivateCall pcall0 codec)
      crypto codec ast atr id (interpretNode codec st id st.nodes[id]!.get!) =
      if id = d then AbstractHotStuffRound.nextNodeLocal
                      (interpretPrivateCall pcall0 codec)
        crypto codec (AbstractHotStuffRound.proxy c.unseal_
                      (interpretPrivateCall pcall0 codec)
          crypto ast (interpretNodeHelper st.nodes[id]!.get!)) atr
      else interpretNodeHelper st.nodes[id]!.get! := by
    show (match atr.base with
      | .local_ dest ctx _ => if id = dest then _ else _
      | .global _ => _) = _
    rw [hatr, hb]
    rfl
  rw [hNN]
  by_cases hid : id = d
  · subst hid
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact commitCert_dest pcall0 crypto cparams codec st tr qy h1
        h3 id c l hb h2
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hid)]
    show st'.nodes[id]!.get!.second.c.recv = st.nodes[id]!.get!.second.c.recv
    rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1,
      nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy id
        (by rw [hb]; exact Ne.symm hid)]

noncomputable def RuleCtxOk {Private Nonce : Type}
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce) : Bool :=
  let ctxstep : Bool := decide (match tr.base with
    | .local_ _ ctx _ =>
      AbstractHotStuffRound.ValidContextExtra sp.extra ctx.unseal_ ∧
        sp.xz.validContext ∧ AbstractHotStuffRound.RetireOk sp.node tr
    | .global _ => True)
  sp.extra.ctxok && ((sp.extra.ctxok && ctxstep) || tr.abs.ctxok)

def PRecv {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ d c _ =>
    AbstractHotStuffRound.PhaseReceiveOk codec pcall.pphase c.unseal_
      sp.xz.psend sp.extra.priv sp.node.pcert.isSome d
      (EnumeratedNetwork.transitionEvent crypto tr.base)
  | .global _ => False

def PCRecv {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ d c _ =>
    AbstractHotStuffRound.PhaseReceiveOk codec pcall.pcphase c.unseal_
      sp.xz.pcsend sp.extra.priv sp.node.pccert.isSome d
      (EnumeratedNetwork.transitionEvent crypto tr.base)
  | .global _ => False

theorem phaseReceiveOk_not_held {Private Message : Type}
    {codec : Codec.Bytes Message}
    {phase : HotStuffRoundAPI.CheckViewProofQ → Private → NodeID →
      Runtime.Message → List Signature → AbstractHotStuffRound.Phase}
    {unseal_ : PreprepareAPI.UnsealQ} {vsend : Option ViewValue}
    {priv : Private} {held : Bool} {id : NodeID} {evt : Event}
    (h : AbstractHotStuffRound.PhaseReceiveOk codec phase unseal_ vsend priv
      held id evt) : held = false := by
  unfold AbstractHotStuffRound.PhaseReceiveOk at h
  split at h
  · simpa using h.2.2.1
  · exact h.elim

theorem abstract_nextNodeLocal_pcert_keep {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (hk : ¬ AbstractHotStuffRound.Broken sp.extra sp.node tr)
    (hr : ¬ AbstractHotStuffRound.Retiring sp.time tr)
    (h : ¬ PRecv pcall crypto codec sp tr ∨ sp.node.pcert.isSome) :
    (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr).pcert =
      sp.node.pcert := by
  obtain ⟨base, abs⟩ := tr
  unfold AbstractHotStuffRound.nextNodeLocal
  simp only [hk, not_false_eq_true, ↓reduceIte]
  unfold AbstractHotStuffRound.nextNodeRule
  simp only [hr, ↓reduceIte]
  rcases base with g | ⟨dest, ctx, l⟩
  · rfl
  have hn : ¬ AbstractHotStuffRound.PhaseReceiveOk codec pcall.pphase
      ctx.unseal_ sp.xz.psend sp.extra.priv sp.node.pcert.isSome dest
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) := by
    intro hp
    rcases h with h | h
    · exact h hp
    · unfold AbstractHotStuffRound.PhaseReceiveOk at hp
      split at hp
      · exact hp.2.2.1 h
      · exact hp
  have hc : ∀ Y : Prop, (_ ∧ Y) = False :=
    fun _ => eq_false fun ⟨h1, _⟩ => hn h1
  dsimp only
  simp only [hc, ↓reduceIte]
  split_ifs
  all_goals first
    | rfl
    | (split <;> (try split) <;> rfl)

theorem abstract_nextNodeLocal_pcert_new {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (d : Nat) (c : HotStuffRoundAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)
    (msg : Runtime.Message) (sigs : List Signature)
    (hb : tr.base = .local_ d c l)
    (hk : ¬ AbstractHotStuffRound.Broken sp.extra sp.node tr)
    (hr : ¬ AbstractHotStuffRound.Retiring sp.time tr)
    (he : EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs)
    (hcr : ¬ AbstractHotStuffRound.CommitReceiveTransitionOk codec
      c.unseal_ pcall sp.xz.csend
      sp.size sp.extra.priv sp.node d
          (EnumeratedNetwork.transitionEvent crypto tr.base))
    (hnpc : ¬ AbstractHotStuffRound.PhaseReceiveOk codec pcall.pcphase
        c.unseal_ sp.xz.pcsend sp.extra.priv sp.node.pccert.isSome d
        (.message msg sigs) ∨ sp.node.pccert.isSome ∨
      RuleCtxOk sp tr = false)
    (hp : AbstractHotStuffRound.PhaseReceiveOk codec pcall.pphase c.unseal_
      sp.xz.psend sp.extra.priv sp.node.pcert.isSome d (.message msg sigs))
    (hs : sp.extra.send.isSome)
    (hv : (AbstractHotStuffRound.nextNodeViewProof pcall crypto codec
        sp tr).isSome) :
    (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr).pcert =
      let rcv := AbstractHotStuffRound.phaseCert pcall.pphase c.unseal_
        sp.extra.priv d (.message msg sigs)
      let pval := if sp.extra.ctxok then sp.extra.send.get!.1 else rcv.2
      let pcrt := { rcv.1 with view := sp.extra.params.view }
      if pcall.certx sp.extra.priv pcrt = some pval then
        some (pcrt, pval, !c.stopped ())
      else sp.node.pcert := by
  unfold AbstractHotStuffRound.nextNodeLocal
  simp only [hk, not_false_eq_true, ↓reduceIte]
  unfold AbstractHotStuffRound.nextNodeRule
  simp only [hr, ↓reduceIte]
  rw [hb] at hcr he
  simp only [hb]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hcr)]
  rw [he]
  try dsimp only
  have hcf : RuleCtxOk sp tr = false → _ := fun h => by
    unfold RuleCtxOk at h; simp only [hb] at h; exact h
  rw [ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨h1, _, _, h3⟩ => by
    rcases hnpc with h | h | h
    · exact h h1
    · exact h1.2.2.1 h
    · rw [hcf h] at h3; cases h3))]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hp, hs, hv⟩)]

theorem abstract_nextNodeLocal_pccert_keep {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (hk : ¬ AbstractHotStuffRound.Broken sp.extra sp.node tr)
    (hr : ¬ AbstractHotStuffRound.Retiring sp.time tr)
    (h : ¬ PCRecv pcall crypto codec sp tr ∨ sp.node.pccert.isSome) :
    (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr).pccert =
      if RuleCtxOk sp tr then sp.node.pccert else tr.abs.pccert := by
  unfold RuleCtxOk
  obtain ⟨base, abs⟩ := tr
  unfold AbstractHotStuffRound.nextNodeLocal
  simp only [hk, not_false_eq_true, ↓reduceIte]
  unfold AbstractHotStuffRound.nextNodeRule
  simp only [hr, ↓reduceIte]
  rcases base with g | ⟨dest, ctx, l⟩
  · rfl
  have hn : ¬ AbstractHotStuffRound.PhaseReceiveOk codec pcall.pcphase
      ctx.unseal_ sp.xz.pcsend sp.extra.priv sp.node.pccert.isSome dest
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) := by
    intro hp
    rcases h with h | h
    · exact h hp
    · unfold AbstractHotStuffRound.PhaseReceiveOk at hp
      split at hp
      · exact hp.2.2.1 h
      · exact hp
  have hc : ∀ Y : Prop, (_ ∧ Y) = False :=
    fun _ => eq_false fun ⟨h1, _⟩ => hn h1
  dsimp only
  simp only [hc, ↓reduceIte]
  split_ifs
  all_goals first
    | rfl
    | (split <;> (try split) <;> rfl)

theorem abstract_nextNodeLocal_pccert_new {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (d : Nat) (c : HotStuffRoundAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)
    (msg : Runtime.Message) (sigs : List Signature)
    (hb : tr.base = .local_ d c l)
    (hk : ¬ AbstractHotStuffRound.Broken sp.extra sp.node tr)
    (hr : ¬ AbstractHotStuffRound.Retiring sp.time tr)
    (he : EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs)
    (hcr : ¬ AbstractHotStuffRound.CommitReceiveTransitionOk codec
      c.unseal_ pcall sp.xz.csend
      sp.size sp.extra.priv sp.node d
          (EnumeratedNetwork.transitionEvent crypto tr.base))
    (hp : AbstractHotStuffRound.PhaseReceiveOk codec pcall.pcphase c.unseal_
      sp.xz.pcsend sp.extra.priv sp.node.pccert.isSome d (.message msg sigs))
    (hs : sp.extra.send.isSome)
    (hv : (AbstractHotStuffRound.nextNodeViewProof pcall crypto codec
        sp tr).isSome) (hc : RuleCtxOk sp tr = true) :
    (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr).pccert =
      let rcv := AbstractHotStuffRound.phaseCert pcall.pcphase c.unseal_
        sp.extra.priv d (.message msg sigs)
      let pval := if sp.extra.ctxok then sp.extra.send.get!.1 else rcv.2
      let pcrt := { rcv.1 with view := sp.extra.params.view }
      if pcall.pccertx sp.extra.priv pcrt = some pval then
        some (pcrt, pval, !c.stopped ())
      else sp.node.pccert := by
  unfold AbstractHotStuffRound.nextNodeLocal
  simp only [hk, not_false_eq_true, ↓reduceIte]
  unfold AbstractHotStuffRound.nextNodeRule
  simp only [hr, ↓reduceIte]
  rw [hb] at hcr he
  simp only [hb]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hcr)]
  rw [he]
  try dsimp only
  have hc' := hc
  unfold RuleCtxOk at hc'
  simp only [hb] at hc'
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hp, hs, hv, hc'⟩)]
  exact ite_eq_left hc'

theorem abstract_nextNodeLocal_off {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (hk : ¬ AbstractHotStuffRound.Broken sp.extra sp.node tr)
    (hr : ¬ AbstractHotStuffRound.Retiring sp.time tr)
    (hc : RuleCtxOk sp tr = false) :
    (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr).pccert =
      tr.abs.pccert ∧
    (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr).cvote =
      tr.abs.cvote := by
  unfold RuleCtxOk at hc
  obtain ⟨base, abs⟩ := tr
  unfold AbstractHotStuffRound.nextNodeLocal
  simp only [hk, not_false_eq_true, ↓reduceIte]
  unfold AbstractHotStuffRound.nextNodeRule
  simp only [hr, ↓reduceIte]
  rcases base with g | ⟨dest, ctx, _ | _ | ⟨cr, src, msg, ps⟩⟩
  all_goals dsimp only at hc ⊢
  all_goals simp only [hc, Bool.false_eq_true, and_false, ↓reduceIte,
    EnumeratedNetwork.transitionEvent,
        apply_ite AbstractHotStuffRound.Node.pccert,
    apply_ite AbstractHotStuffRound.Node.cvote, ite_self, and_self]
  all_goals first
    | done
    | (generalize pcall.phase _ _ _ _ _ = ph
       cases ph <;> simp only [ite_self, and_self])

theorem vote_nextNodeLocal_recv_cases_full {Private Message Nonce : Type}
    (vv : AbstractRelayedVote.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractRelayedVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractRelayedVote.Transition Private Nonce)
    (node : AbstractRelayedVote.Node)
    (hk : ¬ AbstractRelayedVote.Broken ex node tr)
    (hnr : ¬ AbstractRelayedVote.Retiring time tr) (hok : (ex.ctxok &&
      ((ex.ctxok && decide (AbstractRelayedVote.ContextStepOk node tr)) ||
      tr.abs.ctxok)) = true) :
    (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time tr
        node).recv = node.recv ∨
    (node.recv = none ∧ ∃ d ctx cr src lmsg ps, tr.base = .local_ d ctx
      (.message cr src lmsg ps) ∧
      AbstractRelayedVote.AcceptCertificateHelper codec
        (RelayedVoteAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv send
          size node d lmsg (EnumeratedNetwork.signMessages crypto ps src) ∧
      let sigs := EnumeratedNetwork.signMessages crypto ps src
      let vote := (vv.decode lmsg sigs).get!
      let cert : ValueCertificate :=
        { view := ex.params.view, votedata := vote.raw,
          voters := vv.newCertificate ex.priv d vote.src vote.raw sigs }
      vv.certx ex.priv cert = some vote.val ∧
      (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
        tr node).recv = some (cert, vote.val)) ∨
    (node.recv = none ∧ ∃ d ctx cr src lmsg ps, tr.base = .local_ d ctx
      (.message cr src lmsg ps) ∧
      AbstractRelayedVote.AcceptRelayedCertificateHelper codec
        (RelayedVoteAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv send
          size node d lmsg (EnumeratedNetwork.signMessages crypto ps src) ∧
      let sigs := EnumeratedNetwork.signMessages crypto ps src
      let dc := (vv.decodeCert lmsg sigs).get!
      let cert : ValueCertificate :=
        { view := ex.params.view, votedata := dc.1, voters := dc.2.1 }
      (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
        tr node).recv = some (cert, send.get!)) := by
  generalize hR :
      (AbstractRelayedVote.nextNodeLocal vv crypto codec send ex size time
      tr node).recv = R
  rw [vote_nextNodeLocal_active _ _ _ _ _ _ _ _ _ hk] at hR
  unfold AbstractRelayedVote.nextNodeActive at hR
  simp only [hnr, ↓reduceIte] at hR
  simp only [hok, ↓reduceIte] at hR
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, _ | _ | ⟨cr, src, lmsg, ps⟩⟩
  · left
    simpa [AbstractRelayedVote.InterruptWakeOk,
      AbstractRelayedVote.InterruptSendOk,
      AbstractRelayedVote.MessageVoteDormantOk,
      AbstractRelayedVote.MessageCertificateDormantOk] using hR.symm
  all_goals simp
      only [EnumeratedNetwork.transitionEvent,
          apply_ite AbstractRelayedVote.Node.recv]
      at hR
  all_goals generalize ctx.interrupt () = ctrl at hR
  all_goals cases ctrl
  all_goals simp only [ite_self] at hR
  all_goals try (left; exact hR.symm)
  all_goals split_ifs at hR with h1 h2 h3 h4 h5 h6
  all_goals try (left; exact hR.symm)
  all_goals first
    | (right; left
       obtain ⟨hr1, hr2⟩ := h4
       exact ⟨by simpa [Option.isNone_iff_eq_none] using hr1.2.2.2.1, _, _, _,
         _, _, _, rfl, hr1, hr2, hR.symm⟩)
    | (right; right
       exact ⟨by simpa [Option.isNone_iff_eq_none] using h6.2.2.1, _, _, _,
         _, _, _, rfl, h6, hR.symm⟩)

theorem interpretSend_of_prepare {P1 P2 P3 P4 Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State P1 P2 P3 P4)
    (h1 : Invar crypto codec st) (hps : (computePrepareSend st.nodes).isSome) :
    (interpretSend st).isSome ∧
    (InterpretContextOkNode st → (interpretSend st).get!.1 =
        (computePrepareSend st.nodes).get!) := by
  have hs : Sane st := h1
  obtain ⟨k, hk, hkn, hks⟩ := computePrepareSend_isSome_node st.nodes hps
  have hps' : st.nodes[k]!.get!.second.pp.send.isSome := by rw [hks]; exact hps
  obtain ⟨hni, -, -, -, -, -, -, -, -, -, -, hsl, -⟩ := hs
  by_cases hpp : st.extra.first.send.isSome
  · have hIS : interpretSend st =
        some (st.extra.first.send.get!.1, some st.extra.first.send.get!.2) := by
      unfold interpretSend; simp [hpp]
    rw [hIS]
    refine ⟨rfl, fun hcn => ?_⟩
    obtain ⟨-, -, -, -, -, -, -, -, hck, -⟩ := hcn k ⟨hk, hkn⟩
    have hck' := hck ⟨leaderOkA_to_c st (hsl hpp), hpp, hps'⟩
    rw [← hks]
    simp only [Option.get!_some]
    rw [hck']
  ·
    have hlv : ¬ LeaderOkA st := fun ha => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hh2, -⟩ := hni k ⟨hk, hkn⟩
      exact hpp (hh2 ⟨hps', leaderOkA_to_c st ha⟩)
    have hIS :
        interpretSend st = some ((computePrepareSend st.nodes).get!, none) := by
      unfold interpretSend; dsimp only
      rw [ite_eq_right_of_eq_false _ _ (eq_false hpp),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨hlv, hps⟩)]
    rw [hIS]
    exact ⟨rfl, fun _ => rfl⟩

theorem interpretSend_of_precommit {P1 P2 P3 P4 Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State P1 P2 P3 P4) (h1 : Invar crypto codec st)
    (hps : (computePrecommitSend st.nodes).isSome) : (interpretSend st).isSome ∧
    (InterpretContextOkNode st → (interpretSend st).get!.1 =
        (computePrecommitSend st.nodes).get!) := by
  obtain ⟨k, hk, hkn, hks⟩ := computePrecommitSend_isSome_node st.nodes hps
  have hps' : st.nodes[k]!.get!.second.p.send.isSome := by rw [hks]; exact hps
  obtain ⟨-, -, -, -, -, -, -, -, -, hr3, -⟩ := h1.1 k ⟨hk, hkn⟩
  obtain ⟨hp, hpv⟩ := hr3 hps'
  obtain ⟨h1', h2'⟩ := interpretSend_of_prepare crypto codec st h1 hp
  refine ⟨h1', fun hcn => ?_⟩
  rw [h2' hcn, ← hpv, hks]

theorem abstract_vproof_enter_prepare {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce)
    (d : Nat) (c : HotStuffRoundAPI.Context) (cr : Time) (src : NodeID)
    (lmsg : EnumeratedNetwork.Message) (ps : List
        (EnumeratedNetwork.Message × Nonce)) (m : M2)
    (hatrb : atr.base = .local_ d c (.message cr src lmsg ps))
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (h0 : st.nodes[d]!.get!.second.p.vproof = none)
    (hdec : codec.dec lmsg = some (.second (.preprepare m)))
    (hev : EntersView (codecP codec) (HotStuffRoundAPI.checkViewProof c.unseal_)
      (applyCodec pcall0 codec).second.pp st.extra.second.pp.params
      st.extra.second.pp.priv st.nodes.length st.nodes[d]!.get!.second.pp
      d lmsg (EnumeratedNetwork.signMessages crypto ps src))
    (hu : (c.unseal_ (AbstractRelayedVote.messageProof
      (applyCodec pcall0 codec).second.pp lmsg
      (EnumeratedNetwork.signMessages crypto ps src)) ()).isSome) :
    (AbstractHotStuffRound.nextNodeViewProof
      (interpretPrivateCall pcall0 codec) crypto codec
      (AbstractHotStuffRound.proxy c.unseal_ (interpretPrivateCall pcall0 codec)
        crypto (ProofBuilder.semiInterpretStateExtra codec
          interpretExtraState interpretNode st)
        (interpretNodeHelper st.nodes[d]!.get!)) atr).isSome := by
  unfold AbstractHotStuffRound.nextNodeViewProof
  rw [hatrb]
  dsimp only
  simp only [EnumeratedNetwork.transitionEvent, ↓reduceIte]
  unfold AbstractHotStuffRound.nextMessageViewProof
  have hspn0 : (interpretNodeHelper st.nodes[d]!.get!).vproof = none := h0
  have hVP : (interpretPrivateCall pcall0 codec).vproof c.unseal_
        (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
          interpretNode st).extra.priv d lmsg
        (EnumeratedNetwork.signMessages crypto ps src) =
            interpretViewProofHelper codec
          (applyCodec pcall0 codec) c.unseal_ (interpretPrivate st) d lmsg
            (EnumeratedNetwork.signMessages crypto ps src) := rfl
  simp only [AbstractHotStuffRound.proxy_old, hspn0, Option.isNone_none,
    and_true]
  rw [hVP, vph_prepare codec (applyCodec pcall0 codec) c.unseal_ st d lmsg _ m
    hd h0 hdec, ite_eq_left hev]
  simp [hdec, hu]

theorem pc_flag_of_ruleCtxOk {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (q : Query) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h1 : Invar crypto codec st) (hlatch : LatchStep st tr) (h2 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      ProofBuilder.QueryValidity crypto codec (AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c))) st
          tr.base (some q))
    (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
      interpretNode st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr (some q) }
    RuleCtxOk (AbstractHotStuffRound.proxy c.unseal_
        (interpretPrivateCall pcall0 codec) crypto ast
        (interpretNodeHelper st.nodes[d]!.get!)) atr = true →
    InterpretContextOk st ∧
    (st.extra.second.p.ctxok && ((st.extra.second.p.ctxok &&
      decide (AbstractRelayedVote.ContextStepOk st.nodes[d]!.get!.second.p
        (transition3 crypto codec tr ctx0 (some q)))) ||
      (transition3 crypto codec tr ctx0 (some q)).abs.ctxok)) = true := by
  intro spec1 spec2 spec3 spec4 ctx0 ast atr h
  have hs : Sane st := h1
  unfold RuleCtxOk at h
  have hab : atr.base = .local_ d c l := hb
  simp only [hab, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hI, hrest⟩ := h
  have hICO : InterpretContextOk st := of_decide_eq_true hI
  refine ⟨hICO, ?_⟩
  have hpc : st.extra.second.p.ctxok = true := hICO.2.2.1
  simp only [hpc, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
  rcases hrest with ⟨-, -, hvc, -⟩ | hst'
  ·
    left
    have hvcn : AbstractHotStuffRound.ValidContextNodes ast.nodes c.unseal_ :=
      of_decide_eq_true hvc
    have hvp : ValidPrepareContext st.nodes
        (HotStuffRoundImplementation.prepareContext q c
          (EnumeratedNetwork.transitionEvent crypto
            (transition2 crypto codec tr ctx0 (some q)).base)) := by
      intro i hi hv
      have hpv := (hs.1 i hi).1
      have hn :
          HonestNode ast.nodes i (interpretNodeHelper st.nodes[i]!.get!) :=
        honestNode_iff_get!.2 ⟨by
          show i <
              (ProofBuilder.semiInterpretNodes interpretNode codec st).length
          rw [ProofBuilder.semiInterpretNodes_spec]; exact hi.1, by
          show (ProofBuilder.semiInterpretNodes interpretNode
              codec st)[i]!.isSome
          rw [getElem!_interpretNodes, Option.isSome_map]; exact hi.2, by
          show (ProofBuilder.semiInterpretNodes interpretNode codec st)[i]!.get!
            = _
          rw [getElem!_interpretNodes]
          cases hx : st.nodes[i]! with
          | none => rw [hx] at hi; exact absurd hi.2 (by simp)
          | some n => rfl⟩
      have := hvcn i _ hn
      unfold AbstractHotStuffRound.ValidContextAt at this
      show (c.unseal_ st.nodes[i]!.get!.second.pp.vproof.get!.1 ()).isSome
      rw [hpv]
      exact this (by
        show st.nodes[i]!.get!.second.p.vproof.isSome = true
        rw [← hpv]; exact hv)
    have hcs := (vote_contextStepOk_local pcall0 crypto cparams codec st tr q d
      c l hs.2.2.2.2.1 hlatch h2 hb).2.1 hvp
    rw [pcNodeAt_local st tr d c l hb hd] at hcs
    exact hcs
  ·
    have hICO' := of_decide_eq_true hst'
    have hpc' := hICO'.2.2.1
    rw [(next_nodes_extra (applyCodec pcall0 codec) crypto codec ctx0 st tr
      (some q)).2.1, nextExtra_local (applyCodec pcall0 codec) crypto codec
      ctx0 st tr q _ d c l hb hd] at hpc'
    dsimp only at hpc'
    rw [vote_nextExtra_ctxok] at hpc'
    simp only [hpc, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hpc'
    rcases hpc' with h | h
    · left; rw [pcNodeAt_local st tr d c l hb hd] at h; exact h
    · right
      rw [transition3_local crypto codec tr ctx0 q d c l hb]
      exact h

theorem pc_phase_fresh {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (h1 : Invar crypto codec st) (h2 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let qyp := AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c))
      ProofBuilder.QueryValidity crypto codec qyp st tr.base (some q))
    (d : Nat) (c : HotStuffRoundAPI.Context) (cr : Time) (src : NodeID)
    (lmsg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (hb : tr.base = .local_ d c (.message cr src lmsg ps))
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hlatch : LatchStep st tr) (hnrs : ¬ RetiringStep st tr)
    (hcok : st.extra.second.p.ctxok = true)
    (hacc :
      AbstractRelayedVote.AcceptCertificateHelper (codecPC codec)
        (HotStuffRoundAPI.checkViewProof c.unseal_)
        (applyCodec pcall0 codec).second.p st.extra.second.p.params
        st.extra.second.p.priv (computePrecommitSend st.nodes) st.nodes.length
          st.nodes[d]!.get!.second.p d lmsg
          (EnumeratedNetwork.signMessages crypto ps src) ∨
      AbstractRelayedVote.AcceptRelayedCertificateHelper (codecPC codec)
        (HotStuffRoundAPI.checkViewProof c.unseal_)
        (applyCodec pcall0 codec).second.p st.extra.second.p.params
        st.extra.second.p.priv (computePrecommitSend st.nodes) st.nodes.length
          st.nodes[d]!.get!.second.p d lmsg
          (EnumeratedNetwork.signMessages crypto ps src)) :
    let pcall := applyCodec pcall0 codec
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    ∃ cert0 : ValueCertificate,
      interpretPrecommitPhase codec pcall
          (HotStuffRoundAPI.checkViewProof c.unseal_)
          (interpretPrivate st) d lmsg
          (EnumeratedNetwork.signMessages crypto ps src) =
        .commit cert0 (computePrecommitSend st.nodes).get! ∧
      (AbstractRelayedVote.nextNodeLocal pcall.second.p crypto (codecPC codec)
        (computePrecommitSend st.nodes) st.extra.second.p
            st.nodes.length st.time
        (transition3 crypto codec tr ctx0
            (some q)) st.nodes[d]!.get!.second.p).recv
        = some ({ cert0 with view := st.extra.second.p.params.view },
          (computePrecommitSend st.nodes).get!) := by
  intro pcall spec1 spec2 spec3 spec4 ctx0
  obtain ⟨q', hq', hq1, hq2, hq3, hq4⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr (some q) d c _ h2 hb hd
  cases hq'
  have hs : Sane st := h1
  obtain ⟨hk2, hk3, hk4⟩ :=
      not_broken_children crypto codec st tr ctx0 q d c _ hs hlatch hb hd
  have hnr : ¬ AbstractRelayedVote.Retiring st.time
      (transition3 crypto codec tr ctx0 (some q)) := fun h =>
      hnrs ((transition3_retiring crypto codec tr ctx0 q d c _ st hb).1 h)
  have hdec : ((codecPC codec).dec lmsg).isSome := by
    rcases hacc with h | h
    · exact h.2.1.2.1
    · exact h.2.1.1
  obtain ⟨m, hm⟩ := decode3_precommit codec lmsg hdec
  have htr := transition3_local crypto codec tr ctx0 q d c _ hb
  rw [(lockstep_precommit codec d _ cr src lmsg ps m hm).2.2.1] at htr
  rcases hacc with hv | hr
  · have hph := interpretPrecommitPhase_vote codec pcall _ st d lmsg _ hd hv
    rw [hv.2.2.2.2.2] at hph
    refine ⟨_, hph, ?_⟩
    have hcert := hq3.2.2.2.2.2.2.2.2.2.1 d lmsg
        (EnumeratedNetwork.signMessages crypto ps src)
        hv.2.1.2.2.2.1 hv.2.2.2.2.1
    rw [vote_nextNodeLocal_recv_accept pcall.second.p crypto (codecPC codec)
      (computePrecommitSend st.nodes) st.extra.second.p st.nodes.length st.time
      (transition3 crypto codec tr ctx0 (some q)) st.nodes[d]!.get!.second.p
      hk3 hnr d
      (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c).second.p
      cr src lmsg ps hcok (by rw [htr]) hv hcert]
    rw [hv.2.2.2.2.2]
  · by_cases hv : AbstractRelayedVote.AcceptCertificateHelper (codecPC codec)
        (HotStuffRoundAPI.checkViewProof c.unseal_) pcall.second.p
        st.extra.second.p.params st.extra.second.p.priv
            (computePrecommitSend st.nodes)
        st.nodes.length st.nodes[d]!.get!.second.p d lmsg
        (EnumeratedNetwork.signMessages crypto ps src)
    · have hph := interpretPrecommitPhase_vote codec pcall _ st d lmsg _ hd hv
      rw [hv.2.2.2.2.2] at hph
      refine ⟨_, hph, ?_⟩
      have hcert := hq3.2.2.2.2.2.2.2.2.2.1 d lmsg
          (EnumeratedNetwork.signMessages crypto ps src)
          hv.2.1.2.2.2.1 hv.2.2.2.2.1
      rw [vote_nextNodeLocal_recv_accept pcall.second.p crypto (codecPC codec)
        (computePrecommitSend st.nodes) st.extra.second.p
            st.nodes.length st.time
        (transition3 crypto codec tr ctx0 (some q)) st.nodes[d]!.get!.second.p
        hk3 hnr d
        (HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c).second.p
        cr src lmsg ps hcok (by rw [htr]) hv hcert]
      rw [hv.2.2.2.2.2]
    refine ⟨_, interpretPrecommitPhase_relayed codec pcall _ st d
        lmsg _ hd hv hr,
      ?_⟩
    have hcs := (⟨by rw [htr]; simp, retireOk_of_not_broken _ _ _ hk3⟩ :
      AbstractRelayedVote.ContextStepOk st.nodes[d]!.get!.second.p
        (transition3 crypto codec tr ctx0 (some q)))
    rw [vote_nextNodeLocal_recv_relayed pcall.second.p crypto (codecPC codec)
      (computePrecommitSend st.nodes) st.extra.second.p st.nodes.length st.time
      (transition3 crypto codec tr ctx0 (some q)) st.nodes[d]!.get!.second.p
      hk3 hnr d
      (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c).second.p
      cr src lmsg ps hcok hcs hq3.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [htr]) hr]

theorem p_phase_fresh {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (h1 : Invar crypto codec st) (h2 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let qyp := AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c))
      ProofBuilder.QueryValidity crypto codec qyp st tr.base (some q))
    (d : Nat) (c : HotStuffRoundAPI.Context) (cr : Time) (src : NodeID)
    (lmsg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (hb : tr.base = .local_ d c (.message cr src lmsg ps))
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hlatch : LatchStep st tr) (hnrs : ¬ RetiringStep st tr)
    (hcok : st.extra.second.pp.ctxok = true)
    (hacc :
      AbstractRelayedVote.AcceptCertificateHelper (codecP codec)
        (HotStuffRoundAPI.checkViewProof c.unseal_)
        (applyCodec pcall0 codec).second.pp st.extra.second.pp.params
        st.extra.second.pp.priv (computePrepareSend st.nodes) st.nodes.length
          st.nodes[d]!.get!.second.pp d lmsg
          (EnumeratedNetwork.signMessages crypto ps src) ∨
      AbstractRelayedVote.AcceptRelayedCertificateHelper (codecP codec)
        (HotStuffRoundAPI.checkViewProof c.unseal_)
        (applyCodec pcall0 codec).second.pp st.extra.second.pp.params
        st.extra.second.pp.priv (computePrepareSend st.nodes) st.nodes.length
          st.nodes[d]!.get!.second.pp d lmsg
          (EnumeratedNetwork.signMessages crypto ps src)) :
    let pcall := applyCodec pcall0 codec
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    ∃ cert0 : ValueCertificate,
      interpretPreparePhase codec pcall
          (HotStuffRoundAPI.checkViewProof c.unseal_)
          (interpretPrivate st) d lmsg
          (EnumeratedNetwork.signMessages crypto ps src) =
        .commit cert0 (computePrepareSend st.nodes).get! ∧
      (AbstractRelayedVote.nextNodeLocal pcall.second.pp crypto (codecP codec)
        (computePrepareSend st.nodes) st.extra.second.pp st.nodes.length st.time
        (transition2 crypto codec tr ctx0
            (some q)) st.nodes[d]!.get!.second.pp).recv
        = some ({ cert0 with view := st.extra.second.pp.params.view },
          (computePrepareSend st.nodes).get!) := by
  intro pcall spec1 spec2 spec3 spec4 ctx0
  obtain ⟨q', hq', hq1, hq2, hq3, hq4⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr (some q) d c _ h2 hb hd
  cases hq'
  have hs : Sane st := h1
  obtain ⟨hk2, hk3, hk4⟩ :=
      not_broken_children crypto codec st tr ctx0 q d c _ hs hlatch hb hd
  have hnr : ¬ AbstractRelayedVote.Retiring st.time
      (transition2 crypto codec tr ctx0 (some q)) := fun h =>
      hnrs ((transition2_retiring crypto codec tr ctx0 q d c _ st hb).1 h)
  have hdec : ((codecP codec).dec lmsg).isSome := by
    rcases hacc with h | h
    · exact h.2.1.2.1
    · exact h.2.1.1
  obtain ⟨m, hm⟩ := decode2_prepare codec lmsg hdec
  have htr := transition2_local crypto codec tr ctx0 q d c _ hb
  rw [(lockstep_prepare codec d _ cr src lmsg ps m hm).2.1] at htr
  rcases hacc with hv | hr
  · have hph := interpretPreparePhase_vote codec pcall _ st d lmsg _ hd hv
    rw [hv.2.2.2.2.2] at hph
    refine ⟨_, hph, ?_⟩
    have hcert := hq2.2.2.2.2.2.2.2.2.2.1 d lmsg
        (EnumeratedNetwork.signMessages crypto ps src)
        hv.2.1.2.2.2.1 hv.2.2.2.2.1
    rw [vote_nextNodeLocal_recv_accept pcall.second.pp crypto (codecP codec)
      (computePrepareSend st.nodes) st.extra.second.pp st.nodes.length st.time
      (transition2 crypto codec tr ctx0 (some q)) st.nodes[d]!.get!.second.pp
      hk2 hnr d
      (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c).second.pp
      cr src lmsg ps hcok (by rw [htr]) hv hcert]
    rw [hv.2.2.2.2.2]
  · by_cases hv : AbstractRelayedVote.AcceptCertificateHelper (codecP codec)
        (HotStuffRoundAPI.checkViewProof c.unseal_) pcall.second.pp
        st.extra.second.pp.params st.extra.second.pp.priv
            (computePrepareSend st.nodes)
        st.nodes.length st.nodes[d]!.get!.second.pp d lmsg
        (EnumeratedNetwork.signMessages crypto ps src)
    · have hph := interpretPreparePhase_vote codec pcall _ st d lmsg _ hd hv
      rw [hv.2.2.2.2.2] at hph
      refine ⟨_, hph, ?_⟩
      have hcert := hq2.2.2.2.2.2.2.2.2.2.1 d lmsg
          (EnumeratedNetwork.signMessages crypto ps src)
          hv.2.1.2.2.2.1 hv.2.2.2.2.1
      rw [vote_nextNodeLocal_recv_accept pcall.second.pp crypto (codecP codec)
        (computePrepareSend st.nodes) st.extra.second.pp st.nodes.length st.time
        (transition2 crypto codec tr ctx0 (some q)) st.nodes[d]!.get!.second.pp
        hk2 hnr d
        (HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c).second.pp
        cr src lmsg ps hcok (by rw [htr]) hv hcert]
      rw [hv.2.2.2.2.2]
    refine ⟨_, interpretPreparePhase_relayed codec pcall _ st d lmsg _ hd hv hr,
      ?_⟩
    have hcs := (⟨by rw [htr]; simp, retireOk_of_not_broken _ _ _ hk2⟩ :
      AbstractRelayedVote.ContextStepOk st.nodes[d]!.get!.second.pp
        (transition2 crypto codec tr ctx0 (some q)))
    rw [vote_nextNodeLocal_recv_relayed pcall.second.pp crypto (codecP codec)
      (computePrepareSend st.nodes) st.extra.second.pp st.nodes.length st.time
      (transition2 crypto codec tr ctx0 (some q)) st.nodes[d]!.get!.second.pp
      hk2 hnr d
      (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c).second.pp
      cr src lmsg ps hcok hcs hq2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [htr]) hr]

theorem p_cert_dest {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (h1 : Invar crypto codec st) (h2 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let qyp := AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c))
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy)
    (d : Nat) (c : HotStuffRoundAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hlatch : LatchStep st tr) (hnrs : ¬ RetiringStep st tr) :
    let pcall := applyCodec pcall0 codec
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    let st' := next pcall crypto codec ctx0 st tr qy
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
      interpretNode st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }
    let avv := interpretPrivateCall pcall0
    (interpretNodeHelper st'.nodes[d]!.get!).pcert =
      (AbstractHotStuffRound.nextNodeLocal (avv codec) crypto codec
        (AbstractHotStuffRound.proxy c.unseal_ (avv codec) crypto ast
          (interpretNodeHelper st.nodes[d]!.get!)) atr).pcert := by
  intro pcall spec1 spec2 spec3 spec4 ctx0 st' ast atr avv
  obtain ⟨q, hq, hq1, hq2, hq3, hq4⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h2 hb hd
  subst hq
  have hs : Sane st := h1
  have hni : NodesInvar st := hs.1
  have hpctx : st.extra.second.pp.ctxok = true := hs.2.2.2.2.1
  have hv1 : st.extra.first.params.view = st.extra.second.pp.params.view :=
    hs.2.2.2.2.2.1
  obtain ⟨hk2, hk3, -⟩ :=
      not_broken_children crypto codec st tr ctx0 q d c l hs hlatch hb hd
  have hnr2 : ¬ AbstractRelayedVote.Retiring st.time
      (transition2 crypto codec tr ctx0 (some q)) := fun h =>
      hnrs ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h)
  have hnr3 : ¬ AbstractRelayedVote.Retiring st.time
      (transition3 crypto codec tr ctx0 (some q)) := fun h =>
      hnrs ((transition3_retiring crypto codec tr ctx0 q d c l st hb).1 h)
  have hatr0 : atr.base = tr.base := rfl
  have hkA := abs_not_broken codec st tr atr hatr0 hs hlatch d c l hb hd
  have hrA : ¬ AbstractHotStuffRound.Retiring st.time atr :=
    fun h => hnrs ((abs_retiring_iff st tr atr hatr0).1 h)
  obtain ⟨hN, -, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr (some q) :=
      hN
  set node := st.nodes[d]!.get! with hnode
  have hniD := hni d hd
  have hRp : st'.nodes[d]!.get!.second.pp =
      AbstractRelayedVote.nextNodeLocal pcall.second.pp crypto (codecP codec)
        (computePrepareSend st.nodes) st.extra.second.pp st.nodes.length
        st.time (transition2 crypto codec tr ctx0 (some q)) node.second.pp := by
    rw [hN, nextNodes_local pcall crypto codec ctx0 st tr (some q) d c l hb hd]
    simp [hd.1, hnode]
  have hRpc : st'.nodes[d]!.get!.second.p =
      AbstractRelayedVote.nextNodeLocal pcall.second.p crypto (codecPC codec)
        (computePrecommitSend st.nodes) st.extra.second.p st.nodes.length
        st.time (transition3 crypto codec tr ctx0 (some q)) node.second.p := by
    rw [hN, nextNodes_local pcall crypto codec ctx0 st tr (some q) d c l hb hd]
    simp [hd.1, hnode]
  have hlen' :
      st'.nodes.length = st.nodes.length := by rw [hN, nextNodes_length]
  have hs' : st'.nodes[d]!.isSome := by rw [hN, nextNodes_isSome]; exact hd.2
  have hatrb : atr.base = .local_ d c l := hb
  have hprep : atr.abs.prepare = st'.nodes[d]!.get!.second.pp.recv := by
    show (match tr.base with
      | .local_ dest _ _ =>
        if dest < st'.nodes.length ∧
            st'.nodes[dest]!.isSome then st'.nodes[dest]!.get!.second.pp.recv
        else none
      | .global _ => none) = _
    rw [hb]
    simp only [hlen', hd.1, hs', and_self, ↓reduceIte]
  have hprc : atr.abs.precommit = st'.nodes[d]!.get!.second.p.recv := by
    show (match tr.base with
      | .local_ dest _ _ =>
        if dest < st'.nodes.length ∧
            st'.nodes[dest]!.isSome then st'.nodes[dest]!.get!.second.p.recv
        else none
      | .global _ => none) = _
    rw [hb]
    simp only [hlen', hd.1, hs', and_self, ↓reduceIte]
  have hcs2 :=
      (vote_contextStepOk_local pcall0 crypto cparams codec st tr q d c l hpctx
      hlatch h2 hb).1
  rw [pNodeAt_local st tr d c l hb hd] at hcs2
  have hok2 : (st.extra.second.pp.ctxok && ((st.extra.second.pp.ctxok &&
      decide (AbstractRelayedVote.ContextStepOk st.nodes[d]!.get!.second.pp
        (transition2 crypto codec tr ctx0 (some q)))) ||
      (transition2 crypto codec tr ctx0 (some q)).abs.ctxok)) = true := by
    rw [hpctx]; simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl hcs2
  have hlhs : (interpretNodeHelper st'.nodes[d]!.get!).pcert =
      if st'.nodes[d]!.get!.second.pp.recv.isSome then
        some (st'.nodes[d]!.get!.second.pp.recv.get!.1,
          st'.nodes[d]!.get!.second.pp.recv.get!.2,
          st'.nodes[d]!.get!.second.p.send.isSome) else none := rfl
  have hspn : (AbstractHotStuffRound.proxy c.unseal_ (avv codec) crypto ast
      (interpretNodeHelper node)).node.pcert =
      if node.second.pp.recv.isSome then
        some (node.second.pp.recv.get!.1, node.second.pp.recv.get!.2,
          node.second.p.send.isSome) else none := rfl
  rw [hlhs]
  have hfresh : (AbstractRelayedVote.nextNodeLocal pcall.second.pp crypto
      (codecP codec) (computePrepareSend st.nodes) st.extra.second.pp
      st.nodes.length st.time (transition2 crypto codec tr ctx0 (some q))
      node.second.pp).recv = node.second.pp.recv ∨
    (node.second.pp.recv = none ∧ ∃ lmsg cr src ps cert,
      l = .message cr src lmsg ps ∧
      (AbstractRelayedVote.AcceptCertificateHelper (codecP codec)
        (RelayedVoteAPI.checkViewProof c.unseal_)
        (pcall0.second.pp (codecP codec)) st.extra.second.pp.params
        st.extra.second.pp.priv (computePrepareSend st.nodes) st.nodes.length
          node.second.pp d lmsg (EnumeratedNetwork.signMessages crypto ps src) ∨
       AbstractRelayedVote.AcceptRelayedCertificateHelper (codecP codec)
        (RelayedVoteAPI.checkViewProof c.unseal_)
        (pcall0.second.pp (codecP codec)) st.extra.second.pp.params
        st.extra.second.pp.priv (computePrepareSend st.nodes) st.nodes.length
          node.second.pp d lmsg
              (EnumeratedNetwork.signMessages crypto ps src)) ∧
      cert.view = st.extra.second.pp.params.view ∧
      pcall.second.pp.certx st.extra.second.pp.priv cert =
        some (computePrepareSend st.nodes).get! ∧
      (AbstractRelayedVote.nextNodeLocal pcall.second.pp crypto
      (codecP codec) (computePrepareSend st.nodes) st.extra.second.pp
      st.nodes.length st.time (transition2 crypto codec tr ctx0 (some q))
      node.second.pp).recv = some (cert, (computePrepareSend st.nodes).get!))
      := by
    rcases vote_nextNodeLocal_recv_cases_full pcall.second.pp crypto
        (codecP codec) (computePrepareSend st.nodes) st.extra.second.pp
        st.nodes.length st.time (transition2 crypto codec tr ctx0 (some q))
        node.second.pp hk2 hnr2 hok2 with
      hk | ⟨h0, d', ctx', cr, src, lmsg, ps, hb2, hacc, hcx, hrv⟩ |
        ⟨h0, d', ctx', cr, src, lmsg, ps, hb2, hacc, hrv⟩
    · exact Or.inl hk
    · rw [transition2_local crypto codec tr ctx0 q d c l hb] at hb2
      obtain ⟨hdd, hcc, hll⟩ :=
          lockstep2_message_inv codec d _ l d' ctx' cr src lmsg ps hb2
      subst hll hdd
      rw [hcc] at hacc
      have hval := hacc.2.2.2.2.2
      rw [hval] at hcx hrv
      exact Or.inr ⟨h0, lmsg, cr, src, ps, _, rfl, Or.inl hacc, rfl, hcx, hrv⟩
    · rw [transition2_local crypto codec tr ctx0 q d c l hb] at hb2
      obtain ⟨hdd, hcc, hll⟩ :=
          lockstep2_message_inv codec d _ l d' ctx' cr src lmsg ps hb2
      subst hll hdd
      rw [hcc] at hacc
      exact Or.inr ⟨h0, lmsg, cr, src, ps, _, rfl, Or.inr hacc, rfl,
        hacc.2.2.2, hrv⟩
  rcases hfresh with hk | ⟨h0, lmsg, cr, src, ps, cert, hl, hacc, hcv, hcx, hrv⟩
  ·
    rw [← hRp] at hk
    rw [hk]
    by_cases hr : node.second.pp.recv.isSome
    · have hpr : ¬ node.second.pp.retired = true := fun h => by
        have := (hniD.2.2.2.1 (Or.inr (Or.inl h))).2.2
        rw [Option.isNone_iff_eq_none] at this
        rw [this] at hr; cases hr
      rw [abstract_nextNodeLocal_pcert_keep _ _ _ _ _ hkA hrA
          (Or.inr (by rw [hspn]; simp [hr])), hspn]
      simp only [hr, ↓reduceIte]
      congr 3
      by_cases hc0 : node.second.p.send.isSome
      · rw [hRpc, vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ hk3 hc0]
      · have hc0' : node.second.p.send = none :=
          Option.not_isSome_iff_eq_none.mp hc0
        rw [hc0', hRpc]
        cases hx : (AbstractRelayedVote.nextNodeLocal pcall.second.p crypto
            (codecPC codec) (computePrecommitSend st.nodes) st.extra.second.p
            st.nodes.length st.time (transition3 crypto codec tr ctx0 (some q))
              node.second.p).send with
        | none => rfl
        | some v =>
          obtain ⟨msg, sigs, -, hacc, -⟩ :=
            precommit_sendFresh_dest pcall0 crypto codec ctx0 st tr q d c l
            hb hpctx hk3 hnr3 hpr hq2 v hc0' hx
          exfalso
          have hnone : node.second.pp.recv.isNone := by
            rcases hacc with h | h
            · exact h.2.2.2.1
            · exact h.2.2.1
          rw [Option.isNone_iff_eq_none] at hnone
          rw [hnone] at hr; cases hr
    · have hr0 : node.second.pp.recv = none :=
        Option.not_isSome_iff_eq_none.mp hr
      have hnrecv : ¬ PRecv (avv codec) crypto codec
          (AbstractHotStuffRound.proxy c.unseal_ (avv codec) crypto ast
            (interpretNodeHelper node)) atr := by
        intro hP
        unfold PRecv at hP
        rw [hatrb] at hP
        cases l with
        | interrupt =>
          simp [AbstractHotStuffRound.PhaseReceiveOk,
            EnumeratedNetwork.transitionEvent] at hP
        | timeout t =>
          simp [AbstractHotStuffRound.PhaseReceiveOk,
            EnumeratedNetwork.transitionEvent] at hP
        | message cr src lmsg ps =>
          simp only [AbstractHotStuffRound.PhaseReceiveOk,
            EnumeratedNetwork.transitionEvent] at hP
          obtain ⟨-, -, -, hph⟩ := hP
          generalize hX : (avv codec).pphase _ _ _ _ _ = X at hph
          cases X with
          | noop => exact hph
          | commit cx vx =>
            have hnn : interpretPreparePhase codec pcall
                (HotStuffRoundAPI.checkViewProof c.unseal_)
                (interpretPrivate st) d lmsg
                (EnumeratedNetwork.signMessages crypto ps src) ≠ .noop :=
              fun hn => by have := hX.symm.trans hn; cases this
            obtain ⟨-, hacc⟩ :=
              interpretPreparePhase_inv codec pcall _ st d lmsg _ hnn
            have hfr := p_phase_fresh pcall0 crypto cparams
              codec st tr q h1 h2 d c cr src lmsg ps hb hd hlatch hnrs hpctx
              hacc
            dsimp only at hfr
            obtain ⟨_, -, hrec⟩ := hfr
            have hk' := hk
            rw [hRp] at hk'
            have e := hk'.symm.trans hrec
            rw [hr0] at e
            cases e
      rw [abstract_nextNodeLocal_pcert_keep _ _ _ _ _ hkA hrA
          (Or.inl hnrecv), hspn]
      simp [hr]
  ·
    subst hl
    have he : EnumeratedNetwork.transitionEvent crypto tr.base =
        .message lmsg (EnumeratedNetwork.signMessages crypto ps src) :=
            by rw [hb]; rfl
    have heA : EnumeratedNetwork.transitionEvent crypto atr.base =
        .message lmsg (EnumeratedNetwork.signMessages crypto ps src) := he
    have hdecP : ((codecP codec).dec lmsg).isSome := by
      rcases hacc with h | h
      · exact h.2.1.2.1
      · exact h.2.1.1
    obtain ⟨m, hm⟩ := decode2_prepare codec lmsg hdecP
    have hps : (computePrepareSend st.nodes).isSome := by
      rcases hacc with h | h
      · exact h.1
      · exact h.1
    have hfr := p_phase_fresh pcall0 crypto cparams codec st tr q h1 h2 d c
      cr src lmsg ps hb hd hlatch hnrs hpctx hacc
    dsimp only at hfr
    obtain ⟨cert0, hph0, hrec0⟩ := hfr
    have hcert0 : cert = { cert0 with view := st.extra.second.pp.params.view }
        := by
      have e := hrv.symm.trans hrec0
      exact (Prod.mk.inj (Option.some.inj e)).1
    have hnret : ¬ RetiredAt node := fun hr => by
      obtain ⟨t, ht⟩ := retired_timeout st tr d c _ hlatch hb hd hr hnrs
      cases ht
    have hpr : ¬ node.second.pp.retired = true :=
      fun h => hnret (Or.inr (Or.inl h))
    have hc0 : node.second.p.send = none := by
      cases hx : node.second.p.send with
      | none => rfl
      | some _ =>
        have := (hniD.2.2.2.2.2.2.2.2.1 hnret (by rw [hx]; rfl)).1
        rw [h0] at this; cases this
    rw [← hRp] at hrv
    rw [hrv]
    simp only [Option.isSome_some, ↓reduceIte, Option.get!_some]
    have hcs' : (st'.nodes[d]!.get!.second.p.send).isSome = !c.stopped () := by
      rw [hRpc]
      by_cases hto : c.stopped () = true
      · rw [hto]
        cases hx : (AbstractRelayedVote.nextNodeLocal pcall.second.p crypto
            (codecPC codec) (computePrecommitSend st.nodes) st.extra.second.p
            st.nodes.length st.time (transition3 crypto codec tr ctx0 (some q))
              node.second.p).send with
        | none => rfl
        | some v =>
          obtain ⟨-, -, -, -, -, hnto⟩ :=
            precommit_sendFresh_dest pcall0 crypto codec ctx0 st tr q d c _ hb
            hpctx hk3 hnr3 hpr hq2 v hc0 hx
          exact absurd hto hnto
      · rw [precommit_send_dest pcall0 crypto codec ctx0 st tr q d c _
          hb hpctx hk3 hnr3 hpr hd hq1 hq2 lmsg _ he hacc hto hc0]
        simp [hto]
    rw [hcs']
    set sp := AbstractHotStuffRound.proxy c.unseal_ (avv codec) crypto ast
      (interpretNodeHelper node) with hsp
    have hncr : ¬ AbstractHotStuffRound.CommitReceiveTransitionOk codec
        c.unseal_ (avv codec) sp.xz.csend sp.size sp.extra.priv sp.node d
          (EnumeratedNetwork.transitionEvent crypto atr.base) := by
      intro h
      rw [heA] at h
      obtain ⟨-, -, hph, -⟩ := h
      have hnn : interpretPhaseHelper codec pcall
          (HotStuffRoundAPI.checkViewProof c.unseal_)
          (interpretPrivate st) d lmsg
              (EnumeratedNetwork.signMessages crypto ps src) ≠
            .noop := by
        intro hn
        have : (avv codec).phase (HotStuffRoundAPI.checkViewProof c.unseal_)
            sp.extra.priv d lmsg
                (EnumeratedNetwork.signMessages crypto ps src) =
              .noop := hn
        rw [this] at hph; exact hph
      obtain ⟨-, hacc4⟩ :=
          interpretPhase_commit_inv codec pcall _ st d lmsg _ hnn
      have hdecC : ((codecC codec).dec lmsg).isSome := by
        rcases hacc4 with h | h
        · exact h.2.1.2.1
        · exact h.2.1.1
      obtain ⟨m4, hm4⟩ := decode4_commit codec lmsg hdecC
      rw [hm] at hm4; cases hm4
    have hnpc : ¬ AbstractHotStuffRound.PhaseReceiveOk codec
        (avv codec).pcphase c.unseal_ sp.xz.pcsend sp.extra.priv
        sp.node.pccert.isSome d
        (.message lmsg (EnumeratedNetwork.signMessages crypto ps src)) ∨
        sp.node.pccert.isSome ∨ RuleCtxOk sp atr = false := by
      left
      intro hP
      obtain ⟨-, -, -, hph⟩ := hP
      generalize hX : (avv codec).pcphase _ _ _ _ _ = X at hph
      cases X with
      | noop => exact hph
      | commit cx vx =>
        have hnn : interpretPrecommitPhase codec pcall
            (HotStuffRoundAPI.checkViewProof c.unseal_) (interpretPrivate st)
            d lmsg (EnumeratedNetwork.signMessages crypto ps src) ≠ .noop :=
          fun hn => by have := hX.symm.trans hn; cases this
        obtain ⟨-, hacc3⟩ :=
          interpretPrecommitPhase_inv codec pcall _ st d lmsg _ hnn
        have hdecPC : ((codecPC codec).dec lmsg).isSome := by
          rcases hacc3 with h | h
          · exact h.2.1.2.1
          · exact h.2.1.1
        obtain ⟨m3, hm3⟩ := decode3_precommit codec lmsg hdecPC
        rw [hm] at hm3; cases hm3
    have hsend : sp.extra.send.isSome :=
        (interpretSend_of_prepare crypto codec st h1 hps).1
    have hvp : (AbstractHotStuffRound.nextNodeViewProof (avv codec) crypto codec
        sp atr).isSome := by
      by_cases hpv : node.second.pp.vproof.isSome
      · have hpcv : node.second.p.vproof.isSome := by rw [← hniD.1]; exact hpv
        rw [← v_proof_dest pcall0 crypto codec ctx0 st tr q d c _ atr hb hatrb
          hd hni hnret hpctx hk3 hnr3
          hq1 hq2 hq3 hq4, vote_nextNodeLocal_vproof_keep _ _ _ _ _ _ _ _ _ hk3
            hnr3 hpcv]
        exact hpcv
      · have h0p : node.second.pp.vproof = none :=
          Option.not_isSome_iff_eq_none.mp hpv
        have h0' : node.second.p.vproof = none := by rw [← hniD.1]; exact h0p
        rcases hacc with h | h
        · exact absurd h.2.2.1 (by rw [h0p]; simp)
        · have hmp := messageProof_cert (applyCodec pcall0 codec).second.pp
            (qv_decodeExclusive hq2) lmsg _ h.2.1.2.1
          exact abstract_vproof_enter_prepare pcall0 crypto codec st atr d c cr
            src lmsg ps m hatrb hd h0' hm ⟨by rw [h0p]; rfl, Or.inr h.2.1⟩
            (by
              rw [hmp]
              rcases h.2.1.2.2.2.2.1 with h' | h'
              · rw [h0p] at h'; cases h'
              · exact h'.2)
    have hxz : sp.xz.psend = computePrepareSend st.nodes :=
      computePrepareSend_interpret codec st
    have hph' : (avv codec).pphase (HotStuffRoundAPI.checkViewProof c.unseal_)
        sp.extra.priv d lmsg (EnumeratedNetwork.signMessages crypto ps src) =
        .commit cert0 (computePrepareSend st.nodes).get! := hph0
    have hpre : AbstractHotStuffRound.PhaseReceiveOk codec (avv codec).pphase
        c.unseal_ sp.xz.psend sp.extra.priv sp.node.pcert.isSome d
        (.message lmsg (EnumeratedNetwork.signMessages crypto ps src)) := by
      refine ⟨by simp [hm], by rw [hxz]; exact hps,
        by rw [hspn]; simp [h0], ?_⟩
      rw [hph', hxz]
    have hrcv : AbstractHotStuffRound.phaseCert (avv codec).pphase c.unseal_
        sp.extra.priv d
        (.message lmsg (EnumeratedNetwork.signMessages crypto ps src)) =
        (cert0, (computePrepareSend st.nodes).get!) := by
      simp only [AbstractHotStuffRound.phaseCert, hph']
    rw [abstract_nextNodeLocal_pcert_new (avv codec) crypto codec sp
      atr d c _ lmsg
      (EnumeratedNetwork.signMessages crypto ps src) hatrb hkA hrA heA
        hncr hnpc hpre hsend hvp]
    dsimp only
    rw [hrcv]
    have hval : (if sp.extra.ctxok = true then sp.extra.send.get!.1 else
        (computePrepareSend st.nodes).get!) =
        (computePrepareSend st.nodes).get! := by
      by_cases hc : sp.extra.ctxok = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        have hICO : InterpretContextOk st := of_decide_eq_true hc
        exact (interpretSend_of_prepare crypto codec st h1 hps).2 hICO.2.2.2.2.1
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    have hview : sp.extra.params.view = cert.view := by rw [hcv]; exact hv1
    have hcert : { cert0 with view := sp.extra.params.view } = cert := by
      rw [hview, hcert0]
    have hcx' : (avv codec).certx sp.extra.priv cert =
        some (computePrepareSend st.nodes).get! := hcx
    simp only [hval, hcert, hcx', ↓reduceIte]

theorem reachable_node_next_local_prepare_receipt
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (id : NodeID)

    (h1 : Invar crypto codec st)
    (hlatch : LatchStep st tr)
    (hret : match tr.base with
      | .local_ dest ctx l =>
        ¬ (dest = id ∧ ctx.retire () = true ∧
            (match l with | .timeout t => t ≤ st.time | _ => True))
      | .global _ => True)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h3 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let qyp := AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c))
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy)
    (h4 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩

    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }

    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy

    (interpretNode codec st' id st'.nodes[id]!.get!).pcert =
      (AbstractHotStuffRound.nextNode (interpretPrivateCall pcall0 codec)
        crypto codec ast atr id
        (interpretNode codec st id st.nodes[id]!.get!)).pcert := by
  intro spec1 spec2 spec3 spec4 ctx0 ast atr pcall st'
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h4; exact h4.elim
  have hatr : atr.base = tr.base := rfl
  have hNN : AbstractHotStuffRound.nextNode (interpretPrivateCall pcall0 codec)
      crypto codec ast atr id (interpretNode codec st id st.nodes[id]!.get!) =
      if id = d then AbstractHotStuffRound.nextNodeLocal
                      (interpretPrivateCall pcall0 codec)
        crypto codec (AbstractHotStuffRound.proxy c.unseal_
                      (interpretPrivateCall pcall0 codec)
          crypto ast (interpretNodeHelper st.nodes[id]!.get!)) atr
      else interpretNodeHelper st.nodes[id]!.get! := by
    show (match atr.base with
      | .local_ dest ctx _ => if id = dest then _ else _
      | .global _ => _) = _
    rw [hatr, hb]
    rfl
  rw [hNN]
  by_cases hid : id = d
  · subst hid
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    have hnrs : ¬ RetiringStep st tr := fun h => by
      rw [hb] at hret
      unfold RetiringStep at h; rw [hb] at h
      exact hret ⟨rfl, h⟩
    exact p_cert_dest pcall0 crypto cparams codec st tr qy h1 h3 id c l
        hb h2 hlatch hnrs
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hid)]
    show (interpretNodeHelper st'.nodes[id]!.get!).pcert =
        (interpretNodeHelper st.nodes[id]!.get!).pcert
    rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1,
      nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy id
        (by rw [hb]; exact Ne.symm hid)]

theorem pc_cert_dest {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (h1 : Invar crypto codec st) (h2 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let qyp := AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c))
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy)
    (d : Nat) (c : HotStuffRoundAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hlatch : LatchStep st tr) (hnrs : ¬ RetiringStep st tr) :
    let pcall := applyCodec pcall0 codec
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    let st' := next pcall crypto codec ctx0 st tr qy
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
      interpretNode st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }
    let avv := interpretPrivateCall pcall0
    (interpretNodeHelper st'.nodes[d]!.get!).pccert =
      (AbstractHotStuffRound.nextNodeLocal (avv codec) crypto codec
        (AbstractHotStuffRound.proxy c.unseal_ (avv codec) crypto ast
          (interpretNodeHelper st.nodes[d]!.get!)) atr).pccert := by
  intro pcall spec1 spec2 spec3 spec4 ctx0 st' ast atr avv
  obtain ⟨q, hq, hq1, hq2, hq3, hq4⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h2 hb hd
  subst hq
  have hs : Sane st := h1
  have hni : NodesInvar st := hs.1
  have hpctx : st.extra.second.pp.ctxok = true := hs.2.2.2.2.1
  have hv2 : st.extra.first.params.view = st.extra.second.p.params.view :=
    hs.2.2.2.2.2.2.1
  obtain ⟨-, hk3, hk4⟩ :=
      not_broken_children crypto codec st tr ctx0 q d c l hs hlatch hb hd
  have hnr3 : ¬ AbstractRelayedVote.Retiring st.time
      (transition3 crypto codec tr ctx0 (some q)) := fun h =>
      hnrs ((transition3_retiring crypto codec tr ctx0 q d c l st hb).1 h)
  have hnr4 : ¬ AbstractRelayedVote.Retiring st.time
      (transition4 crypto codec tr ctx0 (some q)) := fun h =>
      hnrs ((transition4_retiring crypto codec tr ctx0 q d c l st hb).1 h)
  have hatr0 : atr.base = tr.base := rfl
  have hkA := abs_not_broken codec st tr atr hatr0 hs hlatch d c l hb hd
  have hrA : ¬ AbstractHotStuffRound.Retiring st.time atr :=
    fun h => hnrs ((abs_retiring_iff st tr atr hatr0).1 h)
  obtain ⟨hN, -, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr (some q) :=
      hN
  set node := st.nodes[d]!.get! with hnode
  have hniD := hni d hd
  have hRpc : st'.nodes[d]!.get!.second.p =
      AbstractRelayedVote.nextNodeLocal pcall.second.p crypto (codecPC codec)
        (computePrecommitSend st.nodes) st.extra.second.p st.nodes.length
        st.time (transition3 crypto codec tr ctx0 (some q)) node.second.p := by
    rw [hN, nextNodes_local pcall crypto codec ctx0 st tr (some q) d c l hb hd]
    simp [hd.1, hnode]
  have hRc : st'.nodes[d]!.get!.second.c =
      AbstractRelayedVote.nextNodeLocal pcall.second.c crypto (codecC codec)
        (computeCommitSend st.nodes) st.extra.second.c st.nodes.length
        st.time (transition4 crypto codec tr ctx0 (some q)) node.second.c := by
    rw [hN, nextNodes_local pcall crypto codec ctx0 st tr (some q) d c l hb hd]
    simp [hd.1, hnode]
  have hlen' :
      st'.nodes.length = st.nodes.length := by rw [hN, nextNodes_length]
  have hs' : st'.nodes[d]!.isSome := by rw [hN, nextNodes_isSome]; exact hd.2
  have hatrb : atr.base = .local_ d c l := hb
  have hprc : atr.abs.precommit = st'.nodes[d]!.get!.second.p.recv := by
    show (match tr.base with
      | .local_ dest _ _ =>
        if dest < st'.nodes.length ∧
            st'.nodes[dest]!.isSome then st'.nodes[dest]!.get!.second.p.recv
        else none
      | .global _ => none) = _
    rw [hb]
    simp only [hlen', hd.1, hs', and_self, ↓reduceIte]
  have hlhs : (interpretNodeHelper st'.nodes[d]!.get!).pccert =
      if st'.nodes[d]!.get!.second.p.recv.isSome then
        some (st'.nodes[d]!.get!.second.p.recv.get!.1,
          st'.nodes[d]!.get!.second.p.recv.get!.2,
          st'.nodes[d]!.get!.second.c.send.isSome) else none := rfl
  have hspn : (AbstractHotStuffRound.proxy c.unseal_ (avv codec) crypto ast
      (interpretNodeHelper node)).node.pccert =
      if node.second.p.recv.isSome then
        some (node.second.p.recv.get!.1, node.second.p.recv.get!.2,
          node.second.c.send.isSome) else none := rfl
  have hpccw : atr.abs.pccert =
      (interpretNodeHelper st'.nodes[d]!.get!).pccert := by
    show (match tr.base with
      | .local_ dest _ _ =>
        if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome then
          (interpretNodeHelper st'.nodes[dest]!.get!).pccert
        else none
      | .global _ => none) = _
    rw [hb]
    simp only [hlen', hd.1, hs', and_self, ↓reduceIte]
  cases hrc : RuleCtxOk (AbstractHotStuffRound.proxy c.unseal_ (avv codec)
      crypto ast (interpretNodeHelper node)) atr
  ·
    rw [(abstract_nextNodeLocal_off _ _ _ _ _ hkA hrA hrc).1, hpccw]
  obtain ⟨hICO, hok3⟩ := pc_flag_of_ruleCtxOk pcall0 crypto cparams codec st
    tr q d c l h1 hlatch h2 hb hd hrc
  rw [hlhs]
  have hpcok : st.extra.second.p.ctxok = true := hICO.2.2.1
  have hfresh : (AbstractRelayedVote.nextNodeLocal pcall.second.p crypto
      (codecPC codec) (computePrecommitSend st.nodes) st.extra.second.p
      st.nodes.length st.time (transition3 crypto codec tr ctx0 (some q))
      node.second.p).recv = node.second.p.recv ∨
    (node.second.p.recv = none ∧ ∃ lmsg cr src ps cert,
      l = .message cr src lmsg ps ∧
      (AbstractRelayedVote.AcceptCertificateHelper (codecPC codec)
        (RelayedVoteAPI.checkViewProof c.unseal_)
        (pcall0.second.p (codecPC codec)) st.extra.second.p.params
        st.extra.second.p.priv (computePrecommitSend st.nodes)
          st.nodes.length node.second.p d lmsg
          (EnumeratedNetwork.signMessages crypto ps src) ∨
       AbstractRelayedVote.AcceptRelayedCertificateHelper (codecPC codec)
        (RelayedVoteAPI.checkViewProof c.unseal_)
        (pcall0.second.p (codecPC codec)) st.extra.second.p.params
        st.extra.second.p.priv (computePrecommitSend st.nodes)
          st.nodes.length node.second.p d lmsg
          (EnumeratedNetwork.signMessages crypto ps src)) ∧
      cert.view = st.extra.second.p.params.view ∧
      pcall.second.p.certx st.extra.second.p.priv cert =
        some (computePrecommitSend st.nodes).get! ∧
      (AbstractRelayedVote.nextNodeLocal pcall.second.p crypto
      (codecPC codec) (computePrecommitSend st.nodes) st.extra.second.p
      st.nodes.length st.time (transition3 crypto codec tr ctx0 (some q))
      node.second.p).recv = some (cert, (computePrecommitSend st.nodes).get!))
      := by
    rcases vote_nextNodeLocal_recv_cases_full pcall.second.p crypto
        (codecPC codec) (computePrecommitSend st.nodes) st.extra.second.p
        st.nodes.length st.time (transition3 crypto codec tr ctx0 (some q))
        node.second.p hk3 hnr3 hok3 with
      hk | ⟨h0, d', ctx', cr, src, lmsg, ps, hb2, hacc, hcx, hrv⟩ |
        ⟨h0, d', ctx', cr, src, lmsg, ps, hb2, hacc, hrv⟩
    · exact Or.inl hk
    · rw [transition3_local crypto codec tr ctx0 q d c l hb] at hb2
      obtain ⟨hdd, hcc, hll⟩ :=
          lockstep3_message_inv codec d _ l d' ctx' cr src lmsg ps hb2
      subst hll hdd
      rw [hcc] at hacc
      have hval := hacc.2.2.2.2.2
      rw [hval] at hcx hrv
      exact Or.inr ⟨h0, lmsg, cr, src, ps, _, rfl, Or.inl hacc, rfl, hcx, hrv⟩
    · rw [transition3_local crypto codec tr ctx0 q d c l hb] at hb2
      obtain ⟨hdd, hcc, hll⟩ :=
          lockstep3_message_inv codec d _ l d' ctx' cr src lmsg ps hb2
      subst hll hdd
      rw [hcc] at hacc
      exact Or.inr ⟨h0, lmsg, cr, src, ps, _, rfl, Or.inr hacc, rfl,
        hacc.2.2.2, hrv⟩
  rcases hfresh with hk | ⟨h0, lmsg, cr, src, ps, cert, hl, hacc, hcv, hcx, hrv⟩
  ·
    rw [← hRpc] at hk
    rw [hk]
    by_cases hr : node.second.p.recv.isSome
    · rw [abstract_nextNodeLocal_pccert_keep _ _ _ _ _ hkA hrA
          (Or.inr (by rw [hspn]; simp [hr]))]
      simp only [hrc, ↓reduceIte]
      rw [hspn]
      simp only [hr, ↓reduceIte]
      congr 3
      by_cases hr0 : RetiredAt node
      ·
        obtain ⟨t, ht⟩ := retired_timeout st tr d c l hlatch hb hd hr0 hnrs
        subst ht
        have hcs2 := (vote_contextStepOk_local pcall0 crypto cparams codec st
          tr q d c (.timeout t) hpctx hlatch h2 hb).1
        rw [pNodeAt_local st tr d c _ hb hd] at hcs2
        have e := (nextNodes_dest_timeout pcall crypto codec ctx0 st tr q d c t
          hs hlatch hb hd hnrs hcs2).2.2.2.2.2.2.1
        rw [← hN] at e
        rw [e]
      have hpr : ¬ node.second.p.retired = true :=
        fun h => hr0 (Or.inr (Or.inr (Or.inl h)))
      by_cases hc0 : node.second.c.send.isSome
      · rw [hRc, vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ hk4 hc0]
      · have hc0' : node.second.c.send = none :=
          Option.not_isSome_iff_eq_none.mp hc0
        rw [hc0', hRc]
        cases hx : (AbstractRelayedVote.nextNodeLocal pcall.second.c crypto
            (codecC codec) (computeCommitSend st.nodes) st.extra.second.c
            st.nodes.length st.time (transition4 crypto codec tr ctx0 (some q))
              node.second.c).send with
        | none => rfl
        | some v =>
          obtain ⟨msg, sigs, -, hacc, -⟩ :=
            commit_sendFresh_dest pcall0 crypto codec ctx0 st tr q d c l
            hb hpcok hk4 hnr4 hpr hq3 v hc0' hx
          exfalso
          have hnone : node.second.p.recv.isNone := by
            rcases hacc with h | h
            · exact h.2.2.2.1
            · exact h.2.2.1
          rw [Option.isNone_iff_eq_none] at hnone
          rw [hnone] at hr; cases hr
    · have hr0 : node.second.p.recv = none :=
        Option.not_isSome_iff_eq_none.mp hr
      have hnrecv : ¬ PCRecv (avv codec) crypto codec
          (AbstractHotStuffRound.proxy c.unseal_ (avv codec) crypto ast
            (interpretNodeHelper node)) atr := by
        intro hP
        unfold PCRecv at hP
        rw [hatrb] at hP
        cases l with
        | interrupt =>
          simp [AbstractHotStuffRound.PhaseReceiveOk,
            EnumeratedNetwork.transitionEvent] at hP
        | timeout t =>
          simp [AbstractHotStuffRound.PhaseReceiveOk,
            EnumeratedNetwork.transitionEvent] at hP
        | message cr src lmsg ps =>
          simp only [AbstractHotStuffRound.PhaseReceiveOk,
            EnumeratedNetwork.transitionEvent] at hP
          obtain ⟨-, -, -, hph⟩ := hP
          generalize hX : (avv codec).pcphase _ _ _ _ _ = X at hph
          cases X with
          | noop => exact hph
          | commit cx vx =>
            have hnn : interpretPrecommitPhase codec pcall
                (HotStuffRoundAPI.checkViewProof c.unseal_)
                (interpretPrivate st) d lmsg
                (EnumeratedNetwork.signMessages crypto ps src) ≠ .noop :=
              fun hn => by have := hX.symm.trans hn; cases this
            obtain ⟨-, hacc⟩ :=
              interpretPrecommitPhase_inv codec pcall _ st d lmsg _ hnn
            have hfr := pc_phase_fresh pcall0 crypto cparams
              codec st tr q h1 h2 d c cr src lmsg ps hb hd hlatch hnrs hpcok
              hacc
            dsimp only at hfr
            obtain ⟨_, -, hrec⟩ := hfr
            have hk' := hk
            rw [hRpc] at hk'
            have e := hk'.symm.trans hrec
            rw [hr0] at e
            cases e
      rw [abstract_nextNodeLocal_pccert_keep _ _ _ _ _ hkA hrA
          (Or.inl hnrecv)]
      simp only [hrc, ↓reduceIte]
      rw [hspn]
      simp [hr]
  ·
    subst hl
    have he : EnumeratedNetwork.transitionEvent crypto tr.base =
        .message lmsg (EnumeratedNetwork.signMessages crypto ps src) :=
            by rw [hb]; rfl
    have heA : EnumeratedNetwork.transitionEvent crypto atr.base =
        .message lmsg (EnumeratedNetwork.signMessages crypto ps src) := he
    have hdecP : ((codecPC codec).dec lmsg).isSome := by
      rcases hacc with h | h
      · exact h.2.1.2.1
      · exact h.2.1.1
    obtain ⟨m, hm⟩ := decode3_precommit codec lmsg hdecP
    have hps : (computePrecommitSend st.nodes).isSome := by
      rcases hacc with h | h
      · exact h.1
      · exact h.1
    have hfr := pc_phase_fresh pcall0 crypto cparams codec st tr q h1 h2 d c
      cr src lmsg ps hb hd hlatch hnrs hpcok hacc
    dsimp only at hfr
    obtain ⟨cert0, hph0, hrec0⟩ := hfr
    have hcert0 : cert = { cert0 with view := st.extra.second.p.params.view }
        := by
      have e := hrv.symm.trans hrec0
      exact (Prod.mk.inj (Option.some.inj e)).1
    have hnret : ¬ RetiredAt node := fun hr => by
      obtain ⟨t, ht⟩ := retired_timeout st tr d c _ hlatch hb hd hr hnrs
      cases ht
    have hpr : ¬ node.second.p.retired = true :=
      fun h => hnret (Or.inr (Or.inr (Or.inl h)))
    have hc0 : node.second.c.send = none := by
      cases hx : node.second.c.send with
      | none => rfl
      | some _ =>
        obtain ⟨-, -, -, -, -, h6, -⟩ := hICO.2.2.2.2.1 d hd
        have := (h6 hnret (by rw [hx]; rfl)).1
        rw [h0] at this; cases this
    rw [← hRpc] at hrv
    rw [hrv]
    simp only [Option.isSome_some, ↓reduceIte, Option.get!_some]
    have hcs' : (st'.nodes[d]!.get!.second.c.send).isSome = !c.stopped () := by
      rw [hRc]
      by_cases hto : c.stopped () = true
      · rw [hto]
        cases hx : (AbstractRelayedVote.nextNodeLocal pcall.second.c crypto
            (codecC codec) (computeCommitSend st.nodes) st.extra.second.c
            st.nodes.length st.time (transition4 crypto codec tr ctx0 (some q))
              node.second.c).send with
        | none => rfl
        | some v =>
          obtain ⟨-, -, -, -, -, hnto⟩ :=
            commit_sendFresh_dest pcall0 crypto codec ctx0 st tr q d c _ hb
            hpcok hk4 hnr4 hpr hq3 v hc0 hx
          exact absurd hto hnto
      · rw [commit_send_dest pcall0 crypto codec ctx0 st tr q d c _
          hb hpcok hk4 hnr4 hpr hd hq1 hq3 lmsg _ he hacc hto hc0]
        simp [hto]
    rw [hcs']
    set sp := AbstractHotStuffRound.proxy c.unseal_ (avv codec) crypto ast
      (interpretNodeHelper node) with hsp
    have hncr : ¬ AbstractHotStuffRound.CommitReceiveTransitionOk codec
        c.unseal_ (avv codec) sp.xz.csend sp.size sp.extra.priv sp.node d
          (EnumeratedNetwork.transitionEvent crypto atr.base) := by
      intro h
      rw [heA] at h
      obtain ⟨-, -, hph, -⟩ := h
      have hnn : interpretPhaseHelper codec pcall
          (HotStuffRoundAPI.checkViewProof c.unseal_)
          (interpretPrivate st) d lmsg
              (EnumeratedNetwork.signMessages crypto ps src) ≠
            .noop := by
        intro hn
        have : (avv codec).phase (HotStuffRoundAPI.checkViewProof c.unseal_)
            sp.extra.priv d lmsg
                (EnumeratedNetwork.signMessages crypto ps src) =
              .noop := hn
        rw [this] at hph; exact hph
      obtain ⟨-, hacc4⟩ :=
          interpretPhase_commit_inv codec pcall _ st d lmsg _ hnn
      have hdecC : ((codecC codec).dec lmsg).isSome := by
        rcases hacc4 with h | h
        · exact h.2.1.2.1
        · exact h.2.1.1
      obtain ⟨m4, hm4⟩ := decode4_commit codec lmsg hdecC
      rw [hm] at hm4; cases hm4
    have hsend : sp.extra.send.isSome :=
        (interpretSend_of_precommit crypto codec st h1 hps).1
    have hvp : (AbstractHotStuffRound.nextNodeViewProof (avv codec) crypto codec
        sp atr).isSome := by
      have hb3 : (transition3 crypto codec tr ctx0 (some q)).base = .local_ d
          (HotStuffRoundImplementation.context codec
            (EnumeratedNetwork.transitionEvent crypto tr.base) q c).second.p
            (.message cr src lmsg ps) := by
        rw [transition3_local crypto codec tr ctx0 q d c _ hb,
          (lockstep_precommit codec d _ cr src lmsg ps m hm).2.2.1]
      rw [← v_proof_dest pcall0 crypto codec ctx0 st tr q d c _ atr hb hatrb
        hd hni hnret hpctx hk3 hnr3 hq1 hq2 hq3 hq4]
      by_cases hpcv : node.second.p.vproof.isSome
      · rw [vote_nextNodeLocal_vproof_keep _ _ _ _ _ _ _ _ _ hk3 hnr3 hpcv]
        exact hpcv
      · have h0' : node.second.p.vproof = none :=
          Option.not_isSome_iff_eq_none.mp hpcv
        rcases hacc with h | h
        · exact absurd h.2.2.1 (by rw [h0']; simp)
        · by_cases hav : AbstractRelayedVote.AcceptVoteHelper (codecPC codec)
              (RelayedVoteAPI.checkViewProof
                (HotStuffRoundImplementation.context codec
                  (EnumeratedNetwork.transitionEvent crypto tr.base) q
                    c).second.p.unseal_)
              pcall.second.p st.extra.second.p.params st.extra.second.p.priv
              st.nodes.length node.second.p d lmsg
              (EnumeratedNetwork.signMessages crypto ps src)
          ·
            exfalso; unfold AbstractRelayedVote.AcceptVoteHelper at hav; simp [h0'] at hav
          · rw [vote_nextNodeLocal_vproof_msg_cert _ _ _ _ _ _ _ _ _ hk3 hnr3
              d _ cr src lmsg ps hb3 hav h.2.1 h0']
            rfl
    have hxz : sp.xz.pcsend = computePrecommitSend st.nodes :=
      computePrecommitSend_interpret codec st
    have hph' : (avv codec).pcphase (HotStuffRoundAPI.checkViewProof c.unseal_)
        sp.extra.priv d lmsg (EnumeratedNetwork.signMessages crypto ps src) =
        .commit cert0 (computePrecommitSend st.nodes).get! := hph0
    have hpre : AbstractHotStuffRound.PhaseReceiveOk codec (avv codec).pcphase
        c.unseal_ sp.xz.pcsend sp.extra.priv sp.node.pccert.isSome d
        (.message lmsg (EnumeratedNetwork.signMessages crypto ps src)) := by
      refine ⟨by simp [hm], by rw [hxz]; exact hps,
        by rw [hspn]; simp [h0], ?_⟩
      rw [hph', hxz]
    have hrcv : AbstractHotStuffRound.phaseCert (avv codec).pcphase c.unseal_
        sp.extra.priv d
        (.message lmsg (EnumeratedNetwork.signMessages crypto ps src)) =
        (cert0, (computePrecommitSend st.nodes).get!) := by
      simp only [AbstractHotStuffRound.phaseCert, hph']
    rw [abstract_nextNodeLocal_pccert_new (avv codec) crypto codec sp
      atr d c _ lmsg
      (EnumeratedNetwork.signMessages crypto ps src) hatrb hkA hrA heA
        hncr hpre hsend hvp hrc]
    dsimp only
    rw [hrcv]
    have hval : (if sp.extra.ctxok = true then sp.extra.send.get!.1 else
        (computePrecommitSend st.nodes).get!) =
        (computePrecommitSend st.nodes).get! := by
      by_cases hc : sp.extra.ctxok = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        have hICO : InterpretContextOk st := of_decide_eq_true hc
        exact (interpretSend_of_precommit crypto codec st h1 hps).2
            hICO.2.2.2.2.1
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    have hview : sp.extra.params.view = cert.view := by rw [hcv]; exact hv2
    have hcert : { cert0 with view := sp.extra.params.view } = cert := by
      rw [hview, hcert0]
    have hcx' : (avv codec).pccertx sp.extra.priv cert =
        some (computePrecommitSend st.nodes).get! := hcx
    simp only [hval, hcert, hcx', ↓reduceIte]

theorem reachable_node_next_local_precommit_receipt
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (id : NodeID)

    (h1 : Invar crypto codec st)
    (hlatch : LatchStep st tr)
    (hret : match tr.base with
      | .local_ dest ctx l =>
        ¬ (dest = id ∧ ctx.retire () = true ∧
            (match l with | .timeout t => t ≤ st.time | _ => True))
      | .global _ => True)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h3 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let qyp := AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c))
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy)
    (h4 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩

    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }

    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy

    (interpretNode codec st' id st'.nodes[id]!.get!).pccert =
      (AbstractHotStuffRound.nextNode (interpretPrivateCall pcall0 codec)
        crypto codec ast atr id
        (interpretNode codec st id st.nodes[id]!.get!)).pccert := by
  intro spec1 spec2 spec3 spec4 ctx0 ast atr pcall st'
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h4; exact h4.elim
  have hatr : atr.base = tr.base := rfl
  have hNN : AbstractHotStuffRound.nextNode (interpretPrivateCall pcall0 codec)
      crypto codec ast atr id (interpretNode codec st id st.nodes[id]!.get!) =
      if id = d then AbstractHotStuffRound.nextNodeLocal
                      (interpretPrivateCall pcall0 codec)
        crypto codec (AbstractHotStuffRound.proxy c.unseal_
                      (interpretPrivateCall pcall0 codec)
          crypto ast (interpretNodeHelper st.nodes[id]!.get!)) atr
      else interpretNodeHelper st.nodes[id]!.get! := by
    show (match atr.base with
      | .local_ dest ctx _ => if id = dest then _ else _
      | .global _ => _) = _
    rw [hatr, hb]
    rfl
  rw [hNN]
  by_cases hid : id = d
  · subst hid
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    have hnrs : ¬ RetiringStep st tr := fun h => by
      rw [hb] at hret
      unfold RetiringStep at h; rw [hb] at h
      exact hret ⟨rfl, h⟩
    exact pc_cert_dest pcall0 crypto cparams codec st tr qy h1 h3 id c l
        hb h2 hlatch hnrs
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hid)]
    show (interpretNodeHelper st'.nodes[id]!.get!).pccert =
        (interpretNodeHelper st.nodes[id]!.get!).pccert
    rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1,
      nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy id
        (by rw [hb]; exact Ne.symm hid)]

theorem abstract_nextNodeLocal_precv {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l)
    (hr : ¬ AbstractHotStuffRound.Retiring sp.time tr) :
    (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr).precv =
      if sp.node.precv.isSome then sp.node.precv
      else if tr.abs.precv.isSome ∧
          AbstractHotStuffRound.PrecvAdopted pcall crypto sp tr then
        tr.abs.precv
      else sp.node.precv := by
  have e : (AbstractHotStuffRound.nextNodeLocal pcall crypto
      codec sp tr).precv =
      (AbstractHotStuffRound.nextNodeRule pcall crypto codec sp tr).precv := by
    unfold AbstractHotStuffRound.nextNodeLocal; split <;> rfl
  rw [e]
  unfold AbstractHotStuffRound.nextNodeRule
  unfold AbstractHotStuffRound.PrecvAdopted
  simp only [hr, ↓reduceIte, hb]
  generalize (if sp.node.precv.isSome = true then sp.node.precv
      else if tr.abs.precv.isSome = true ∧
          (match l with
            | .message _ src msg ps =>
              pcall.pproof c.unseal_ sp.extra.priv d msg
                  (EnumeratedNetwork.signMessages crypto ps src) =
                  some tr.abs.precv.get!.2
            | _ => False) ∧
          (c.unseal_ tr.abs.precv.get!.2 ()).isSome = true ∧
          (c.unseal_ tr.abs.precv.get!.2 ()).get!.1 = tr.abs.precv.get!.1 then
        tr.abs.precv
      else sp.node.precv) = P
  repeat' split
  all_goals rfl

theorem precvAdopted_unseal {Private Nonce : Type}
    {pcall : AbstractHotStuffRound.PrivateCall Private}
    {crypto : Cryptosystem Nonce}
    {sp : AbstractHotStuffRound.StateProxy Private}
    {tr : AbstractHotStuffRound.Transition Private Nonce}
    {d : Nat} {c : HotStuffRoundAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (h : AbstractHotStuffRound.PrecvAdopted pcall crypto sp tr)
    (hb : tr.base = .local_ d c l) :
    (c.unseal_ tr.abs.precv.get!.2 ()).isSome ∧
      (c.unseal_ tr.abs.precv.get!.2 ()).get!.1 = tr.abs.precv.get!.1 := by
  unfold AbstractHotStuffRound.PrecvAdopted at h
  rw [hb] at h
  exact h.2

theorem reachable_node_next_precv {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (id : NodeID)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome) (h3 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let qyp := AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c))
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy)
    (h4 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (hs : Sane st) (hlatch : LatchStep st tr)
    (hnrs :
      (match tr.base with | .local_ dest _ _ => dest =
                           id | .global _ => False) →
      ¬ RetiringStep st tr) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩

    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }

    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy
    (interpretNode codec st' id st'.nodes[id]!.get!).precv =
      (AbstractHotStuffRound.nextNode (interpretPrivateCall pcall0 codec)
        crypto codec ast atr id
        (interpretNode codec st id st.nodes[id]!.get!)).precv := by
  intro spec1 spec2 spec3 spec4 ctx0 ast atr pcall st'
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h4; exact h4.elim
  have hatr : atr.base = tr.base := rfl
  have hNN : AbstractHotStuffRound.nextNode (interpretPrivateCall pcall0 codec)
      crypto codec ast atr id (interpretNode codec st id st.nodes[id]!.get!) =
      if id = d then AbstractHotStuffRound.nextNodeLocal
                      (interpretPrivateCall pcall0 codec)
        crypto codec (AbstractHotStuffRound.proxy c.unseal_
                      (interpretPrivateCall pcall0 codec)
          crypto ast (interpretNodeHelper st.nodes[id]!.get!)) atr
      else interpretNodeHelper st.nodes[id]!.get! := by
    show (match atr.base with
      | .local_ dest ctx _ => if id = dest then _ else _
      | .global _ => _) = _
    rw [hatr, hb]
    rfl
  rw [hNN]
  obtain ⟨hN, -, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr qy
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr qy := hN
  by_cases hid : id = d
  · subst hid
    have hnr : ¬ RetiringStep st tr := hnrs (by rw [hb])
    obtain ⟨q, rfl⟩ :=
        queryValidity_some crypto codec _ st tr.base qy h3 id c l hb h2
    have hnr1 : ¬ _root_.AbstractPreprepare.Retiring st.time
        (transition1 crypto codec tr ctx0 (some q)) := fun h =>
        hnr ((transition1_retiring crypto codec tr ctx0 q id c l st hb).1 h)
    have hl1 :=
        (latchStep_children crypto codec st tr ctx0 q id c l hlatch hb h2).1
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl),
      abstract_nextNodeLocal_precv _ _ _ _ _ id c l (by rw [hatr, hb])
        (fun h => hnr ((abs_retiring_iff st tr atr hatr).1 h))]
    set node := st.nodes[id]!.get! with hnode
    have hRpp : st'.nodes[id]!.get!.first =
        _root_.AbstractPreprepare.nextNodeLocal crypto (codecPP codec)
        pcall.first st.extra.first (decide (LeaderOkC st)) (leader st) st.time
        (transition1 crypto codec tr ctx0 (some q)) node.first := by
      rw [hN, nextNodes_local pcall crypto codec ctx0 st tr
          (some q) id c l hb h2]
      simp [h2.1, hnode]
    have hlen' :
        st'.nodes.length = st.nodes.length := by rw [hN, nextNodes_length]
    have hs' : st'.nodes[id]!.isSome := by rw [hN, nextNodes_isSome]; exact h2.2
    have hprecv : atr.abs.precv = st'.nodes[id]!.get!.first.recv := by
      show (match tr.base with
        | .local_ dest _ _ =>
          if dest < st'.nodes.length ∧
              st'.nodes[dest]!.isSome then st'.nodes[dest]!.get!.first.recv
          else none
        | .global _ => none) = _
      rw [hb]
      simp only [hlen', h2.1, hs', and_self, ↓reduceIte]
    have hsn : (AbstractHotStuffRound.proxy c.unseal_
        (interpretPrivateCall pcall0 codec) crypto
        ast (interpretNodeHelper node)).node.precv = node.first.recv := rfl
    show st'.nodes[id]!.get!.first.recv = _
    rw [hsn, hprecv, hRpp]
    by_cases hr : node.first.recv.isSome
    · rw [preprepare_nextNodeLocal_recv _ _ _ _ _ _ _ _ _ hr hnr1 hl1,
        ite_eq_left_of_eq_true _ _ (eq_true hr)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)]
      rcases preprepare_nextNodeLocal_cases crypto (codecPP codec) pcall.first
          st.extra.first _ _ _
          (transition1 crypto codec tr ctx0 (some q)) node.first hnr1
            hl1 with hk | ⟨-, d1, ctx1, l1, msg, sigs, hb1, hev, hacc, hrec⟩
      · rw [hk, ite_eq_right_of_eq_false _ _ (eq_false (by simp [hr]))]
      · rw [hrec]
        have hctx : ctx1.unseal_ = c.unseal_ := by
          rw [transition1_local crypto codec tr ctx0 q id c l hb] at hb1
          obtain ⟨l', hl', -⟩ :=
            sumLockstep1_local codec id (HotStuffRoundImplementation.context
            codec (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
          rw [hl'] at hb1
          simp only [EnumeratedNetwork.Transition.local_.injEq] at hb1
          rw [← hb1.2.1]; rfl
        have hu := hacc.2.2.2.1
        rw [hctx] at hu
        have hb1' := hb1
        rw [transition1_local crypto codec tr ctx0 q id c l hb] at hb1'
        obtain ⟨l', hl', hl''⟩ :=
          sumLockstep1_local codec id (HotStuffRoundImplementation.context
          codec (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
        rw [hl'] at hb1'
        simp only [EnumeratedNetwork.Transition.local_.injEq] at hb1'
        obtain ⟨hd1, -, hl1⟩ := hb1'
        subst hd1
        rw [hb1, ← hl1] at hev
        rw [hctx] at hacc
        rcases hl'' with rfl | rfl
        · rcases hlm : l' with t | _ | ⟨cr, src, lmsg, ps⟩
          · rw [hlm] at hev; simp [EnumeratedNetwork.transitionEvent] at hev
          · rw [hlm] at hev; simp [EnumeratedNetwork.transitionEvent] at hev
          rw [hlm] at hev
          simp only [EnumeratedNetwork.transitionEvent,
            Runtime.Event.message.injEq] at hev
          obtain ⟨rfl, rfl⟩ := hev
          obtain ⟨m, hm⟩ := decode1_preprepare codec lmsg hacc.1
          have hpp :=
            interpretPreprepareProof_some' codec (applyCodec pcall0 codec)
            c.unseal_ st id lmsg (EnumeratedNetwork.signMessages crypto ps src)
              m h2 hm hacc
          have hpp' : (interpretPrivateCall pcall0 codec).pproof c.unseal_
              (AbstractHotStuffRound.proxy c.unseal_
                (interpretPrivateCall pcall0 codec) crypto ast
                (interpretNodeHelper node)).extra.priv id lmsg
              (EnumeratedNetwork.signMessages crypto ps src) =
              some ((applyCodec pcall0 codec).first.decode lmsg).get! := hpp
          have had : AbstractHotStuffRound.PrecvAdopted
              (interpretPrivateCall pcall0 codec) crypto
              (AbstractHotStuffRound.proxy c.unseal_
                (interpretPrivateCall pcall0 codec) crypto ast
                (interpretNodeHelper node)) atr := by
            unfold AbstractHotStuffRound.PrecvAdopted
            rw [hatr, hb, hlm]
            dsimp only
            rw [hprecv, hRpp, hrec]
            simp only [Option.get!_some]
            exact ⟨hpp', by simpa using hu, by simp [hctx]⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, had⟩)]
        · simp [EnumeratedNetwork.transitionEvent] at hev
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hid)]
    show st'.nodes[id]!.get!.first.recv = st.nodes[id]!.get!.first.recv
    rw [hN, nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy id
          (by rw [hb]; exact Ne.symm hid)]

theorem abstract_nextNodeLocal_pvote {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l)
    (hk : ¬ AbstractHotStuffRound.Broken sp.extra sp.node tr)
    (hr : ¬ AbstractHotStuffRound.Retiring sp.time tr) :
    let n' := AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr
    n'.pvote =
      if sp.node.pvote.isNone ∧ sp.node.precv.isNone ∧ n'.precv.isSome ∧
          AbstractHotStuffRound.MayVoteOk c n'.precv.get!.2 ∧
          n'.vproof.isSome then
        some n'.precv.get!.1
      else sp.node.pvote := by
  intro n'
  have hn' :
      n' = AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr :=
      rfl
  clear_value n'
  subst hn'
  obtain ⟨base, abs⟩ := tr
  unfold AbstractHotStuffRound.nextNodeLocal
  simp only [hk, not_false_eq_true, ↓reduceIte]
  unfold AbstractHotStuffRound.nextNodeRule
  simp only [hr, ↓reduceIte]
  rcases base with g | ⟨dest, ctx, _ | _ | ⟨cr, src, msg, ps⟩⟩
  · cases hb
  all_goals
    simp only [EnumeratedNetwork.Transition.local_.injEq] at hb
    obtain ⟨rfl, rfl, -⟩ := hb
  all_goals simp
      only [EnumeratedNetwork.transitionEvent,
          apply_ite AbstractHotStuffRound.Node.pvote,
      apply_ite AbstractHotStuffRound.Node.precv,
      apply_ite AbstractHotStuffRound.Node.vproof, ite_self]
  generalize pcall.phase _ _ _ _ _ = ph
  cases ph <;> simp only [ite_self]

theorem abstract_nextNodeViewProof_pproof {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (d : Nat) (c : HotStuffRoundAPI.Context) (cr : _) (src : _)
    (msg : Runtime.Message) (ps : _)
    (hb : tr.base = .local_ d c (.message cr src msg ps))
    (hdec : (codec.dec msg).isSome)
    (hp : (pcall.pproof c.unseal_ sp.extra.priv d msg
      (EnumeratedNetwork.signMessages crypto ps src)).isSome)
    (hu : (c.unseal_ (pcall.pproof c.unseal_ sp.extra.priv d msg
      (EnumeratedNetwork.signMessages crypto ps src)).get! ()).isSome)
    (hto : ¬ c.stopped () = true) :
    (AbstractHotStuffRound.nextNodeViewProof pcall crypto codec sp tr).isSome
      := by
  by_cases hv : sp.node.vproof.isSome
  · rw [abstract_nextNodeViewProof_keep _ _ _ _ _ hv]; exact hv
  have hv0 : sp.node.vproof = none := Option.not_isSome_iff_eq_none.mp hv
  unfold AbstractHotStuffRound.nextNodeViewProof
  rw [hb]
  simp only [EnumeratedNetwork.transitionEvent, ↓reduceIte]
  unfold AbstractHotStuffRound.nextMessageViewProof
  simp only [hdec, hv0, Option.isNone_none, and_self, ↓reduceIte]
  split_ifs with h1 h2
  · rfl
  · rfl
  · exact absurd ⟨hp, hu, hto⟩ h2

theorem abstract_nextNodeLocal_pvote_held {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (hk : ¬ AbstractHotStuffRound.Broken sp.extra sp.node tr)
    (hnew : sp.node.pvote = none)
    (h' : (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp
      tr).pvote.isSome) :
    let n' := AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr
    n'.vproof.isSome ∧ n'.precv.isSome ∧
      n'.pvote = some n'.precv.get!.1 := by
  intro n'
  by_cases hr : AbstractHotStuffRound.Retiring sp.time tr
  · have := (abstract_nextNodeLocal_retiring pcall crypto codec sp tr hk hr
      ).2.2.2.2.2.1
    rw [this, hnew] at h'; cases h'
  rcases hb : tr.base with g | ⟨d, c, l⟩
  ·
    exfalso
    have e : n'.pvote = sp.node.pvote := by
      show (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp
        tr).pvote = _
      obtain ⟨base, abs⟩ := tr
      unfold AbstractHotStuffRound.nextNodeLocal
      simp only [hk, not_false_eq_true, ↓reduceIte]
      unfold AbstractHotStuffRound.nextNodeRule
      simp only [hr, ↓reduceIte]
      cases hb
      rfl
    change n'.pvote.isSome at h'
    rw [e, hnew] at h'; cases h'
  have hpv := abstract_nextNodeLocal_pvote pcall crypto codec sp tr d c l hb
    hk hr
  dsimp only at hpv
  change n'.pvote.isSome at h'
  change n'.pvote = _ at hpv
  rw [hpv] at h' ⊢
  split_ifs at h' ⊢ with hc
  · exact ⟨hc.2.2.2.2, hc.2.2.1, rfl⟩
  · rw [hnew] at h'; cases h'

theorem reachable_node_next_pvote {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (id : NodeID)

    (h1 : Invar crypto codec st)
    (hlatch : LatchStep st tr)
    (hret : match tr.base with
      | .local_ dest ctx l =>
        ¬ (dest = id ∧ ctx.retire () = true ∧
            (match l with | .timeout t => t ≤ st.time | _ => True))
      | .global _ => True)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h3 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let qyp := AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c))
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy)
    (h4 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩

    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }

    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy

    (interpretNode codec st' id st'.nodes[id]!.get!).pvote =
      (AbstractHotStuffRound.nextNode (interpretPrivateCall pcall0 codec)
        crypto codec ast atr id
        (interpretNode codec st id st.nodes[id]!.get!)).pvote := by
  intro spec1 spec2 spec3 spec4 ctx0 ast atr pcall st'
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h4; exact h4.elim
  have hatr : atr.base = tr.base := rfl
  have hNN : AbstractHotStuffRound.nextNode (interpretPrivateCall pcall0 codec)
      crypto codec ast atr id (interpretNode codec st id st.nodes[id]!.get!) =
      if id = d then AbstractHotStuffRound.nextNodeLocal
                      (interpretPrivateCall pcall0 codec)
        crypto codec (AbstractHotStuffRound.proxy c.unseal_
                      (interpretPrivateCall pcall0 codec)
          crypto ast (interpretNodeHelper st.nodes[id]!.get!)) atr
      else interpretNodeHelper st.nodes[id]!.get! := by
    show (match atr.base with
      | .local_ dest ctx _ => if id = dest then _ else _
      | .global _ => _) = _
    rw [hatr, hb]
    rfl
  rw [hNN]
  obtain ⟨hN, -, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr qy
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr qy := hN
  by_cases hid : id = d
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hid)]
    show st'.nodes[id]!.get!.second.pp.send = st.nodes[id]!.get!.second.pp.send
    rw [hN, nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy id
          (by rw [hb]; exact Ne.symm hid)]
  subst hid
  have hnr : ¬ RetiringStep st tr := fun h => by
    rw [hb] at hret
    unfold RetiringStep at h; rw [hb] at h
    exact hret ⟨rfl, h⟩
  have hpr : (interpretNode codec st' id st'.nodes[id]!.get!).precv =
      (AbstractHotStuffRound.nextNode (interpretPrivateCall pcall0 codec)
        crypto codec ast atr id
        (interpretNode codec st id st.nodes[id]!.get!)).precv :=
    reachable_node_next_precv pcall0 crypto cparams codec st tr qy id
      h2 h3 (by rw [hb]; trivial) h1 hlatch (fun _ => hnr)
  obtain ⟨q, hq, hq1, hq2, hq3, hq4⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy id c l h3 hb h2
  subst hq
  have hs : Sane st := h1
  have hk := abs_not_broken codec st tr atr hatr hs hlatch id c l hb h2
  have hrA : ¬ AbstractHotStuffRound.Retiring st.time atr :=
    fun h => hnr ((abs_retiring_iff st tr atr hatr).1 h)
  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  rw [hNN, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hpr
  have hpv := abstract_nextNodeLocal_pvote (interpretPrivateCall pcall0 codec)
    crypto codec (AbstractHotStuffRound.proxy c.unseal_
      (interpretPrivateCall pcall0 codec) crypto ast
      (interpretNodeHelper st.nodes[id]!.get!)) atr id c l (by rw [hatr, hb])
    hk hrA
  dsimp only at hpv
  have hvp : (interpretNode codec st' id st'.nodes[id]!.get!).vproof =
      (AbstractHotStuffRound.nextNode (interpretPrivateCall pcall0 codec)
        crypto codec ast atr id
        (interpretNode codec st id st.nodes[id]!.get!)).vproof :=
    reachable_node_next_viewProof pcall0 crypto cparams codec st tr (some q) id
      h1 hlatch h2 h3 (by rw [hb]; trivial)
  rw [hNN, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hvp
  rw [hpv, ← hpr, ← hvp]
  rw [abstract_nextNodeLocal_vproof _ _ _ _ _ hk hrA] at hvp
  set node := st.nodes[id]!.get! with hnode
  show st'.nodes[id]!.get!.second.pp.send =
    if node.second.pp.send.isNone ∧ node.first.recv.isNone ∧
        st'.nodes[id]!.get!.first.recv.isSome ∧
        AbstractHotStuffRound.MayVoteOk c
          st'.nodes[id]!.get!.first.recv.get!.2 ∧
        st'.nodes[id]!.get!.second.p.vproof.isSome then
      some st'.nodes[id]!.get!.first.recv.get!.1
    else node.second.pp.send
  obtain ⟨hk2, -, -⟩ :=
      not_broken_children crypto codec st tr ctx0 q id c l hs hlatch hb h2
  have hnr2 : ¬ AbstractRelayedVote.Retiring st.time
      (transition2 crypto codec tr ctx0 (some q)) := fun h =>
      hnr ((transition2_retiring crypto codec tr ctx0 q id c l st hb).1 h)
  have hnr1 : ¬ _root_.AbstractPreprepare.Retiring st.time
      (transition1 crypto codec tr ctx0 (some q)) := fun h =>
      hnr ((transition1_retiring crypto codec tr ctx0 q id c l st hb).1 h)
  have hl1 :=
      (latchStep_children crypto codec st tr ctx0 q id c l hlatch hb h2).1
  have hRp : st'.nodes[id]!.get!.second.pp =
      AbstractRelayedVote.nextNodeLocal pcall.second.pp crypto (codecP codec)
        (computePrepareSend st.nodes) st.extra.second.pp st.nodes.length
        st.time (transition2 crypto codec tr ctx0 (some q))
        node.second.pp := by
    rw [hN, nextNodes_local pcall crypto codec ctx0 st tr (some q) id c l hb h2]
    simp [h2.1, hnode]
  have hRpp : st'.nodes[id]!.get!.first =
      _root_.AbstractPreprepare.nextNodeLocal crypto (codecPP codec)
      pcall.first st.extra.first (decide (LeaderOkC st)) (leader st) st.time
      (transition1 crypto codec tr ctx0 (some q)) node.first := by
    rw [hN, nextNodes_local pcall crypto codec ctx0 st tr (some q) id c l hb h2]
    simp [h2.1, hnode]
  have hacc1 : ∀ s, q.first.nowSendableMessage c.unseal_ () = some s →
      node.first.recv = none ∧ st'.nodes[id]!.get!.first.recv =
        some (s.1, s.2.2) := by
    intro s hsx
    have hs1 : (q.first.nowSendableMessage c.unseal_ ()).isSome := by
      rw [hsx]; rfl
    obtain ⟨msg, sigs, m, he, hm, -, hget⟩ :=
      pp_send_spec pcall0 crypto codec st tr q id c hq1 hs1
    have hacc :=
        ((AbstractPreprepare.nowSendable_old (hq1.1 c.unseal_)).1.mp hs1).2.2
    rw [leaderok_state1, he] at hacc
    simp only [AbstractProtocol2Sum.state1, nodes1_get] at hacc
    rw [hsx, Option.get!_some] at hget
    have hr0 : node.first.recv = none := by
      have := hacc.2.2.2.2.1
      rwa [Option.isNone_iff_eq_none] at this
    refine ⟨hr0, ?_⟩
    rcases hl' : l with t | _ | ⟨cr, src, lmsg, ps⟩
    · rw [hb, hl'] at he; cases he
    · rw [hb, hl'] at he; cases he
    · rw [hb, hl'] at he
      simp only [EnumeratedNetwork.transitionEvent,
          Runtime.Event.message.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [hl'] at hb
      have hb1 : (transition1 crypto codec tr ctx0 (some q)).base = .local_ id
          (HotStuffRoundImplementation.context codec
            (EnumeratedNetwork.transitionEvent crypto tr.base) q c).first
          (.message cr src lmsg ps) := by
        rw [transition1_local crypto codec tr ctx0 q id c _ hb,
          (lockstep_preprepare codec id _ cr src lmsg ps m hm).1]
      rw [hRpp, preprepare_nextNodeLocal_accept crypto (codecPP codec)
        pcall.first st.extra.first _ _ _ _ node.first id _ cr src lmsg ps hb1
        hacc hnr1 hl1, hget]
      rfl
  by_cases hps : node.second.pp.send.isSome
  ·
    have hn : node.second.pp.send.isNone = false := by
      cases hx : node.second.pp.send
      · rw [hx] at hps; cases hps
      · rfl
    simp only [hn, Bool.false_eq_true, false_and, ↓reduceIte]
    rw [hRp, vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ hk2 hps]
  have hps0 : node.second.pp.send = none := Option.not_isSome_iff_eq_none.mp hps
  rw [hps0]
  simp only [Option.isNone_none, true_and]
  rw [hRp]
  cases hx : (AbstractRelayedVote.nextNodeLocal pcall.second.pp crypto
      (codecP codec) (computePrepareSend st.nodes) st.extra.second.pp
      st.nodes.length st.time (transition2 crypto codec tr ctx0 (some q))
      node.second.pp).send with
  | some v =>
    obtain ⟨hto, hs1, hv, hmv⟩ :=
      fresh_prepare_send_dest (pcall0 := pcall0) (crypto := crypto)
        (codec := codec) (ctx0 := ctx0) (st := st) (tr := tr) (q := q)
        (d := id) (c := c) (l := l) hb v hps0 hk2 hnr2 hx
    obtain ⟨s, hsx⟩ := Option.isSome_iff_exists.mp hs1
    obtain ⟨hr0, hr'⟩ := hacc1 s hsx
    have hvs : st'.nodes[id]!.get!.second.p.vproof.isSome := by
      obtain ⟨msg, sigs, m, he, hm, hu, -⟩ :=
        pp_send_spec pcall0 crypto codec st tr q id c hq1 hs1
      have hacc :=
          ((AbstractPreprepare.nowSendable_old (hq1.1 c.unseal_)).1.mp hs1).2.2
      rw [leaderok_state1, he] at hacc
      simp only [AbstractProtocol2Sum.state1, nodes1_get] at hacc
      rcases hl' : l with t | _ | ⟨cr, src, lmsg, ps⟩
      · rw [hb, hl'] at he; cases he
      · rw [hb, hl'] at he; cases he
      rw [hb, hl'] at he
      simp only [EnumeratedNetwork.transitionEvent,
          Runtime.Event.message.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hpp :=
        interpretPreprepareProof_some' codec (applyCodec pcall0 codec)
        c.unseal_ st id lmsg (EnumeratedNetwork.signMessages crypto ps src) m
            h2 hm hacc
      have hpp' : (interpretPrivateCall pcall0 codec).pproof c.unseal_
          (AbstractHotStuffRound.proxy c.unseal_
            (interpretPrivateCall pcall0 codec) crypto ast
            (interpretNodeHelper node)).extra.priv id lmsg
          (EnumeratedNetwork.signMessages crypto ps src) =
          some ((applyCodec pcall0 codec).first.decode lmsg).get! := hpp
      show (interpretNode codec st' id st'.nodes[id]!.get!).vproof.isSome
      rw [hvp]
      refine abstract_nextNodeViewProof_pproof _ crypto codec _ atr id c cr
        src lmsg ps (by rw [hatr, hb, hl']) (by simp [hm]) (by rw [hpp']; rfl)
        (by rw [hpp']; exact hu) (by simpa using hto)
    rw [hsx, Option.get!_some] at hv hmv
    rw [hr0, hr']
    simp only [Option.isNone_none, Option.isSome_some, Option.get!_some,
      true_and]
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨⟨hmv, hto⟩, hvs⟩), hv]
  | none =>
    symm
    apply ite_eq_right_of_eq_false
    apply eq_false
    rintro ⟨hr0, hr', hmv, -⟩
    rw [Option.isNone_iff_eq_none] at hr0
    rcases preprepare_nextNodeLocal_cases crypto (codecPP codec) pcall.first
        st.extra.first _ _ _
        (transition1 crypto codec tr ctx0 (some q)) node.first hnr1
          hl1 with hk' | ⟨-, d1, ctx1, l1, msg, sigs, hb1, he1, hacc, hrec⟩
    · rw [hRpp, hk', hr0] at hr'; cases hr'
    ·
      have hb1' := hb1
      rw [transition1_local crypto codec tr ctx0 q id c l hb] at hb1'
      obtain ⟨l', hl', hl''⟩ := sumLockstep1_local codec id
        (HotStuffRoundImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
      rw [hl'] at hb1'
      simp only [EnumeratedNetwork.Transition.local_.injEq] at hb1'
      obtain ⟨rfl, hc1, rfl⟩ := hb1'
      have hctx : ctx1.unseal_ = c.unseal_ := by rw [← hc1]; rfl
      rw [hb1] at he1
      have hev : EnumeratedNetwork.transitionEvent crypto tr.base =
          .message msg sigs := by
        rcases hl'' with h | h
        · rw [h] at he1; rw [hb]; revert he1
          cases l <;> simp [EnumeratedNetwork.transitionEvent]
        · rw [h] at he1; simp [EnumeratedNetwork.transitionEvent] at he1
      have hacc' : _root_.AbstractPreprepare.AcceptMessage (codecPP codec)
          c.unseal_ pcall.first st.extra.first (decide (LeaderOkC st))
          node.first id (EnumeratedNetwork.transitionEvent crypto tr.base) := by
        rw [hev, ← hctx]; exact hacc
      have hs1 : (q.first.nowSendableMessage c.unseal_ ()).isSome := by
        refine (AbstractPreprepare.nowSendable_old (hq1.1 c.unseal_)).1.mpr
          ⟨?_, ?_, ?_⟩
        · simp only [AbstractProtocol2Sum.state1,
            ← AbstractProtocol2Sum.nodes1_spec]; exact h2.1
        · simp only [AbstractProtocol2Sum.state1, getElem!_sumNodes1,
            Option.isSome_map]; exact h2.2
        · rw [leaderok_state1]
          simp only [AbstractProtocol2Sum.state1, nodes1_get]
          exact hacc'
      obtain ⟨s, hsx⟩ := Option.isSome_iff_exists.mp hs1
      obtain ⟨-, hr2⟩ := hacc1 s hsx
      have hsend := prepare_send_on_preprepare_dest pcall0 crypto codec ctx0 st
        tr q id c l hb h2 hq1 hq3 hq4 hmv.2 (fun s' hs' => by
          rw [hsx] at hs'; cases hs'
          rw [hr2] at hmv
          exact hmv.1) hps0 hr0 hnr1 hl1 hk2 hnr2
        (by rw [← hRpp, hr2]; rfl)
      rw [hx] at hsend; cases hsend

theorem abstract_node_ext (a b : AbstractHotStuffRound.Node)
    (h1 : a.vproof = b.vproof) (h2 : a.pcert = b.pcert)
    (h3 : a.pccert = b.pccert) (h4 : a.ccert = b.ccert)
    (h5 : a.precv = b.precv) (h6 : a.pvote = b.pvote)
    (h7 : a.pcvote = b.pcvote) (h8 : a.cvote = b.cvote)
    (h9 : a.retired = b.retired) : a = b := by
  cases a; cases b
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9
  rfl

theorem reachable_node_next_local_retiring
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (id : NodeID)

    (h1 : Invar crypto codec st)
    (h2 : LatchStep st tr)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h4 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let qyp := AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c))
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy)
    (h5 : match tr.base with
      | .local_ dest ctx l =>
        dest = id ∧ ctx.retire () = true ∧
            (match l with | .timeout t => t ≤ st.time | _ => True)
      | .global _ => False) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩

    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }

    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy

    interpretNode codec st' id st'.nodes[id]!.get! =
      AbstractHotStuffRound.nextNode (interpretPrivateCall pcall0 codec)
        crypto codec ast atr id
        (interpretNode codec st id st.nodes[id]!.get!) := by
  intro spec1 spec2 spec3 spec4 ctx0 ast atr pcall st'
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h5; exact h5.elim
  rw [hb] at h5
  obtain ⟨rfl, hret, htime⟩ := h5
  have hatr : atr.base = tr.base := rfl
  have hrs :
      RetiringStep st tr := by unfold RetiringStep; rw [hb]; exact ⟨hret, htime⟩
  obtain ⟨q, rfl⟩ :=
      queryValidity_some crypto codec _ st tr.base qy h4 d c l hb h3
  have hs : Sane st := h1
  have hk := abs_not_broken codec st tr atr hatr hs h2 d c l hb h3
  have hNN : AbstractHotStuffRound.nextNode (interpretPrivateCall pcall0 codec)
      crypto codec ast atr d (interpretNode codec st d st.nodes[d]!.get!) =
      AbstractHotStuffRound.nextNodeLocal
        (interpretPrivateCall pcall0 codec) crypto codec
          (AbstractHotStuffRound.proxy c.unseal_
          (interpretPrivateCall pcall0 codec)
          crypto ast (interpretNodeHelper st.nodes[d]!.get!)) atr := by
    show (match atr.base with
      | .local_ dest ctx _ => if d = dest then _ else _
      | .global _ => _) = _
    rw [hatr, hb]
    exact ite_eq_left_of_eq_true _ _ (eq_true rfl)
  rw [hNN]
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := abstract_nextNodeLocal_retiring
    (interpretPrivateCall pcall0 codec) crypto codec
    (AbstractHotStuffRound.proxy c.unseal_ (interpretPrivateCall pcall0 codec)
      crypto ast (interpretNodeHelper st.nodes[d]!.get!)) atr hk
    ((abs_retiring_iff st tr atr hatr).2 hrs)
  obtain ⟨hpp1, hpp2, hp', hpc', hc'⟩ :=
    (nextNodes_dest_retired pcall crypto codec ctx0 st tr q d c l hs h2 hb h3).1
      hrs
  have hn' : st'.nodes[d]!.get! =
      (nextNodes crypto codec ctx0 pcall st tr (some q))[d]!.get! := by
    rw [(next_nodes_extra pcall crypto codec ctx0 st tr (some q)).1]
  have hqs := queryValidity_some crypto codec _ st tr.base (some q) h4
  have F :=
      nextNodes_node_facts pcall crypto codec ctx0 st tr (some q) hs h2 hqs d h3
  apply abstract_node_ext
  · show st'.nodes[d]!.get!.second.p.vproof = _
    rw [e1, hn', hpc']
  · show (interpretNodeHelper st'.nodes[d]!.get!).pcert = _
    rw [e2, hn']
    simp only [interpretNodeHelper, hp', Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte]
  · show (interpretNodeHelper st'.nodes[d]!.get!).pccert = _
    rw [e3, hn']
    simp only [interpretNodeHelper, hpc', Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte]
  · show st'.nodes[d]!.get!.second.c.recv = _
    rw [e4, hn', hc']
  · show st'.nodes[d]!.get!.first.recv = _
    rw [e5, hn', hpp1]
  · show st'.nodes[d]!.get!.second.pp.send = _
    rw [e6, hn', hp']
    rfl
  · show st'.nodes[d]!.get!.second.p.send = _
    rw [e7, hn', hpc']
    rfl
  · show st'.nodes[d]!.get!.second.c.send = _
    rw [e8, hn', hc']
    rfl
  · show decide (RetiredAt st'.nodes[d]!.get!) = _
    rw [e9]
    have hlen' : d < st'.nodes.length ∧ st'.nodes[d]!.isSome := by
      rw [(next_nodes_extra pcall crypto codec ctx0 st tr (some q)).1,
        nextNodes_length, nextNodes_isSome]; exact h3
    have hab : atr.abs.retired = decide (RetiredAt st'.nodes[d]!.get!) := by
      show (match tr.base with
        | .local_ dest _ _ =>
          decide (dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome) &&
            (interpretNodeHelper st'.nodes[dest]!.get!).retired
        | .global _ => false) = _
      rw [hb]
      simp only [decide_eq_true hlen', Bool.true_and, interpretNodeHelper]
    have hL : AbstractHotStuffRound.leader
          (AbstractHotStuffRound.proxy c.unseal_
          (interpretPrivateCall pcall0 codec) crypto ast
          (interpretNodeHelper st.nodes[d]!.get!)).extra.params
        (AbstractHotStuffRound.proxy c.unseal_
          (interpretPrivateCall pcall0 codec) crypto ast
          (interpretNodeHelper st.nodes[d]!.get!)).size = leader st :=
            abstract_leader_interpret codec st
    have hlok : (AbstractHotStuffRound.proxy c.unseal_
          (interpretPrivateCall pcall0 codec) crypto ast
          (interpretNodeHelper st.nodes[d]!.get!)).leaderok =
            decide (LeaderOkA st) :=
      proxy_leaderok c.unseal_ (interpretPrivateCall pcall0 codec)
        crypto codec st (interpretNodeHelper st.nodes[d]!.get!)
    have hsend : (AbstractHotStuffRound.proxy c.unseal_
          (interpretPrivateCall pcall0 codec) crypto ast
          (interpretNodeHelper st.nodes[d]!.get!)).extra.send =
            interpretSend st := rfl
    have hnode : (AbstractHotStuffRound.proxy c.unseal_
          (interpretPrivateCall pcall0 codec) crypto ast
          (interpretNodeHelper st.nodes[d]!.get!)).node =
            interpretNodeHelper st.nodes[d]!.get! := rfl
    have hm : atr.base = .local_ d c l := hb
    rw [hab, hm]
    dsimp only
    rw [hlok, hsend, hnode, hL]
    by_cases hR : RetiredAt st'.nodes[d]!.get!
    · simp only [decide_eq_true hR, Bool.or_true]
    · rw [decide_eq_false hR]
      symm
      simp only [Bool.or_false, Bool.or_eq_false_iff]
      have hR' : ¬ RetiredAt
          (nextNodes crypto codec ctx0 pcall st tr (some q))[d]!.get! := by
        rw [← hn']; exact hR
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · simp only [interpretNodeHelper, decide_eq_false_iff_not]
        exact fun h => hR' (F.2.2.2.1 h)
      · apply Bool.eq_false_iff.mpr
        intro h
        apply hR'
        unfold RetiredAt; right; left
        rw [hp']; show (_ || _) = true
        simp only [interpretNodeHelper] at h; rw [h, Bool.or_true]
      · apply Bool.eq_false_iff.mpr
        intro h
        apply hR'
        unfold RetiredAt; right; right; left
        rw [hpc']; show (_ || _) = true
        simp only [interpretNodeHelper] at h; rw [h, Bool.or_true]
      · apply Bool.eq_false_iff.mpr
        intro h
        apply hR'
        unfold RetiredAt; right; right; right
        rw [hc']; show (_ || _) = true
        simp only [interpretNodeHelper] at h; rw [h, Bool.or_true]
      · apply Bool.eq_false_iff.mpr
        intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hA, hdl⟩, hIS⟩ := h
        have hpp : st.extra.first.send.isSome := by
          by_contra hn
          unfold interpretSend at hIS
          simp only [hn, ↓reduceIte, hA, not_true_eq_false, false_and] at hIS
          simp at hIS
        apply hR'
        unfold RetiredAt; left
        rw [hpp2, hdl, hpp]; simp

theorem ite_cases' {α : Type} {p : α → Prop} (c : Prop) [Decidable c]
    (a b : α) (ha : c → p a) (hb : ¬ c → p b) : p (if c then a else b) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact ha h
  · rw [ite_eq_right h]; exact hb h

theorem absNode_cvote_form (nd : AbstractHotStuffRound.Node)
    (a : Option (ViewProof × ViewValue × Option ValueCertificate))
    (b : Option (ViewValue × ViewProof)) (pv : Option ViewValue)
    (cc : Option (ValueCertificate × ViewValue)) (P : Option
        (ValueCertificate × ViewValue × Bool)) (hnone : nd.pccert = none) :
    let cv : Option ViewValue :=
      if P.isSome ∧ P.get!.2.2 then some P.get!.2.1 else nd.cvote
    let n' : AbstractHotStuffRound.Node :=
      { nd with vproof := a, precv := b, pvote := pv, pccert := P,
                 cvote := cv, ccert := cc }
    (n'.cvote = nd.cvote ∧ n'.pccert = nd.pccert) ∨
      (n'.pccert.isSome ∧ n'.cvote =
        (if n'.pccert.get!.2.2 then some n'.pccert.get!.2.1
          else nd.cvote)) := by
  intro cv n'
  cases P with
  | none => exact Or.inl ⟨by simp [n', cv], by simp [n', hnone]⟩
  | some x => exact Or.inr ⟨rfl, by simp only [n', cv]; split_ifs <;> simp_all⟩

theorem absNode_pcvote_form (nd : AbstractHotStuffRound.Node)
    (a : Option (ViewProof × ViewValue × Option ValueCertificate))
    (b : Option (ViewValue × ViewProof)) (pv : Option ViewValue)
    (cc : Option (ValueCertificate × ViewValue)) (P : Option
        (ValueCertificate × ViewValue × Bool))
    (pcc : Option (ValueCertificate × ViewValue × Bool))
    (cvv : Option ViewValue) (hnone : nd.pcert = none) :
    let cv : Option ViewValue :=
      if P.isSome ∧ P.get!.2.2 then some P.get!.2.1 else nd.pcvote
    let n' : AbstractHotStuffRound.Node :=
      { nd with vproof := a, precv := b, pvote := pv, pcert := P,
                 pcvote := cv, pccert := pcc, cvote := cvv, ccert := cc }
    (n'.pcvote = nd.pcvote ∧ n'.pcert = nd.pcert) ∨
      (n'.pcert.isSome ∧ n'.pcvote =
        (if n'.pcert.get!.2.2 then some n'.pcert.get!.2.1
          else nd.pcvote)) := by
  intro cv n'
  cases P with
  | none => exact Or.inl ⟨by simp [n', cv], by simp [n', hnone]⟩
  | some x => exact Or.inr ⟨rfl, by simp only [n', cv]; split_ifs <;> simp_all⟩

theorem abstract_nextNodeLocal_cvote {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (hk : ¬ AbstractHotStuffRound.Broken sp.extra sp.node tr)
    (hr : ¬ AbstractHotStuffRound.Retiring sp.time tr) :
    let n' := AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr
    n'.retired = sp.node.retired ∧
    ((n'.pcvote = sp.node.pcvote ∧ n'.pcert = sp.node.pcert) ∨
      (n'.pcert.isSome ∧ n'.pcvote =
        (if n'.pcert.get!.2.2 then
          some n'.pcert.get!.2.1 else sp.node.pcvote))) ∧
    (RuleCtxOk sp tr = true →
      ((n'.cvote = sp.node.cvote ∧ n'.pccert = sp.node.pccert) ∨
        (n'.pccert.isSome ∧ n'.cvote =
          (if n'.pccert.get!.2.2 then
            some n'.pccert.get!.2.1 else sp.node.cvote)))) := by
  intro n'
  have hn' :
      n' = AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr :=
      rfl
  clear_value n'
  subst hn'
  obtain ⟨base, abs⟩ := tr
  unfold RuleCtxOk
  unfold AbstractHotStuffRound.nextNodeLocal
  simp only [hk, not_false_eq_true, ↓reduceIte]
  unfold AbstractHotStuffRound.nextNodeRule
  simp only [hr, ↓reduceIte]
  refine ⟨?_, ?_, fun hc => ?_⟩
  ·
    rcases base with g | ⟨dest, ctx, _ | _ | ⟨cr, src, msg, ps⟩⟩
    · rfl
    all_goals simp
        only [EnumeratedNetwork.transitionEvent,
        apply_ite AbstractHotStuffRound.Node.retired, ite_self]
    generalize pcall.phase _ _ _ _ _ = ph
    cases ph <;> simp only [ite_self]
  ·
    rcases base with g | ⟨dest, ctx, _ | _ | ⟨cr, src, msg, ps⟩⟩
    · exact Or.inl ⟨rfl, rfl⟩
    all_goals dsimp only
    all_goals
      refine ite_cases' (p := fun n' : AbstractHotStuffRound.Node =>
        (n'.pcvote = sp.node.pcvote ∧ n'.pcert = sp.node.pcert) ∨
          (n'.pcert.isSome ∧ n'.pcvote =
            (if n'.pcert.get!.2.2 then
              some n'.pcert.get!.2.1 else sp.node.pcvote))) _ _ _
                  (fun _ => ?_) (fun _ => ?_)
    all_goals first
      | (refine ite_cases' (p := fun n' : AbstractHotStuffRound.Node =>
        (n'.pcvote = sp.node.pcvote ∧ n'.pcert = sp.node.pcert) ∨
          (n'.pcert.isSome ∧ n'.pcvote =
            (if n'.pcert.get!.2.2 then
              some n'.pcert.get!.2.1 else sp.node.pcvote))) _ _ _
          (fun _ => Or.inl ⟨rfl, rfl⟩)
          (fun _ => ite_cases' (p := fun n' : AbstractHotStuffRound.Node =>
        (n'.pcvote = sp.node.pcvote ∧ n'.pcert = sp.node.pcert) ∨
          (n'.pcert.isSome ∧ n'.pcvote =
            (if n'.pcert.get!.2.2 then
              some n'.pcert.get!.2.1 else sp.node.pcvote)))
            _ _ _
            (fun hB => absNode_pcvote_form _ _ _ _ _ _ _ _
              (Option.not_isSome_iff_eq_none.mp (by
                simpa using phaseReceiveOk_not_held hB.1)))
            (fun _ => Or.inl ⟨rfl, rfl⟩)))
      | (split <;> (try split) <;> exact Or.inl ⟨rfl, rfl⟩)
  ·
    rcases base with g | ⟨dest, ctx, _ | _ | ⟨cr, src, msg, ps⟩⟩
    all_goals dsimp only at hc ⊢
    all_goals simp only [hc, ↓reduceIte]
    · first | exact Or.inl ⟨rfl, rfl⟩ | simp
    all_goals
      refine ite_cases' (p := fun n' : AbstractHotStuffRound.Node =>
        (n'.cvote = sp.node.cvote ∧ n'.pccert = sp.node.pccert) ∨
          (n'.pccert.isSome ∧ n'.cvote =
            (if n'.pccert.get!.2.2 then
              some n'.pccert.get!.2.1 else sp.node.cvote))) _ _ _
                  (fun _ => ?_) (fun _ => ?_)
    all_goals first
      | (refine ite_cases' (p := fun n' : AbstractHotStuffRound.Node =>
        (n'.cvote = sp.node.cvote ∧ n'.pccert = sp.node.pccert) ∨
          (n'.pccert.isSome ∧ n'.cvote =
            (if n'.pccert.get!.2.2 then
              some n'.pccert.get!.2.1 else sp.node.cvote))) _ _ _
          (fun hB => absNode_cvote_form _ _ _ _ _ _
            (Option.not_isSome_iff_eq_none.mp (by
              simpa using phaseReceiveOk_not_held hB.1)))
          (fun _ => ite_cases' (p := fun n' : AbstractHotStuffRound.Node =>
        (n'.cvote = sp.node.cvote ∧ n'.pccert = sp.node.pccert) ∨
          (n'.pccert.isSome ∧ n'.cvote =
            (if n'.pccert.get!.2.2 then
              some n'.pccert.get!.2.1 else sp.node.cvote)))
            _ _ _
            (fun _ => Or.inl ⟨rfl, rfl⟩)
            (fun _ => Or.inl ⟨rfl, rfl⟩)))
      | (split <;> (try split) <;> exact Or.inl ⟨rfl, rfl⟩)

theorem reachable_node_next_local {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (id : NodeID)

    (h1 : Invar crypto codec st)
    (hlatch : LatchStep st tr)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h3 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let qyp := AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c))
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy)
    (h4 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩

    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }

    let pcall := applyCodec pcall0 codec
    let st' := next pcall crypto codec ctx0 st tr qy

    interpretNode codec st' id st'.nodes[id]!.get! =
      AbstractHotStuffRound.nextNode (interpretPrivateCall pcall0 codec)
        crypto codec ast atr id
        (interpretNode codec st id st.nodes[id]!.get!) := by
  intro spec1 spec2 spec3 spec4 ctx0 ast atr pcall st'
  by_cases hret : match tr.base with
      | .local_ dest ctx l =>
        dest = id ∧ ctx.retire () = true ∧
            (match l with | .timeout t => t ≤ st.time | _ => True)
      | .global _ => False
  · exact reachable_node_next_local_retiring pcall0 crypto cparams codec st tr
        qy id h1 hlatch h2 h3 hret
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h4; exact h4.elim
  rw [hb] at hret
  have hatr : atr.base = tr.base := rfl
  have hN := (next_nodes_extra pcall crypto codec ctx0 st tr qy).1
  have hNN : AbstractHotStuffRound.nextNode (interpretPrivateCall pcall0 codec)
      crypto codec ast atr id (interpretNode codec st id st.nodes[id]!.get!) =
      if id = d then AbstractHotStuffRound.nextNodeLocal
                      (interpretPrivateCall pcall0 codec)
        crypto codec (AbstractHotStuffRound.proxy c.unseal_
                      (interpretPrivateCall pcall0 codec)
          crypto ast (interpretNodeHelper st.nodes[id]!.get!)) atr
      else interpretNodeHelper st.nodes[id]!.get! := by
    show (match atr.base with
      | .local_ dest ctx _ => if id = dest then _ else _
      | .global _ => _) = _
    rw [hatr, hb]
    rfl
  by_cases hid : id = d
  swap
  ·
    rw [hNN, ite_eq_right_of_eq_false _ _ (eq_false hid)]
    show interpretNodeHelper st'.nodes[id]!.get! = _
    rw [hN, nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy id
          (by rw [hb]; exact Ne.symm hid)]
  subst hid
  have hret' : match tr.base with
      | .local_ dest ctx l =>
        ¬ (dest = id ∧ ctx.retire () = true ∧
            (match l with | .timeout t => t ≤ st.time | _ => True))
      | .global _ => True := by rw [hb]; exact hret
  have hrs : ¬ RetiringStep st tr := by
    intro h; unfold RetiringStep at h; rw [hb] at h; exact hret ⟨rfl, h⟩
  have hvp :=
    reachable_node_next_viewProof pcall0 crypto cparams codec st tr qy id
    h1 hlatch h2 h3 (by rw [hb]; trivial)
  have hpc :=
    reachable_node_next_local_prepare_receipt pcall0 crypto cparams codec st tr
    qy id h1 hlatch hret' h2 h3 (by rw [hb]; trivial)
  have hpcc :=
    reachable_node_next_local_precommit_receipt pcall0 crypto cparams codec st
    tr qy id h1 hlatch hret' h2 h3 (by rw [hb]; trivial)
  have hcc := reachable_node_next_local_commit_certificate pcall0 crypto cparams
    codec st tr qy id h1 hlatch hret' h2 h3 (by rw [hb]; trivial)
  have hpr :=
    reachable_node_next_precv pcall0 crypto cparams codec st tr qy id h2 h3
    (by rw [hb]; trivial) h1 hlatch (fun _ => hrs)
  have hpv :=
    reachable_node_next_pvote pcall0 crypto cparams codec st tr qy id h1 hlatch
    hret' h2 h3 (by rw [hb]; trivial)
  obtain ⟨q, rfl⟩ :=
      queryValidity_some crypto codec _ st tr.base qy h3 id c l hb h2
  have hs : Sane st := h1
  have hk := abs_not_broken codec st tr atr hatr hs hlatch id c l hb h2
  have hnrA : ¬ AbstractHotStuffRound.Retiring st.time atr :=
    fun h => hrs ((abs_retiring_iff st tr atr hatr).1 h)
  obtain ⟨er, ecv, -⟩ :=
    abstract_nextNodeLocal_cvote (interpretPrivateCall pcall0 codec) crypto
    codec
    (AbstractHotStuffRound.proxy c.unseal_ (interpretPrivateCall pcall0 codec)
      crypto ast (interpretNodeHelper st.nodes[id]!.get!)) atr hk hnrA
  have hqs := queryValidity_some crypto codec _ st tr.base (some q) h3
  have F := nextNodes_node_facts pcall crypto codec ctx0 st tr (some q) hs
      hlatch hqs id h2
  rw [← hN] at F
  have hinv' : Invar crypto codec st' :=
    reachable_invar_next pcall0 crypto cparams codec st tr (some q) h1 hlatch h3
  have hid' : id < st'.nodes.length ∧ st'.nodes[id]!.isSome := by
    rw [hN, nextNodes_length, nextNodes_isSome]; exact h2
  have hni' := hinv'.1 id hid'
  have hni := h1.1 id h2
  have hpcE : (interpretNode codec st' id st'.nodes[id]!.get!).pcert =
      (AbstractHotStuffRound.nextNode (interpretPrivateCall pcall0 codec)
        crypto codec ast atr id
        (interpretNode codec st id st.nodes[id]!.get!)).pcert := hpc
  rw [hNN, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hpcE
  refine abstract_node_ext _ _ hvp hpc hpcc hcc hpr hpv ?_ ?_ ?_
  ·
    rw [hNN, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    show st'.nodes[id]!.get!.second.p.send = _
    have hpc' : (if st'.nodes[id]!.get!.second.pp.recv.isSome then
        some (st'.nodes[id]!.get!.second.pp.recv.get!.1,
          st'.nodes[id]!.get!.second.pp.recv.get!.2,
          st'.nodes[id]!.get!.second.p.send.isSome) else none) = _ := hpcE
    by_cases hr0 : RetiredAt st.nodes[id]!.get!
    · obtain ⟨t, ht⟩ := retired_timeout st tr id c l hlatch hb h2 hr0 hrs
      subst ht
      have hcs2 := (vote_contextStepOk_local pcall0 crypto cparams codec st tr q
        id c (.timeout t) hs.2.2.2.2.1 hlatch h3 hb).1
      rw [pNodeAt_local st tr id c _ hb h2] at hcs2
      obtain ⟨-, e2, -, e4, -⟩ :=
        nextNodes_dest_timeout pcall crypto codec ctx0 st tr q id c t hs
          hlatch hb h2 hrs hcs2
      rw [← hN] at e2 e4
      have hp0 : st.nodes[id]!.get!.second.pp.recv = none :=
        Option.isNone_iff_eq_none.mp (hni.2.2.2.1 hr0).2.2
      rcases ecv with ⟨e, -⟩ | ⟨e, -⟩
      · rw [e4, e]; rfl
      · rw [e2, hp0] at hpc'
        rw [← hpc'] at e; simp at e
    · have hr0' : ¬ RetiredAt st'.nodes[id]!.get! :=
          fun h => hr0 ((F.2.2.2.2 hrs).1 h)
      have c9 := hni'.2.2.2.2.2.2.2.2.1 hr0'
      rcases ecv with ⟨e, ep⟩ | ⟨ep, e⟩
      · rw [e]
        show st'.nodes[id]!.get!.second.p.send =
          st.nodes[id]!.get!.second.p.send
        cases hcs : st.nodes[id]!.get!.second.p.send with
        | some v => rw [← hcs]; exact F.2.1 (by rw [hcs]; rfl)
        | none =>
          cases hcs' : st'.nodes[id]!.get!.second.p.send with
          | none => rfl
          | some v =>
            exfalso
            obtain ⟨hpr', -⟩ := c9 (by rw [hcs']; rfl)
            have E : (if st'.nodes[id]!.get!.second.pp.recv.isSome then
                some (st'.nodes[id]!.get!.second.pp.recv.get!.1,
                  st'.nodes[id]!.get!.second.pp.recv.get!.2,
                  st'.nodes[id]!.get!.second.p.send.isSome) else none) =
                (if st.nodes[id]!.get!.second.pp.recv.isSome then
                  some (st.nodes[id]!.get!.second.pp.recv.get!.1,
                    st.nodes[id]!.get!.second.pp.recv.get!.2,
                    st.nodes[id]!.get!.second.p.send.isSome) else none) :=
                      hpc'.trans ep
            rw [ite_eq_left hpr', hcs'] at E
            by_cases hp0 : st.nodes[id]!.get!.second.pp.recv.isSome
            · rw [ite_eq_left hp0, hcs] at E
              have := congrArg (fun o => o.map (·.2.2)) E
              simp at this
            · rw [ite_eq_right hp0] at E; exact absurd E (by simp)
      · have ep' : (if st'.nodes[id]!.get!.second.pp.recv.isSome then
            some (st'.nodes[id]!.get!.second.pp.recv.get!.1,
              st'.nodes[id]!.get!.second.pp.recv.get!.2,
              st'.nodes[id]!.get!.second.p.send.isSome) else none).isSome := by
                rw [hpc']; exact ep
        have hpr' : st'.nodes[id]!.get!.second.pp.recv.isSome := by
          by_contra hn; rw [ite_eq_right hn] at ep'; exact absurd ep' (by simp)
        rw [e, ← hpc', ite_eq_left hpr', Option.get!_some]
        cases hcs' : st'.nodes[id]!.get!.second.p.send with
        | some v =>
          obtain ⟨-, hv⟩ := c9 (by rw [hcs']; rfl)
          rw [hcs'] at hv
          dsimp only
          simp only [Option.isSome_some, ↓reduceIte]
          rw [← hv]; rfl
        | none =>
          have hn0 : st.nodes[id]!.get!.second.p.send = none := by
            cases hcs : st.nodes[id]!.get!.second.p.send with
            | none => rfl
            | some v =>
              have := F.2.1 (by rw [hcs]; rfl)
              rw [hcs, hcs'] at this; cases this
          dsimp only
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          exact hn0.symm
  ·
    obtain ⟨-, -, ecc⟩ :=
      abstract_nextNodeLocal_cvote (interpretPrivateCall pcall0 codec) crypto
      codec
      (AbstractHotStuffRound.proxy c.unseal_ (interpretPrivateCall pcall0 codec)
        crypto ast (interpretNodeHelper st.nodes[id]!.get!)) atr hk hnrA
    rw [hNN, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    show st'.nodes[id]!.get!.second.c.send = _
    cases hrc : RuleCtxOk (AbstractHotStuffRound.proxy c.unseal_
        (interpretPrivateCall pcall0 codec) crypto ast
        (interpretNodeHelper st.nodes[id]!.get!)) atr
    · rw [(abstract_nextNodeLocal_off _ _ _ _ _ hk hnrA hrc).2]
      show _ = (match tr.base with
        | .local_ dest _ _ =>
          if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome then
            (interpretNodeHelper st'.nodes[dest]!.get!).cvote
          else none
        | .global _ => none)
      rw [hb]
      simp only [hid'.1, hid'.2, and_self, ↓reduceIte]
      rfl
    obtain ⟨hICO, hok3⟩ := pc_flag_of_ruleCtxOk pcall0 crypto cparams codec st
      tr q id c l h1 hlatch h3 hb h2 hrc
    have ecv' := ecc hrc
    have hpccE : (if st'.nodes[id]!.get!.second.p.recv.isSome then
        some (st'.nodes[id]!.get!.second.p.recv.get!.1,
          st'.nodes[id]!.get!.second.p.recv.get!.2,
          st'.nodes[id]!.get!.second.c.send.isSome) else none) =
        (AbstractHotStuffRound.nextNodeLocal
          (interpretPrivateCall pcall0 codec) crypto codec
          (AbstractHotStuffRound.proxy c.unseal_
            (interpretPrivateCall pcall0 codec) crypto ast
            (interpretNodeHelper st.nodes[id]!.get!)) atr).pccert := by
      have this : (interpretNode codec st' id st'.nodes[id]!.get!).pccert =
          (AbstractHotStuffRound.nextNode (interpretPrivateCall pcall0 codec)
            crypto codec ast atr id
            (interpretNode codec st id st.nodes[id]!.get!)).pccert := hpcc
      rw [hNN, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at this
      exact this
    have hspc : (AbstractHotStuffRound.proxy c.unseal_
        (interpretPrivateCall pcall0 codec) crypto ast
        (interpretNodeHelper st.nodes[id]!.get!)).node.pccert =
        if st.nodes[id]!.get!.second.p.recv.isSome then
          some (st.nodes[id]!.get!.second.p.recv.get!.1,
            st.nodes[id]!.get!.second.p.recv.get!.2,
            st.nodes[id]!.get!.second.c.send.isSome) else none := rfl
    have hRpc : st'.nodes[id]!.get!.second.p =
        AbstractRelayedVote.nextNodeLocal pcall.second.p crypto (codecPC codec)
          (computePrecommitSend st.nodes) st.extra.second.p st.nodes.length
          st.time (transition3 crypto codec tr ctx0 (some q))
          st.nodes[id]!.get!.second.p := by
      rw [hN, nextNodes_local pcall crypto codec ctx0 st tr (some q) id c l hb
        h2]
      simp [h2.1]
    have hRc : st'.nodes[id]!.get!.second.c =
        AbstractRelayedVote.nextNodeLocal pcall.second.c crypto (codecC codec)
          (computeCommitSend st.nodes) st.extra.second.c st.nodes.length
          st.time (transition4 crypto codec tr ctx0 (some q))
          st.nodes[id]!.get!.second.c := by
      rw [hN, nextNodes_local pcall crypto codec ctx0 st tr (some q) id c l hb
        h2]
      simp [h2.1]
    obtain ⟨q', hqq, -, -, q3, -⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr (some q) id c l h3 hb h2
    cases hqq
    obtain ⟨-, hk3, hk4⟩ :=
      not_broken_children crypto codec st tr ctx0 q id c l hs hlatch hb h2
    have hnr3 : ¬ AbstractRelayedVote.Retiring st.time
        (transition3 crypto codec tr ctx0 (some q)) := fun h =>
        hrs ((transition3_retiring crypto codec tr ctx0 q id c l st hb).1 h)
    have hnr4 : ¬ AbstractRelayedVote.Retiring st.time
        (transition4 crypto codec tr ctx0 (some q)) := fun h =>
        hrs ((transition4_retiring crypto codec tr ctx0 q id c l st hb).1 h)
    have hpcok : st.extra.second.p.ctxok = true := hICO.2.2.1
    obtain ⟨-, -, -, i4, -, i6, -⟩ := hICO.2.2.2.2.1 id h2
    have hprec := vote_nextNodeLocal_recv_cases_full pcall.second.p crypto
      (codecPC codec) (computePrecommitSend st.nodes) st.extra.second.p
      st.nodes.length st.time (transition3 crypto codec tr ctx0 (some q))
      st.nodes[id]!.get!.second.p hk3 hnr3 hok3
    rw [← hRpc] at hprec
    have hret : RetiredAt st.nodes[id]!.get! →
        st'.nodes[id]!.get!.second.c.send = st.nodes[id]!.get!.second.c.send ∧
        st'.nodes[id]!.get!.second.p.recv = none := by
      intro hr0
      obtain ⟨t, ht⟩ := retired_timeout st tr id c l hlatch hb h2 hr0 hrs
      subst ht
      have hcs2 := (vote_contextStepOk_local pcall0 crypto cparams codec st tr q
        id c (.timeout t) hs.2.2.2.2.1 hlatch h3 hb).1
      rw [pNodeAt_local st tr id c _ hb h2] at hcs2
      have e := (nextNodes_dest_timeout pcall crypto codec ctx0 st tr q id c t
        hs hlatch hb h2 hrs hcs2).2.2.2.2.2.2.1
      rw [← hN] at e
      refine ⟨e, ?_⟩
      have hp0 : st.nodes[id]!.get!.second.p.recv = none :=
        Option.isNone_iff_eq_none.mp (i4 hr0).1
      rcases hprec with hk' | ⟨-, d', ctx', cr', src', lmsg', ps', hb3', -⟩ |
          ⟨-, d', ctx', cr', src', lmsg', ps', hb3', -⟩
      · rw [hk', hp0]
      · rw [transition3_local crypto codec tr ctx0 q id c _ hb] at hb3'
        dsimp only at hb3'
        obtain ⟨-, -, hll⟩ :=
          lockstep3_message_inv codec id _ _ d' ctx' cr' src' lmsg' ps' hb3'
        cases hll
      · rw [transition3_local crypto codec tr ctx0 q id c _ hb] at hb3'
        dsimp only at hb3'
        obtain ⟨-, -, hll⟩ :=
          lockstep3_message_inv codec id _ _ d' ctx' cr' src' lmsg' ps' hb3'
        cases hll
    have hfresh : ∀ v, st.nodes[id]!.get!.second.c.send = none →
        st'.nodes[id]!.get!.second.c.send = some v →
        st.nodes[id]!.get!.second.p.recv = none ∧
        v = (computePrecommitSend st.nodes).get! ∧
        ∃ cert, st'.nodes[id]!.get!.second.p.recv =
          some (cert, (computePrecommitSend st.nodes).get!) := by
      intro v hcs hcs'
      by_cases hr0 : RetiredAt st.nodes[id]!.get!
      · rw [(hret hr0).1, hcs] at hcs'; cases hcs'
      have hpr : ¬ st.nodes[id]!.get!.second.p.retired = true :=
        fun h => hr0 (Or.inr (Or.inr (Or.inl h)))
      rw [hRc] at hcs'
      obtain ⟨msg, sigs, he, hacc, hv, -⟩ :=
        commit_sendFresh_dest pcall0 crypto codec ctx0 st tr q id c l hb hpcok
          hk4 hnr4 hpr q3 v hcs hcs'
      obtain ⟨cert, hrv⟩ := precommit_receive_dest pcall0 crypto codec ctx0 st
        tr q id c l hb hpcok hk3 hnr3 q3 msg sigs he hacc
      refine ⟨?_, hv, cert, by rw [hRpc]; exact hrv⟩
      have hnone : st.nodes[id]!.get!.second.p.recv.isNone := by
        rcases hacc with h | h
        · exact h.2.2.2.1
        · exact h.2.2.1
      exact Option.isNone_iff_eq_none.mp hnone
    rcases ecv' with ⟨e, ep⟩ | ⟨ep, e⟩
    ·
      rw [e]
      show st'.nodes[id]!.get!.second.c.send = st.nodes[id]!.get!.second.c.send
      cases hcs : st.nodes[id]!.get!.second.c.send with
      | some v => rw [← hcs]; exact F.2.2.1 (by rw [hcs]; rfl)
      | none =>
        cases hcs' : st'.nodes[id]!.get!.second.c.send with
        | none => rfl
        | some v =>
          exfalso
          obtain ⟨hp0, -, cert, hrv⟩ := hfresh v hcs hcs'
          rw [← hpccE, hspc, hrv, hp0] at ep
          simp at ep
    ·
      rw [← hpccE] at ep e
      have hpr' : st'.nodes[id]!.get!.second.p.recv.isSome := by
        by_contra hn; rw [ite_eq_right hn] at ep; exact absurd ep (by simp)
      rw [e, ite_eq_left hpr', Option.get!_some]
      dsimp only
      cases hcs' : st'.nodes[id]!.get!.second.c.send with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        show none = st.nodes[id]!.get!.second.c.send
        cases hcs : st.nodes[id]!.get!.second.c.send with
        | none => rfl
        | some w =>
          have := F.2.2.1 (by rw [hcs]; rfl)
          rw [hcs, hcs'] at this; cases this
      | some v =>
        simp only [Option.isSome_some, ↓reduceIte]
        cases hcs : st.nodes[id]!.get!.second.c.send with
        | none =>
          obtain ⟨-, hv, cert, hrv⟩ := hfresh v hcs hcs'
          rw [hrv, hv]; rfl
        | some w =>
          have hw : v = w := by
            have := F.2.2.1 (by rw [hcs]; rfl)
            rw [hcs, hcs'] at this; cases this; rfl
          by_cases hr0 : RetiredAt st.nodes[id]!.get!
          · rw [(hret hr0).2] at hpr'; cases hpr'
          obtain ⟨hp1, hp2⟩ := i6 hr0 (by rw [hcs]; rfl)
          rcases hprec with hk' | ⟨h0, -⟩ | ⟨h0, -⟩
          · rw [hk', hw, ← hp2, hcs]; rfl
          · rw [h0] at hp1; cases hp1
          · rw [h0] at hp1; cases hp1
  ·
    rw [hNN, ite_eq_left_of_eq_true _ _ (eq_true rfl), er]
    show decide (RetiredAt st'.nodes[id]!.get!) =
        decide (RetiredAt st.nodes[id]!.get!)
    exact decide_eq_decide.mpr (F.2.2.2.2 hrs)

theorem nodeBridge_holds {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (h1 : Invar crypto codec st)
    (hlatch : LatchStep st tr)
    (h2 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let qyp := AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c))
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy) :
    NodeBridge pcall0 crypto cparams codec st tr qy := by
  intro d c l hb hd
  have e := reachable_node_next_local pcall0 crypto cparams codec st tr qy d
    h1 hlatch hd h2 (by rw [hb]; trivial)
  simp only [AbstractHotStuffRound.nextNode, hb, ↓reduceIte] at e
  rw [interpret_node_at codec st d hd, hb]
  exact e.symm

theorem reachable_node_next_global {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) (id : NodeID)

    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h3 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let qyp := AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c))
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy)
    (h4 : match tr.base with | .local_ _ _ _ => False | .global _ => True) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩

    let tickp := AbstractProtocol2Sum.And spec1.Tickp
      (AbstractProtocol3.And_ spec2.Tickp spec3.Tickp spec4.Tickp)
    let extra' := AbstractProtocol2Sum.extra codec ctx0
      (spec1.extra' crypto (codecPP codec) pcall0.first)
      (AbstractProtocol3.extra (AbstractProtocol2Sum.codec2 codec) ctx0.second
        (spec2.extra' crypto (codecP codec) pcall0.second.pp)
        (spec3.extra' crypto (codecPC codec) pcall0.second.p)
        (spec4.extra' crypto (codecC codec) pcall0.second.c))
    let node' := AbstractProtocol2Sum.node codec ctx0
      (spec1.node' crypto (codecPP codec) pcall0.first)
      (AbstractProtocol3.node (AbstractProtocol2Sum.codec2 codec) ctx0.second
        (spec2.node' crypto (codecP codec) pcall0.second.pp)
        (spec3.node' crypto (codecPC codec) pcall0.second.p)
        (spec4.node' crypto (codecC codec) pcall0.second.c))

    let brtr :=
      ProofBuilder.restrictTransition HotStuffRoundImplementation.context
      crypto codec ctx0 qy tr.base
    let rtr : AbstractNetwork.Transition Context Nonce
          (ExtraTransition P1 P2 P3 P4) :=
      { base := brtr, abs := tr.abs }

    let st' := ProofBuilder.next tickp extra' node' st rtr
    interpretNode codec st' id st.nodes[id]!.get! =
      interpretNode codec st id st.nodes[id]!.get! := by
  intros
  rfl

theorem nodesCommitSends_unique (nodes : List (Option Node)) (j : NodeID)
    (h1 : j < nodes.length) (h2 : (SpecLibrary.honestMajorities
      (Partition.count (AbstractHotStuffRound.seqHonest nodes))
      (nodesCommitSends nodes))[j]!)
    (h3 : (nodesCommitSends nodes)[j]!.isSome) :
    computeCommitSend nodes = (nodesCommitSends nodes)[j]! := by
  rw [computeCommitSend_by]
  exact sends_unique_by (·.second.c.send) nodes j h1 h2 h3

theorem computeCommitSend_monotonic {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (h1 : Invar crypto codec st) (h2 : LatchStep st tr) (h3 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let qyp := AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c))
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy) :

    let pcall := applyCodec pcall0 codec
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    let st' := next pcall crypto codec ctx0 st tr qy
    (computeCommitSend st.nodes).isSome →
      computeCommitSend st.nodes = computeCommitSend st'.nodes := by
  intro pcall spec1 spec2 spec3 spec4 ctx0 st' h
  have hq := queryValidity_some crypto codec _ st tr.base qy h3
  exact (computeCommitSend_next pcall crypto codec ctx0 st tr qy
    (fun i hi hn hs =>
      (nextNodes_node_facts pcall crypto codec ctx0 st tr qy h1 h2 hq i
          ⟨hi, hn⟩).2.2.1 hs) h).symm

theorem abstract_nextNodeLocal_engagedNew {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hk : ¬ AbstractHotStuffRound.Broken sp.extra sp.node tr)
    (hr : ¬ AbstractHotStuffRound.Retiring sp.time tr)
    (hc : RuleCtxOk sp tr = true)
    (h0 : sp.node.precv = none) (h1 : sp.node.pcert = none)
    (h2 : sp.node.pccert = none) (h3 : sp.node.ccert = none)
    (h4 : sp.node.vproof = none)
    (hn : (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr).precv.isSome ∨
      (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr).pcert.isSome ∨
      (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr).pccert.isSome ∨
      (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr).ccert.isSome) :
    (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr).vproof.isSome ∨
      AbstractHotStuffRound.PrecvAdopted pcall crypto sp tr := by
  by_cases hA : AbstractHotStuffRound.PrecvAdopted pcall crypto sp tr
  · exact Or.inr hA
  left
  have hpv := abstract_nextNodeLocal_precv pcall crypto codec sp tr d c l hb hr
  have hvp := abstract_nextNodeLocal_vproof pcall crypto codec sp tr hk hr
  rw [hvp]
  rw [hpv] at hn
  simp only [h0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hA,
    and_false, false_or] at hn
  have hc' := hc
  unfold RuleCtxOk at hc'
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  unfold AbstractHotStuffRound.nextNodeLocal at hn
  simp only [hk, not_false_eq_true, ↓reduceIte] at hn
  unfold AbstractHotStuffRound.nextNodeRule at hn
  simp only [hr, ↓reduceIte] at hn
  simp only [hc'] at hn
  cases l with
  | message cr src msg ps =>
    simp only [EnumeratedNetwork.transitionEvent] at hn
    split_ifs at hn
    all_goals first
      | (simp_all; done)
      | (obtain ⟨hd, -, -, -, hcv, -⟩ :=
            ‹AbstractHotStuffRound.CommitReceiveTransitionOk _ _ _ _ _ _ _ _ _›
         simp only [AbstractHotStuffRound.CheckViewProof, h4, Option.isNone_none,
           forall_const] at hcv
         unfold AbstractHotStuffRound.nextNodeViewProof
           AbstractHotStuffRound.nextMessageViewProof
         simp [EnumeratedNetwork.transitionEvent, hd, h4, hcv]
         )
  | interrupt =>
    simp_all [EnumeratedNetwork.transitionEvent,
      AbstractHotStuffRound.CommitReceiveTransitionOk,
      AbstractHotStuffRound.PhaseReceiveOk]
  | timeout t =>
    simp_all [EnumeratedNetwork.transitionEvent,
      AbstractHotStuffRound.CommitReceiveTransitionOk,
      AbstractHotStuffRound.PhaseReceiveOk]

end HotStuffRoundRestriction
