import Lib4.EphemeralBroadcast.Extra

open Runtime (NodeID Time Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace EphemeralBroadcastRestriction

theorem abstract_nextNodeLocal_vproof {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractEphemeralBroadcast.StateProxy Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce)
    (hr : ¬ AbstractEphemeralBroadcast.Retiring sp.time tr) :
    (AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec sp tr).vproof =
      AbstractEphemeralBroadcast.nextNodeViewProof pcall crypto
        codec sp tr := by
  obtain ⟨base, abs⟩ := tr
  unfold AbstractEphemeralBroadcast.nextNodeLocal
  unfold AbstractEphemeralBroadcast.nextNodeRule
  simp only [hr, ↓reduceIte]
  rcases base with g | ⟨dest, ctx, _ | _ | ⟨cr, src, msg, ps⟩⟩
  · rfl
  all_goals simp
      only [EnumeratedNetwork.transitionEvent,
      apply_ite AbstractEphemeralBroadcast.Node.vproof, ite_self]
  generalize pcall.phase _ _ _ _ _ = ph
  cases ph <;> simp only [ite_self]

theorem abstract_nextNodeViewProof_keep {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractEphemeralBroadcast.StateProxy Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce)
    (h : sp.node.vproof.isSome) :
    AbstractEphemeralBroadcast.nextNodeViewProof pcall crypto codec sp tr =
      sp.node.vproof := by
  unfold AbstractEphemeralBroadcast.nextNodeViewProof
  split
  next d c l hb =>
    dsimp only
    have hw : ¬ AbstractEphemeralBroadcast.InterruptWakeTransitionOk sp.size
        sp.node tr := by
      unfold AbstractEphemeralBroadcast.InterruptWakeTransitionOk
      rw [hb]
      rintro ⟨-, -, h', -⟩
      cases hx : sp.node.vproof <;> simp_all
    split_ifs
    · unfold AbstractEphemeralBroadcast.nextMessageViewProof
      split
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => by
          have := h'.2; cases hx : sp.node.vproof <;> simp_all))]
      · rfl
    · rfl
  · rfl

theorem vph_prepare {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (pcall : PrivateCall P1 P2 P3)
    (u : PreprepareAPI.UnsealQ) (st : State P1 P2 P3) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature) (m : M2)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (h0 : st.nodes[d]!.get!.p.vproof = none)
    (hdec : codec.dec msg = some (.prepare m)) :
    interpretViewProofHelper codec pcall u (interpretPrivate st) d msg sigs =
      if AbstractEphemeralVote.AcceptVoteHelper (AbstractProtocol3.codec2 codec)
          (EphemeralBroadcastAPI.checkViewProof u) pcall.p st.extra.p.priv
            st.nodes.length st.nodes[d]!.get!.p d msg sigs then
        (pcall.p.decode msg sigs).get!.proof
      else none := by
  have h2 : ((AbstractProtocol3.codec2 codec).dec msg).isSome = true := by
    show (AbstractProtocol3.decode2 codec.dec msg).isSome = true
    simp [AbstractProtocol3.decode2, hdec]
  have hiff : AbstractEphemeralVote.AcceptVoteHelper codec
      (EphemeralBroadcastAPI.checkViewProof u)
      pcall.p st.extra.p.priv st.nodes.length st.nodes[d]!.get!.p d msg sigs ↔
      AbstractEphemeralVote.AcceptVoteHelper (AbstractProtocol3.codec2 codec)
        (EphemeralBroadcastAPI.checkViewProof u) pcall.p st.extra.p.priv
          st.nodes.length
        st.nodes[d]!.get!.p d msg sigs := by
    unfold AbstractEphemeralVote.AcceptVoteHelper
    rw [hdec, h2]; simp
  unfold interpretViewProofHelper interpretPrivate
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by simp [hdec], hd⟩),
    ite_eq_left_of_eq_true _ _ (eq_true (by rw [h0]; rfl))]
  by_cases ha :
      AbstractEphemeralVote.AcceptVoteHelper (AbstractProtocol3.codec2 codec)
      (EphemeralBroadcastAPI.checkViewProof u) pcall.p st.extra.p.priv
        st.nodes.length
      st.nodes[d]!.get!.p d msg sigs
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by simp [hdec], hiff.mpr ha⟩),
      ite_eq_left_of_eq_true _ _ (eq_true ha)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => ha (hiff.mp h.2))),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h => by simp [hdec] at h)),
      ite_eq_right_of_eq_false _ _ (eq_false ha)]

theorem vph_commit {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (pcall : PrivateCall P1 P2 P3)
    (u : PreprepareAPI.UnsealQ) (st : State P1 P2 P3) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature) (m : M3)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (h0 : st.nodes[d]!.get!.p.vproof = none)
    (h0c : st.nodes[d]!.get!.c.vproof = none)
    (hdec : codec.dec msg = some (.commit m)) :
    interpretViewProofHelper codec pcall u (interpretPrivate st) d msg sigs =
      if AbstractEphemeralVote.AcceptVoteHelper (AbstractProtocol3.codec3 codec)
          (EphemeralBroadcastAPI.checkViewProof u) pcall.c st.extra.c.priv
            st.nodes.length st.nodes[d]!.get!.c d msg sigs then
        (pcall.c.decode msg sigs).get!.proof
      else none := by
  have h3 : ((AbstractProtocol3.codec3 codec).dec msg).isSome = true := by
    show (AbstractProtocol3.decode3 codec.dec msg).isSome = true
    simp [AbstractProtocol3.decode3, hdec]
  have hiff : AbstractEphemeralVote.AcceptVoteHelper codec
      (EphemeralBroadcastAPI.checkViewProof u)
      pcall.c st.extra.c.priv st.nodes.length st.nodes[d]!.get!.c d msg sigs ↔
      AbstractEphemeralVote.AcceptVoteHelper (AbstractProtocol3.codec3 codec)
        (EphemeralBroadcastAPI.checkViewProof u) pcall.c st.extra.c.priv
          st.nodes.length
        st.nodes[d]!.get!.c d msg sigs := by
    unfold AbstractEphemeralVote.AcceptVoteHelper
    rw [hdec, h3]; simp
  unfold interpretViewProofHelper interpretPrivate
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by simp [hdec], hd⟩),
    ite_eq_left_of_eq_true _ _ (eq_true (by rw [h0]; rfl)),
    ite_eq_right_of_eq_false _ _ (eq_false (fun h => by simp [hdec] at h))]
  by_cases ha :
      AbstractEphemeralVote.AcceptVoteHelper (AbstractProtocol3.codec3 codec)
      (EphemeralBroadcastAPI.checkViewProof u) pcall.c st.extra.c.priv
        st.nodes.length
      st.nodes[d]!.get!.c d msg sigs
  · rw [ite_eq_left_of_eq_true _ _
      (eq_true ⟨by simp [hdec], by rw [h0c]; rfl, hiff.mpr ha⟩),
      ite_eq_left_of_eq_true _ _ (eq_true ha)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => ha (hiff.mp h.2.2))),
      ite_eq_right_of_eq_false _ _ (eq_false ha)]

theorem pph_none {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (pcall : PrivateCall P1 P2 P3)
    (u : PreprepareAPI.UnsealQ) (st : State P1 P2 P3) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature)
    (hdec : ∀ m, codec.dec msg ≠ some (.preprepare m)) :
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
    | preprepare m => exact absurd hx (hdec m)
    | _ => simp

theorem interpretPreprepareProof_some' {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (pcall : PrivateCall P1 P2 P3)
    (u : PreprepareAPI.UnsealQ) (st : State P1 P2 P3) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature) (m : M1)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hdec : codec.dec msg = some (.preprepare m))
    (hacc : AbstractPreprepare.AcceptMessage (AbstractProtocol3.codec1 codec) u
      pcall.pp st.extra.pp
      (decide (LeaderOkC st)) st.nodes[d]!.get!.pp d (.message msg sigs)) :
    interpretPreprepareProofHelper codec pcall u
      (interpretPrivate st) d msg sigs = some (pcall.pp.decode msg).get! := by
  unfold interpretPreprepareProofHelper interpretPrivate
  dsimp only
  have hacc' : AbstractPreprepare.AcceptMessage
      (AbstractProtocol3.codec1 codec) u pcall.pp
      st.extra.pp (decide (LeaderOkNodes (leader st) st.nodes))
        st.nodes[d]!.get!.pp d
      (.message msg sigs) := hacc
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by simp [hdec], by simp [hdec], hd⟩),
    ite_eq_left_of_eq_true _ _ (eq_true hacc')]

theorem v_proof_dest {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (q : Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (atr : AbstractEphemeralBroadcast.Transition (Private P1 P2 P3) Nonce)
    (hb : tr.base = .local_ d c l) (hatr : atr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hni : NodesInvar st) (hnret : ¬ RetiredAt st.nodes[d]!.get!)
    (hnr2 : ¬ AbstractEphemeralVote.Retiring st.time
        (transition2 crypto codec tr ctx0 (some q)))
    (hq1 : AbstractPreprepare.QueryValidHelper (AbstractProtocol3.codec1 codec)
        (pcall0.pp (AbstractProtocol3.codec1 codec))
        (AbstractProtocol3.state1 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.pp)
    (hq2 : AbstractEphemeralVote.QueryValidHelper
        (pcall0.p (AbstractProtocol3.codec2 codec))
        (AbstractProtocol3.codec2 codec) (AbstractProtocol3.state2 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.p)
    (hq3 : AbstractEphemeralVote.QueryValidHelper
        (pcall0.c (AbstractProtocol3.codec3 codec))
        (AbstractProtocol3.codec3 codec) (AbstractProtocol3.state3 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.c) :
    (AbstractEphemeralVote.nextNodeLocal (applyCodec pcall0 codec).p crypto
      (AbstractProtocol3.codec2 codec) (computePrepareSend st.nodes) st.extra.p
        st.nodes.length st.time (transition2 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.p).vproof =
    AbstractEphemeralBroadcast.nextNodeViewProof
      (interpretPrivateCall pcall0 codec) crypto codec
      (AbstractEphemeralBroadcast.proxy c.unseal_
        (interpretPrivateCall pcall0 codec) crypto
        (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
            interpretNode st) (interpretNodeHelper st.nodes[d]!.get!)) atr := by
  set sp := AbstractEphemeralBroadcast.proxy c.unseal_
    (interpretPrivateCall pcall0 codec) crypto
    (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st)
    (interpretNodeHelper st.nodes[d]!.get!) with hsp
  have hspn : sp.node.vproof = st.nodes[d]!.get!.p.vproof := rfl
  obtain ⟨o1, o2, -⟩ := hni d hd
  by_cases hv : st.nodes[d]!.get!.p.vproof.isSome
  · rw [vote_nextNodeLocal_vproof_keep _ _ _ _ _ _ _ _ _ hnr2 hv,
      abstract_nextNodeViewProof_keep _ _ _ _ _ (by rw [hspn]; exact hv), hspn]
  have h0p : st.nodes[d]!.get!.p.vproof = none :=
      Option.not_isSome_iff_eq_none.mp hv
  have h0c : st.nodes[d]!.get!.c.vproof = none := by rw [← o1]; exact h0p
  have hps0 : st.nodes[d]!.get!.p.send = none := by
    cases hx : st.nodes[d]!.get!.p.send with
    | none => rfl
    | some _ => exact absurd (o2 hnret (by rw [hx]; rfl)) hv
  have htr2 := transition2_local crypto codec tr ctx0 q d c l hb
  have hsize : sp.size = st.nodes.length :=
      ProofBuilder.semiInterpretNodes_spec _ _ _
  unfold AbstractEphemeralBroadcast.nextNodeViewProof
  rw [hatr]
  dsimp only
  cases l with
  | timeout t =>
    have h2 : (transition2 crypto codec tr ctx0 (some q)).base = .local_ d
        (EphemeralBroadcastImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q c).p (.timeout t) := by
      rw [htr2]; rfl
    rw [vote_nextNodeLocal_vproof_timeout _ _ _ _ _ _ _ _ _ hnr2 d _ t h2, h0p]
    have hw : ¬ AbstractEphemeralBroadcast.InterruptWakeTransitionOk sp.size
        sp.node atr := by
      unfold AbstractEphemeralBroadcast.InterruptWakeTransitionOk;
          rw [hatr]; simp
    simp only [EnumeratedNetwork.transitionEvent, hw, ↓reduceIte]
    rw [hspn, h0p]
  | interrupt =>
    have he : EnumeratedNetwork.transitionEvent crypto tr.base =
        .interrupt := by rw [hb]; rfl
    have hpp : q.pp.nowSendableMessage c.unseal_ () = none := by
      cases hx : q.pp.nowSendableMessage c.unseal_ () with
      | none => rfl
      | some _ =>
        obtain ⟨msg, sigs, -, he', -⟩ :=
            pp_send_spec pcall0 crypto codec st tr q d c hq1 (by simp [hx])
        rw [he] at he'; cases he'
    have hcv : ∀ v pf, EphemeralBroadcastImplementation.prepareInterruptHelper
        q c .interrupt ≠ .send v pf := by
      intro v pf h
      have := (prepareInterruptHelper_send q c _ v pf h).1
      rw [hpp] at this; simp at this
    have h2 : (transition2 crypto codec tr ctx0 (some q)).base = .local_ d
          (EphemeralBroadcastImplementation.prepareContext q c .interrupt)
          .interrupt := by
      rw [htr2, he]; rfl
    rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hnr2
        d _ h2 hcv h0p]
    show (match EphemeralBroadcastImplementation.prepareInterruptHelper q c
        .interrupt with
      | .wake pf v o => some (pf, v, o) | _ => none) = _
    have hspn0 : sp.node.vproof = none := by rw [hspn, h0p]
    simp only [EnumeratedNetwork.transitionEvent]
    unfold AbstractEphemeralBroadcast.InterruptWakeTransitionOk
    rw [hatr, hspn0, hsize]
    unfold EphemeralBroadcastImplementation.prepareInterruptHelper
    cases hci : c.interrupt () with
    | send v pf oc =>
      simp [hci, hd.1, EphemeralBroadcastImplementation.interruptWake]
    | wake pf =>
      simp only [hci, hd.1, EphemeralBroadcastImplementation.interruptWake]
      by_cases hu : (c.unseal_ pf ()).isSome <;> simp [hu]
    | noop => simp [hci, hpp]
  | message cr src msg ps =>
    have he : EnumeratedNetwork.transitionEvent crypto tr.base =
        .message msg (EnumeratedNetwork.signMessages crypto ps src) := by rw [hb]; rfl
    have hpv := p_view_spec pcall0 crypto codec st tr q d c hq2
    have hcv := c_view_spec pcall0 crypto codec st tr q d c hq3
    rw [he] at hpv hcv
    have hpvs :=
        (AbstractEphemeralVote.nowEnterViewOkAt_old.1 (hq2.2.1 c.unseal_)).2
    have hcvs :=
        (AbstractEphemeralVote.nowEnterViewOkAt_old.1 (hq3.2.1 c.unseal_)).2
    rw [he] at hpvs hcvs
    have hpview : (∀ m, codec.dec msg ≠ some (.prepare m)) →
        q.p.nowEnterView c.unseal_ = none := by
      intro hn
      cases hx : q.p.nowEnterView c.unseal_ with
      | none => rfl
      | some _ =>
        obtain ⟨m, hm⟩ :=
            decode2_prepare codec msg (hpv.mp (by simp [hx])).2.2.2.1
        exact absurd hm (hn m)
    have hcview : (∀ m, codec.dec msg ≠ some (.commit m)) →
        q.c.nowEnterView c.unseal_ = none := by
      intro hn
      cases hx : q.c.nowEnterView c.unseal_ with
      | none => rfl
      | some _ =>
        obtain ⟨m, hm⟩ :=
            decode3_commit codec msg (hcv.mp (by simp [hx])).2.2.2.1
        exact absurd hm (hn m)
    have hppsend : (∀ m, codec.dec msg ≠ some (.preprepare m)) →
        q.pp.nowSendableMessage c.unseal_ () = none := by
      intro hn
      cases hx : q.pp.nowSendableMessage c.unseal_ () with
      | none => rfl
      | some _ =>
        obtain ⟨msg', sigs', m, he', hm, -⟩ :=
          pp_send_spec pcall0 crypto codec st tr q d c hq1 (by simp [hx])
        rw [he] at he'
        simp only [Runtime.Event.message.injEq] at he'
        obtain ⟨rfl, -⟩ := he'
        exact absurd hm (hn m)
    have hspn0 : sp.node.vproof = none := by rw [hspn, h0p]
    have hVP :
        (interpretPrivateCall pcall0 codec).vproof c.unseal_ sp.extra.priv d msg
        (EnumeratedNetwork.signMessages crypto ps src) = interpretViewProofHelper codec
          (applyCodec pcall0 codec) c.unseal_ (interpretPrivate st) d msg
            (EnumeratedNetwork.signMessages crypto ps src) := rfl
    have hPP :
        (interpretPrivateCall pcall0 codec).pproof c.unseal_ sp.extra.priv d msg
        (EnumeratedNetwork.signMessages crypto ps src) =
          interpretPreprepareProofHelper codec
          (applyCodec pcall0 codec) c.unseal_ (interpretPrivate st) d msg
          (EnumeratedNetwork.signMessages crypto ps src) := rfl
    simp only [EnumeratedNetwork.transitionEvent, ↓reduceIte]
    unfold AbstractEphemeralBroadcast.nextMessageViewProof
    simp only [hspn0, Option.isNone_none, and_true]
    rw [hVP, hPP]
    have hdecS : (codec.dec msg).isSome = true ∨ codec.dec msg = none := by
      cases codec.dec msg <;> simp
    rcases hdec : codec.dec msg with _ | (m | m | m)
    ·
      have hn1 : ∀ m, codec.dec msg ≠ some (.preprepare m) := by simp [hdec]
      have hn3 : ∀ m, codec.dec msg ≠ some (.commit m) := by simp [hdec]
      have hP : EphemeralBroadcastImplementation.prepareInterruptHelper q c
          (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = .noop := by
        unfold EphemeralBroadcastImplementation.prepareInterruptHelper
        simp [hcview hn3, hppsend hn1]
      have h2 : (transition2 crypto codec tr ctx0 (some q)).base = .local_ d
          (EphemeralBroadcastImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              .interrupt := by
        rw [htr2, he]; simp [AbstractProtocol3.lockstep2, hdec]; rfl
      rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hnr2 d _ h2
          (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0p]
      have hP' : (EphemeralBroadcastImplementation.prepareContext q c
          (.message msg (EnumeratedNetwork.signMessages crypto ps src))).interrupt () =
            .noop := hP
      rw [hP']
      simp
    ·
      have hn3 : ∀ m', codec.dec msg ≠ some (.commit m') := by simp [hdec]
      have hv :
          interpretViewProofHelper codec (applyCodec pcall0 codec) c.unseal_
          (interpretPrivate st) d msg (EnumeratedNetwork.signMessages crypto ps src) =
            none := by
        unfold interpretViewProofHelper; simp [hdec]
      have h2 : (transition2 crypto codec tr ctx0 (some q)).base = .local_ d
          (EphemeralBroadcastImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              .interrupt := by
        rw [htr2, he, (lockstep_preprepare codec d _ cr src msg ps m hdec).2.1];
            rfl
      rw [hv]
      simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte,
        Option.isSome_some]
      by_cases hgo : ¬ c.checkTimedOut () ∧
          (q.pp.nowSendableMessage c.unseal_ ()).isSome
      · obtain ⟨hto, hs⟩ := hgo
        obtain ⟨s, hsx⟩ := Option.isSome_iff_exists.mp hs
        obtain ⟨msg', sigs', m', he', -, hu, hget⟩ :=
          pp_send_spec pcall0 crypto codec st tr q d c hq1 hs
        rw [he] at he'
        simp only [Runtime.Event.message.injEq] at he'
        obtain ⟨rfl, rfl⟩ := he'
        rw [hsx, Option.get!_some] at hget
        have hP : (EphemeralBroadcastImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src))).interrupt () =
            .send s.1 s.2.2 := by
          show EphemeralBroadcastImplementation.prepareInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold EphemeralBroadcastImplementation.prepareInterruptHelper
          simp [hcview hn3, hto, hsx]
        have hu' : (c.unseal_ s.2.2 ()).isSome := by rw [hget]; exact hu
        rw [vote_nextNodeLocal_vproof_send _ _ _ _ _ _ _ _ _ hnr2 d _ s.1
            s.2.2 h2 hP hps0 h0p hu']
        have hacc :=
            ((AbstractPreprepare.nowSendable_old (hq1.1 c.unseal_)).1.mp hs).2.2
        rw [leaderok_state1, he] at hacc
        simp only [AbstractProtocol3.state1, nodes1_get] at hacc
        have hpp :=
          interpretPreprepareProof_some' codec (applyCodec pcall0 codec)
          c.unseal_ st d msg (EnumeratedNetwork.signMessages crypto ps src) m hd hdec hacc
        rw [hpp]
        have hget2 : s.2.2 =
            ((pcall0.pp (AbstractProtocol3.codec1 codec)).decode msg).get! := by
          rw [hget]
        have hu2 : (c.unseal_ ((applyCodec pcall0 codec).pp.decode msg).get!
            ()).isSome = true := hu
        simp only [Option.isSome_some, Option.get!_some, hu2, hto, true_and]
        rw [hget2]
        rfl
      · have hP : (EphemeralBroadcastImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src))).interrupt () =
              .noop := by
          show EphemeralBroadcastImplementation.prepareInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold EphemeralBroadcastImplementation.prepareInterruptHelper
          rcases not_and_or.mp hgo with h | h
          · simp at h; simp [hcview hn3, h]
          · simp at h; simp [hcview hn3, h]
        rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hnr2 d _ h2
          (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0p, hP]
        have hcond : ¬ ((interpretPreprepareProofHelper codec
            (applyCodec pcall0 codec) c.unseal_ (interpretPrivate st) d msg
              (EnumeratedNetwork.signMessages crypto ps src)).isSome = true ∧
            (c.unseal_ (interpretPreprepareProofHelper codec
              (applyCodec pcall0 codec) c.unseal_ (interpretPrivate st) d msg
                (EnumeratedNetwork.signMessages crypto ps src)).get! ()).isSome =
              true ∧ ¬ c.checkTimedOut () = true) := by
          rintro ⟨hs, -, hto⟩
          apply hgo
          refine ⟨hto, ?_⟩
          unfold interpretPreprepareProofHelper interpretPrivate at hs
          dsimp only at hs
          split_ifs at hs with h1 h2
          · refine (AbstractPreprepare.nowSendable_old (hq1.1 c.unseal_)).1.mpr
                ⟨?_, ?_, ?_⟩
            · simp only [AbstractProtocol3.state1,
                  ← AbstractProtocol3.nodes1_spec]; exact hd.1
            · simp only [AbstractProtocol3.state1, getElem!_nodes1,
                  Option.isSome_map]; exact hd.2
            · rw [leaderok_state1, he]
              simp only [AbstractProtocol3.state1, nodes1_get]
              exact h2
          · cases hs
          · cases hs
        rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    ·
      have hn1 : ∀ m', codec.dec msg ≠ some (.preprepare m') := by simp [hdec]
      have h2 : (transition2 crypto codec tr ctx0 (some q)).base = .local_ d
          (EphemeralBroadcastImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              (.message cr src msg ps) := by
        rw [htr2, he, (lockstep_prepare codec d _ cr src msg ps m hdec).2.1];
            rfl
      rw [vph_prepare codec (applyCodec pcall0 codec) c.unseal_ st d msg
        _ m hd h0p hdec,
        pph_none codec (applyCodec pcall0 codec) c.unseal_ st d msg _ hn1]
      simp only [Option.isSome_some, Option.isSome_none,
        Bool.false_eq_true, false_and, ↓reduceIte]
      by_cases hacc : AbstractEphemeralVote.AcceptVoteHelper
          (AbstractProtocol3.codec2 codec)
          (EphemeralBroadcastAPI.checkViewProof c.unseal_)
            (applyCodec pcall0 codec).p
          st.extra.p.priv st.nodes.length st.nodes[d]!.get!.p d msg
            (EnumeratedNetwork.signMessages crypto ps src)
      · have hsome : (q.p.nowEnterView c.unseal_).isSome :=
            hpv.mpr ⟨hd.1, hd.2, by rw [h0p]; rfl, hacc⟩
        obtain ⟨-, e2, -, -⟩ := hpvs hsome
        have hpf := (hacc.2.2.2.2 (by rw [h0p]; rfl)).1
        obtain ⟨pf, hpf'⟩ := Option.isSome_iff_exists.mp hpf
        rw [vote_nextNodeLocal_vproof_msg_accept
            (applyCodec pcall0 codec).p crypto
            (AbstractProtocol3.codec2 codec) (computePrepareSend st.nodes)
              st.extra.p st.nodes.length
            st.time (transition2 crypto codec tr ctx0 (some q))
              st.nodes[d]!.get!.p hnr2 d _ cr src msg ps h2 hacc
            h0p e2]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hacc)]
        have hpf2 : ((applyCodec pcall0 codec).p.decode msg
            (EnumeratedNetwork.signMessages crypto ps src)).get!.proof = some pf := hpf'
        rw [hpf2]
        have hpfA : ((pcall0.p (AbstractProtocol3.codec2 codec)).decode msg
            (EnumeratedNetwork.signMessages crypto ps src)).get!.proof = some pf := hpf'
        dsimp only at e2
        rw [hpfA] at e2
        simp only [Option.get!_some] at e2
        simp only [Option.get!_some, Option.isSome_some, e2,
            and_self, ↓reduceIte]
        rfl
      · rw [vote_nextNodeLocal_vproof_msg_reject
            (applyCodec pcall0 codec).p crypto
            (AbstractProtocol3.codec2 codec) (computePrepareSend st.nodes)
              st.extra.p st.nodes.length
            st.time (transition2 crypto codec tr ctx0 (some q))
              st.nodes[d]!.get!.p hnr2 d _ cr src msg ps h2 hacc,
          ite_eq_right_of_eq_false _ _ (eq_false hacc)]
        simp only [Option.isSome_none, Bool.false_eq_true,
            false_and, ↓reduceIte]
        exact h0p
    ·
      have hn1 : ∀ m', codec.dec msg ≠ some (.preprepare m') := by simp [hdec]
      have h2 : (transition2 crypto codec tr ctx0 (some q)).base = .local_ d
          (EphemeralBroadcastImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)))
              .interrupt := by
        rw [htr2, he, (lockstep_commit codec d _ cr src msg ps m hdec).2.1]; rfl
      rw [vph_commit codec (applyCodec pcall0 codec) c.unseal_ st d msg _ m
        hd h0p h0c hdec,
        pph_none codec (applyCodec pcall0 codec) c.unseal_ st d msg _ hn1]
      simp only [Option.isSome_some, Option.isSome_none,
        Bool.false_eq_true, false_and, ↓reduceIte]
      by_cases hacc : AbstractEphemeralVote.AcceptVoteHelper
          (AbstractProtocol3.codec3 codec)
          (EphemeralBroadcastAPI.checkViewProof c.unseal_)
            (applyCodec pcall0 codec).c
          st.extra.c.priv st.nodes.length st.nodes[d]!.get!.c d msg
            (EnumeratedNetwork.signMessages crypto ps src)
      · have hsome : (q.c.nowEnterView c.unseal_).isSome :=
            hcv.mpr ⟨hd.1, hd.2, by rw [h0c]; rfl, hacc⟩
        obtain ⟨e1, e2, e3, e4⟩ := hcvs hsome
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
        rw [hw, Option.get!_some] at e1 e3 e4
        have hP : (EphemeralBroadcastImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src))).interrupt () =
            .wake w.1 w.2.1 w.2.2 := by
          show EphemeralBroadcastImplementation.prepareInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold EphemeralBroadcastImplementation.prepareInterruptHelper
          simp [hw]
        rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hnr2 d _ h2
            (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0p, hP]
        have hpf := (hacc.2.2.2.2 (by rw [h0c]; rfl)).1
        obtain ⟨pf, hpf'⟩ := Option.isSome_iff_exists.mp hpf
        rw [ite_eq_left_of_eq_true _ _ (eq_true hacc)]
        have hpf2 : ((applyCodec pcall0 codec).c.decode msg
            (EnumeratedNetwork.signMessages crypto ps src)).get!.proof = some pf := hpf'
        rw [hpf2]
        have hpfA : ((pcall0.c (AbstractProtocol3.codec3 codec)).decode msg
            (EnumeratedNetwork.signMessages crypto ps src)).get!.proof = some pf := hpf'
        dsimp only at e1 e2 e3 e4
        rw [hpfA] at e1 e2 e3 e4
        simp only [Option.get!_some] at e1 e2 e3 e4
        simp only [Option.get!_some, Option.isSome_some, e2,
            and_self, ↓reduceIte]
        rw [e1, e3, e4]
      · have hnone : q.c.nowEnterView c.unseal_ = none := by
          cases hx : q.c.nowEnterView c.unseal_ with
          | none => rfl
          | some _ => exact absurd (hcv.mp (by simp [hx])).2.2.2 hacc
        have hP : (EphemeralBroadcastImplementation.prepareContext q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src))).interrupt () =
              .noop := by
          show EphemeralBroadcastImplementation.prepareInterruptHelper q c
            (.message msg (EnumeratedNetwork.signMessages crypto ps src)) = _
          unfold EphemeralBroadcastImplementation.prepareInterruptHelper
          simp [hnone, hppsend hn1]
        rw [vote_nextNodeLocal_vproof_interrupt _ _ _ _ _ _ _ _ _ hnr2 d _ h2
            (fun v pf h => absurd (hP.symm.trans h) (by simp)) h0p, hP,
          ite_eq_right_of_eq_false _ _ (eq_false hacc)]
        simp only [Option.isSome_none, Bool.false_eq_true,
            false_and, ↓reduceIte]

theorem abstract_nextNodeLocal_retiring {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractEphemeralBroadcast.StateProxy Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce)
    (hr : AbstractEphemeralBroadcast.Retiring sp.time tr) :
    let n' := AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec sp tr
    n'.vproof = none ∧ n'.pcert = none ∧ n'.ccert = none ∧ n'.precv = none ∧
      n'.cvote = sp.node.cvote ∧
      n'.retired = (sp.node.retired || sp.node.cvote.isSome ||
        (match tr.base with
          | .local_ dest _ _ =>
            sp.leaderok && decide
              (dest = AbstractEphemeralBroadcast.leader sp.extra.params sp.size)
              && sp.extra.send.isSome
          | .global _ => false) || tr.abs.retired) := by
  intro n'
  have hn' :
      n' = AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec sp tr :=
      rfl
  clear_value n'
  subst hn'
  unfold AbstractEphemeralBroadcast.nextNodeLocal
  unfold AbstractEphemeralBroadcast.nextNodeRule
  simp only [hr, ↓reduceIte]
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨dest, ctx, l⟩
  · exact absurd hr (by simp [AbstractEphemeralBroadcast.Retiring])
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem abstract_nextNodeViewProof_timeout {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractEphemeralBroadcast.StateProxy Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (t : Time)
    (hb : tr.base = .local_ d c (.timeout t)) :
    AbstractEphemeralBroadcast.nextNodeViewProof pcall crypto codec sp tr =
      sp.node.vproof := by
  have hw : ¬ AbstractEphemeralBroadcast.InterruptWakeTransitionOk sp.size
      sp.node tr := by
    unfold AbstractEphemeralBroadcast.InterruptWakeTransitionOk; rw [hb]; simp
  unfold AbstractEphemeralBroadcast.nextNodeViewProof
  rw [hb]
  simp only [EnumeratedNetwork.transitionEvent, hw, ↓reduceIte]

theorem abs_retiring_iff {P1 P2 P3 Nonce : Type} (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce)
    (atr : AbstractEphemeralBroadcast.Transition (Private P1 P2 P3) Nonce)
    (hatr : atr.base = tr.base) :
    AbstractEphemeralBroadcast.Retiring st.time atr ↔ RetiringStep st tr := by
  unfold AbstractEphemeralBroadcast.Retiring RetiringStep
  rw [hatr]
  generalize tr.base = b
  rcases b with g | ⟨d, c, l⟩
  · simp
  · cases l <;> simp

theorem reachable_node_next_viewProof {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (id : NodeID)

    (h1 : Invar crypto codec st)
    (hlatch : LatchStep st tr)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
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
    (h4 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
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

    (interpretNode codec st' id st'.nodes[id]!.get!).vproof =
      (AbstractEphemeralBroadcast.nextNode ((interpretPrivateCall pcall0) codec)
        crypto codec ast atr id
        (interpretNode codec st id st.nodes[id]!.get!)).vproof := by
  intro spec1 spec2 spec3 ctx0 ast atr pcall st'
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h4; exact h4.elim
  have hatr : atr.base = tr.base := rfl
  have hNN :
      AbstractEphemeralBroadcast.nextNode ((interpretPrivateCall pcall0) codec)
      crypto codec ast atr id (interpretNode codec st id st.nodes[id]!.get!) =
      if id = d then AbstractEphemeralBroadcast.nextNodeLocal
                      (interpretPrivateCall pcall0 codec)
        crypto codec (AbstractEphemeralBroadcast.proxy c.unseal_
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
    obtain ⟨q, hq, hq1, hq2, hq3⟩ :=
        queryOk_dest pcall0 crypto cparams codec st tr qy id c l h3 hb h2
    subst hq
    show st'.nodes[id]!.get!.p.vproof = _
    rw [(next_nodes_extra pcall crypto codec ctx0 st tr (some q)).1]
    by_cases hrs : RetiringStep st tr
    ·
      rw [((nextNodes_dest_retired pcall crypto codec ctx0 st tr q id c l hb
          h2).1 hrs).2.2.1]
      exact ((abstract_nextNodeLocal_retiring _ _ _ _ _
        ((abs_retiring_iff st tr atr hatr).2 hrs)).1).symm
    rw [abstract_nextNodeLocal_vproof _ _ _ _ _
        (fun h => hrs ((abs_retiring_iff st tr atr hatr).1 h))]
    by_cases hr0 : RetiredAt st.nodes[id]!.get!
    ·
      obtain ⟨t, ht⟩ := retired_timeout st tr id c l hlatch hb h2 hr0 hrs
      subst ht
      rw [(nextNodes_dest_timeout pcall crypto codec ctx0 st tr q id c t hb h2
          hrs).2.1, abstract_nextNodeViewProof_timeout
          _ _ _ _ _ id c t (by rw [hatr, hb])]
      rfl
    · rw [nextNodes_local pcall crypto codec ctx0 st tr (some q) id c l hb h2]
      simp only [getElem!_set_same _ _ _ h2.1, Option.get!_some]
      exact v_proof_dest pcall0 crypto codec ctx0 st tr q id c l atr hb
        (by rw [hatr, hb]) h2 h1.nodes hr0
        (fun h => hrs
            ((transition2_retiring crypto codec tr ctx0 q id c l st hb).1 h))
          hq1 hq2 hq3
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hid)]
    show st'.nodes[id]!.get!.p.vproof = st.nodes[id]!.get!.p.vproof
    rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1,
      nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy id
        (by rw [hb]; exact Ne.symm hid)]

theorem reachable_node_next_local_commit_certificate
    {M1 M2 M3 P1 P2 P3 Nonce : Type} (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (id : NodeID)

    (hok : Sane st)
    (hbcs : BroadcastContextStep codec st tr)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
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
    (h4 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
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

    (interpretNode codec st' id st'.nodes[id]!.get!).ccert =
      (AbstractEphemeralBroadcast.nextNode ((interpretPrivateCall pcall0) codec)
        crypto codec ast atr id
        (interpretNode codec st id st.nodes[id]!.get!)).ccert := by
  intro spec1 spec2 spec3 ctx0 ast atr pcall st'
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h4; exact h4.elim
  have hatr : atr.base = tr.base := rfl
  have hNN :
      AbstractEphemeralBroadcast.nextNode ((interpretPrivateCall pcall0) codec)
      crypto codec ast atr id (interpretNode codec st id st.nodes[id]!.get!) =
      if id = d then AbstractEphemeralBroadcast.nextNodeLocal
                      (interpretPrivateCall pcall0 codec)
        crypto codec (AbstractEphemeralBroadcast.proxy c.unseal_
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
    exact commitCert_dest pcall0 crypto cparams codec st tr qy
        hok hbcs h3 id c l hb h2
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hid)]
    show st'.nodes[id]!.get!.c.recv = st.nodes[id]!.get!.c.recv
    rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1,
      nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy id
        (by rw [hb]; exact Ne.symm hid)]

theorem abstract_nextNodeLocal_pcert_keep {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractEphemeralBroadcast.StateProxy Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce)
    (hr : ¬ AbstractEphemeralBroadcast.Retiring sp.time tr)
    (h : tr.abs.prepare = none ∨ sp.node.pcert.isSome) :
    (AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec sp tr).pcert =
      sp.node.pcert := by
  obtain ⟨base, abs⟩ := tr
  have hn : ¬ (abs.prepare.isSome = true ∧ sp.node.pcert.isNone = true) := by
    rintro ⟨h1, h2⟩
    rcases h with h | h
    · rw [show abs.prepare = none from h] at h1; cases h1
    · rw [Option.isNone_iff_eq_none] at h2; rw [h2] at h; cases h
  have hc : ∀ (X Y Z : Prop),
      (X ∧ abs.prepare.isSome = true ∧ Y ∧ sp.node.pcert.isNone = true ∧ Z) =
        False :=
    fun _ _ _ => eq_false fun ⟨_, h1, _, h2, _⟩ => hn ⟨h1, h2⟩
  unfold AbstractEphemeralBroadcast.nextNodeLocal
  unfold AbstractEphemeralBroadcast.nextNodeRule
  simp only [hr, ↓reduceIte]
  rcases base with g | ⟨dest, ctx, _ | _ | ⟨cr, src, msg, ps⟩⟩
  · rfl
  all_goals simp
    only [EnumeratedNetwork.transitionEvent,
    apply_ite AbstractEphemeralBroadcast.Node.pcert, ite_self, hc, ↓reduceIte]
  generalize pcall.phase _ _ _ _ _ = ph
  cases ph <;> simp only [ite_self]

theorem abstract_nextNodeLocal_pcert_new {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractEphemeralBroadcast.StateProxy Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce)
    (d : Nat) (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (msg : Runtime.Message) (sigs : List Signature)
    (hb : tr.base = .local_ d c l)
    (hr : ¬ AbstractEphemeralBroadcast.Retiring sp.time tr)
    (he : EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs)
    (hdec : (codec.dec msg).isSome)
    (hcr : ¬ AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec
      c.unseal_ pcall sp.xz.csend
      sp.size sp.extra.priv sp.node d (EnumeratedNetwork.transitionEvent crypto tr.base))
    (hp : tr.abs.prepare.isSome) (hs : sp.extra.send.isSome)
    (hn : sp.node.pcert = none)
    (hv : (AbstractEphemeralBroadcast.nextNodeViewProof pcall crypto codec
        sp tr).isSome) :
    (AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec sp tr).pcert =
      let pval := sp.extra.send.get!.1
      let pcrt := { tr.abs.prepare.get! with view := sp.extra.params.view }
      if pcall.certx sp.extra.priv pcrt = some pval then
        some (pcrt, pval)
      else sp.node.pcert := by
  unfold AbstractEphemeralBroadcast.nextNodeLocal
  unfold AbstractEphemeralBroadcast.nextNodeRule
  simp only [hr, ↓reduceIte]
  rw [hb] at hcr he
  simp only [hb]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hcr)]
  rw [he]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hdec, hp, hs, by rw [hn]; rfl, hv⟩)]

theorem vote_nextNodeLocal_recv_cases_full {Private Message Nonce : Type}
    (vv : AbstractEphemeralVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (send : Option ViewValue)
    (ex : AbstractEphemeralVote.ExtraState Private) (size : NodeID)
    (time : Time) (tr : AbstractEphemeralVote.Transition Private Nonce)
    (node : AbstractEphemeralVote.Node)
    (hnr : ¬ AbstractEphemeralVote.Retiring time tr) :
    (AbstractEphemeralVote.nextNodeLocal vv crypto codec send ex size time tr
        node).recv = node.recv ∨
    (node.recv = none ∧ ∃ d ctx cr src lmsg ps, tr.base = .local_ d ctx
      (.message cr src lmsg ps) ∧
      AbstractEphemeralVote.AcceptCertificateHelper codec
        (EphemeralBroadcastAPI.checkViewProof ctx.unseal_) vv ex.priv send
          size node d lmsg (EnumeratedNetwork.signMessages crypto ps src) ∧
      let sigs := EnumeratedNetwork.signMessages crypto ps src
      let vote := (vv.decode lmsg sigs).get!
      let cert : ValueCertificate :=
        { view := ex.params.view, votedata := vote.raw,
          voters := vv.newCertificate ex.priv d vote.src vote.raw sigs }
      vv.certx ex.priv cert = some vote.val ∧
      (AbstractEphemeralVote.nextNodeLocal vv crypto codec send ex size time
        tr node).recv = some (cert, vote.val)) := by
  generalize hR :
      (AbstractEphemeralVote.nextNodeLocal vv crypto codec send ex size time
      tr node).recv = R
  rw [AbstractEphemeralVote.nextNodeLocal] at hR
  unfold AbstractEphemeralVote.nextNodeActive at hR
  simp only [hnr, ↓reduceIte] at hR
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, _ | _ | ⟨cr, src, lmsg, ps⟩⟩
  · left; simpa only [apply_ite AbstractEphemeralVote.Node.recv, ite_self]
        using hR.symm
  all_goals simp
      only [EnumeratedNetwork.transitionEvent, apply_ite AbstractEphemeralVote.Node.recv]
      at hR
  all_goals generalize ctx.interrupt () = ctrl at hR
  all_goals cases ctrl
  all_goals simp only [ite_self] at hR
  all_goals try (left; exact hR.symm)
  all_goals split_ifs at hR with h1 h2 h3 h4
  all_goals try (left; exact hR.symm)
  all_goals
    right
    obtain ⟨hr1, hr2⟩ := h4
    refine ⟨by simpa [Option.isNone_iff_eq_none] using hr1.2.2.2.1, _, _, _, _,
                _, _, rfl, hr1, hr2,
      hR.symm⟩

theorem interpretSend_of_prepare {P1 P2 P3 Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State P1 P2 P3)
    (h1 : Invar crypto codec st) (hps : (computePrepareSend st.nodes).isSome) :
    (interpretSend st).isSome ∧
    (interpretSend st).get!.1 = (computePrepareSend st.nodes).get! := by
  obtain ⟨k, hk, hkn, hks⟩ := computePrepareSend_isSome_node st.nodes hps
  have hps' : st.nodes[k]!.get!.p.send.isSome := by rw [hks]; exact hps
  by_cases hpp : st.extra.pp.send.isSome
  · have hIS : interpretSend st =
        some (st.extra.pp.send.get!.1, some st.extra.pp.send.get!.2) := by
      unfold interpretSend; simp [hpp]
    rw [hIS]
    refine ⟨rfl, ?_⟩
    have hck :=
        (h1.ctxNodes k ⟨hk, hkn⟩).pSendProposal ⟨h1.ppSendLeader hpp, hpp, hps'⟩
    rw [← hks]
    simp only [Option.get!_some]
    rw [hck]
  ·
    have hlv : ¬ LeaderOkA st := fun ha =>
      hpp ((h1.nodes k ⟨hk, hkn⟩).pSendProposed
          ⟨hps', (leaderOkC_iff_a st h1).2 ha⟩)
    have hIS :
        interpretSend st = some ((computePrepareSend st.nodes).get!, none) := by
      unfold interpretSend; dsimp only
      rw [ite_eq_right_of_eq_false _ _ (eq_false hpp),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨hlv, hps⟩)]
    rw [hIS]
    exact ⟨rfl, rfl⟩

theorem p_cert_dest {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
 (hok : Sane st) (h2 :
      let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
       (Nonce := Nonce)
      let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let qyp := AbstractProtocol3.QueryOk
        (spec1.Qyp crypto (AbstractProtocol3.codec1 codec) pcall0.pp)
        (spec2.Qyp crypto (AbstractProtocol3.codec2 codec) pcall0.p)
        (spec3.Qyp crypto (AbstractProtocol3.codec3 codec) pcall0.c)
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy)
    (d : Nat) (c : EphemeralBroadcastAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hlatch : LatchStep st tr) (hnrs : ¬ RetiringStep st tr) :
    let pcall := applyCodec pcall0 codec
    let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
    let st' := next pcall crypto codec ctx0 st tr qy
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
      interpretNode st
    let atr : AbstractEphemeralBroadcast.Transition (Private P1 P2 P3) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }
    let avv := interpretPrivateCall pcall0
    (interpretNodeHelper st'.nodes[d]!.get!).pcert =
      (AbstractEphemeralBroadcast.nextNodeLocal (avv codec) crypto codec
        (AbstractEphemeralBroadcast.proxy c.unseal_ (avv codec) crypto ast
          (interpretNodeHelper st.nodes[d]!.get!)) atr).pcert ∧
    (st.nodes[d]!.get!.p.recv = none → st'.nodes[d]!.get!.p.recv.isSome →
      st'.nodes[d]!.get!.c.send.isSome = !c.checkTimedOut ()) ∧
    (¬ RetiredAt st.nodes[d]!.get! → st.nodes[d]!.get!.c.send = none →
      st'.nodes[d]!.get!.c.send.isSome → st.nodes[d]!.get!.p.recv = none) := by
  intro pcall spec1 spec2 spec3 ctx0 st' ast atr avv
  obtain ⟨q, hq, hq1, hq2, hq3⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h2 hb hd
  subst hq
  obtain ⟨hni, hv1, -⟩ := id hok
  have hnr2 : ¬ AbstractEphemeralVote.Retiring st.time
      (transition2 crypto codec tr ctx0 (some q)) := fun h =>
      hnrs ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h)
  have hnr3 : ¬ AbstractEphemeralVote.Retiring st.time
      (transition3 crypto codec tr ctx0 (some q)) := fun h =>
      hnrs ((transition3_retiring crypto codec tr ctx0 q d c l st hb).1 h)
  have hatr0 : atr.base = tr.base := rfl
  have hrA : ¬ AbstractEphemeralBroadcast.Retiring st.time atr :=
    fun h => hnrs ((abs_retiring_iff st tr atr hatr0).1 h)
  obtain ⟨hN, -, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr (some q) :=
      hN
  set node := st.nodes[d]!.get! with hnode
  have hniD := hni d hd
  have hRp :
      st'.nodes[d]!.get!.p = AbstractEphemeralVote.nextNodeLocal pcall.p crypto
      (AbstractProtocol3.codec2 codec) (computePrepareSend st.nodes) st.extra.p
        st.nodes.length
      st.time (transition2 crypto codec tr ctx0 (some q)) node.p := by
    rw [hN, nextNodes_local pcall crypto codec ctx0 st tr (some q) d c l hb hd]
    simp [hd.1, hnode]
  have hRc :
      st'.nodes[d]!.get!.c = AbstractEphemeralVote.nextNodeLocal pcall.c crypto
      (AbstractProtocol3.codec3 codec) (computeCommitSend st.nodes) st.extra.c
        st.nodes.length
      st.time (transition3 crypto codec tr ctx0 (some q)) node.c := by
    rw [hN, nextNodes_local pcall crypto codec ctx0 st tr (some q) d c l hb hd]
    simp [hd.1, hnode]
  have hlen' :
      st'.nodes.length = st.nodes.length := by rw [hN, nextNodes_length]
  have hs' : st'.nodes[d]!.isSome := by rw [hN, nextNodes_isSome]; exact hd.2
  have hatrb : atr.base = .local_ d c l := hb
  have hprep : atr.abs.prepare = st'.nodes[d]!.get!.p.recv.map (·.1) := by
    show (match tr.base with
      | .local_ dest _ _ =>
        if dest < st'.nodes.length ∧
            st'.nodes[dest]!.isSome then st'.nodes[dest]!.get!.p.recv
        else none
      | .global _ => none).map (fun p : ValueCertificate × ViewValue => p.1) = _
    rw [hb]
    simp only [hlen', hd.1, hs', and_self, ↓reduceIte]
  have hlhs : (interpretNodeHelper st'.nodes[d]!.get!).pcert =
      st'.nodes[d]!.get!.p.recv := rfl
  have hspn : (AbstractEphemeralBroadcast.proxy c.unseal_ (avv codec) crypto ast
      (interpretNodeHelper node)).node.pcert = node.p.recv := rfl
  rw [hlhs]
  rw [← and_assoc]
  refine ⟨?_, fun hnret hc0 hx => ?_⟩
  swap
  · rw [hRc] at hx
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hx
    obtain ⟨_, _, -, hacc, -⟩ :=
      commit_sendFresh_dest pcall0 crypto codec ctx0 st tr q d c l
      hb hnr3 (fun h => hnret (Or.inr (Or.inl h))) hq2 v hc0 hv
    exact Option.isNone_iff_eq_none.mp hacc.2.2.2.1
  rcases vote_nextNodeLocal_recv_cases_full pcall.p crypto
      (AbstractProtocol3.codec2 codec)
      (computePrepareSend st.nodes) st.extra.p st.nodes.length
      st.time (transition2 crypto codec tr ctx0 (some q)) node.p hnr2 with
    hk | ⟨h0, d', ctx', cr, src, lmsg, ps, hb2, hacc, hcx, hrv⟩
  ·
    rw [← hRp] at hk
    refine ⟨by rw [hk, abstract_nextNodeLocal_pcert_keep _ _ _ _ _ hrA
      (by rw [hspn, hprep, hk]; cases node.p.recv <;> simp), hspn],
      fun h0 h1 => by rw [hk, h0] at h1; cases h1⟩
  ·
    rw [transition2_local crypto codec tr ctx0 q d c l hb] at hb2
    obtain ⟨hdd, hcc, hll⟩ :=
        lockstep2_message_inv codec d _ l d' ctx' cr src lmsg ps hb2
    subst hll hdd
    rw [hcc] at hacc
    have he : EnumeratedNetwork.transitionEvent crypto tr.base =
        .message lmsg (EnumeratedNetwork.signMessages crypto ps src) := by rw [hb]; rfl
    have heA : EnumeratedNetwork.transitionEvent crypto atr.base =
        .message lmsg (EnumeratedNetwork.signMessages crypto ps src) := he
    obtain ⟨m, hm⟩ := decode2_prepare codec lmsg hacc.2.1.1
    have hnret : ¬ RetiredAt node := fun hr => by
      obtain ⟨t, ht⟩ := retired_timeout st tr d' c _ hlatch hb hd hr hnrs
      cases ht
    have hc0 : node.c.send = none := by
      cases hx : node.c.send with
      | none => rfl
      | some _ =>
        have := (hniD.cSendRecv hnret (by rw [hx]; rfl)).1
        rw [h0] at this; cases this
    rw [← hRp] at hrv
    have hcs' : (st'.nodes[d']!.get!.c.send).isSome = !c.checkTimedOut () := by
      rw [hRc]
      by_cases hto : c.checkTimedOut ()
      · rw [hto]
        cases hx : (AbstractEphemeralVote.nextNodeLocal pcall.c crypto
            (AbstractProtocol3.codec3 codec) (computeCommitSend st.nodes)
              st.extra.c st.nodes.length
            st.time (transition3 crypto codec tr ctx0 (some q))
              node.c).send with
        | none => rfl
        | some v =>
          obtain ⟨-, -, -, -, -, hnto⟩ :=
            commit_sendFresh_dest pcall0 crypto codec ctx0 st tr q d' c _ hb
              hnr3 (fun h => hnret (Or.inr (Or.inl h))) hq2 v hc0 hx
          exact absurd hto hnto
      · rw [commit_send_dest pcall0 crypto codec ctx0 st tr q d' c _ hb hnr3
          (fun h => hnret (Or.inr (Or.inl h))) hd hq1 hq2 lmsg _ he hacc
          hto hc0]
        simp [hto]
    refine ⟨?_, fun _ _ => hcs'⟩
    rw [hrv]
    set sp := AbstractEphemeralBroadcast.proxy c.unseal_ (avv codec) crypto ast
      (interpretNodeHelper node) with hsp
    have hncr : ¬ AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec
        c.unseal_ (avv codec) sp.xz.csend sp.size sp.extra.priv sp.node d'
          (EnumeratedNetwork.transitionEvent crypto atr.base) := by
      intro h
      rw [heA] at h
      obtain ⟨-, -, hph, -⟩ := h
      have hnn : interpretPhaseHelper codec pcall
          (EphemeralBroadcastAPI.checkViewProof c.unseal_)
          (interpretPrivate st) d' lmsg (EnumeratedNetwork.signMessages crypto ps src) ≠
            .noop := by
        intro hn
        have :
            (avv codec).phase (EphemeralBroadcastAPI.checkViewProof c.unseal_)
            sp.extra.priv d'
            lmsg (EnumeratedNetwork.signMessages crypto ps src) = .noop := hn
        rw [this] at hph; exact hph
      obtain ⟨-, hacc3⟩ :=
          interpretPhase_commit_inv codec pcall _ st d' lmsg _ hnn
      obtain ⟨m3, hm3⟩ := decode3_commit codec lmsg hacc3.2.1.1
      rw [hm] at hm3; cases hm3
    have hsend : sp.extra.send.isSome :=
        (interpretSend_of_prepare crypto codec st hok hacc.1).1
    have hvp :
        (AbstractEphemeralBroadcast.nextNodeViewProof (avv codec) crypto codec
        sp atr).isSome := by
      rw [← v_proof_dest pcall0 crypto codec ctx0 st tr q d' c _ atr hb hatrb hd
        hni hnret hnr2
        hq1 hq2 hq3, vote_nextNodeLocal_vproof_keep _ _ _ _ _ _ _ _ _
          hnr2 hacc.2.2.1]
      exact hacc.2.2.1
    have hpre : atr.abs.prepare.isSome := by rw [hprep, hrv]; rfl
    rw [abstract_nextNodeLocal_pcert_new (avv codec) crypto codec sp
      atr d' c _ lmsg
      (EnumeratedNetwork.signMessages crypto ps src) hatrb hrA heA (by simp [hm])
        hncr hpre hsend
      (by rw [hspn]; simp [h0]) hvp]
    dsimp only
    rw [hprep, hrv]
    simp only [Option.map_some, Option.get!_some]
    have hval : sp.extra.send.get!.1 =
        (pcall.p.decode lmsg (EnumeratedNetwork.signMessages crypto ps src)).get!.val :=
          by
      rw [hacc.2.2.2.2.2]
      exact (interpretSend_of_prepare crypto codec st hok hacc.1).2
    have hview : sp.extra.params.view = st.extra.p.params.view := hv1
    have hcx' : (avv codec).certx sp.extra.priv
        { view := st.extra.p.params.view,
          votedata :=
            (pcall.p.decode lmsg (EnumeratedNetwork.signMessages crypto ps src)).get!.raw,
          voters := pcall.p.newCertificate st.extra.p.priv d'
            (pcall.p.decode lmsg (EnumeratedNetwork.signMessages crypto ps src)).get!.src
            (pcall.p.decode lmsg (EnumeratedNetwork.signMessages crypto ps src)).get!.raw
            (EnumeratedNetwork.signMessages crypto ps src) } =
        some
          (pcall.p.decode lmsg (EnumeratedNetwork.signMessages crypto ps src)).get!.val :=
          hcx
    simp only [hval, hview, hcx', ↓reduceIte]

theorem reachable_node_next_local_prepare_receipt
    {M1 M2 M3 P1 P2 P3 Nonce : Type} (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (id : NodeID)

    (hok : Sane st)
    (hlatch : LatchStep st tr)
    (hret : match tr.base with
      | .local_ dest ctx l =>
        ¬ (dest = id ∧ ctx.retire () = true ∧
            (match l with | .timeout t => t ≤ st.time | _ => True))
      | .global _ => True)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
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
    (h4 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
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

    (interpretNode codec st' id st'.nodes[id]!.get!).pcert =
      (AbstractEphemeralBroadcast.nextNode ((interpretPrivateCall pcall0) codec)
        crypto codec ast atr id
        (interpretNode codec st id st.nodes[id]!.get!)).pcert := by
  intro spec1 spec2 spec3 ctx0 ast atr pcall st'
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h4; exact h4.elim
  have hatr : atr.base = tr.base := rfl
  have hNN :
      AbstractEphemeralBroadcast.nextNode ((interpretPrivateCall pcall0) codec)
      crypto codec ast atr id (interpretNode codec st id st.nodes[id]!.get!) =
      if id = d then AbstractEphemeralBroadcast.nextNodeLocal
                      (interpretPrivateCall pcall0 codec)
        crypto codec (AbstractEphemeralBroadcast.proxy c.unseal_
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
    exact (p_cert_dest pcall0 crypto cparams codec st tr qy hok h3 id c l
        hb h2 hlatch hnrs).1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hid)]
    show (interpretNodeHelper st'.nodes[id]!.get!).pcert =
        (interpretNodeHelper st.nodes[id]!.get!).pcert
    rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1,
      nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy id
        (by rw [hb]; exact Ne.symm hid)]

theorem abstract_nextNodeLocal_precv {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractEphemeralBroadcast.StateProxy Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce)
    (d : Nat) (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l)
    (hr : ¬ AbstractEphemeralBroadcast.Retiring sp.time tr) :
    (AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec sp tr).precv =
      if sp.node.precv.isSome then sp.node.precv
      else if tr.abs.precv.isSome ∧ (c.unseal_ tr.abs.precv.get!.2 ()).isSome ∧
          (c.unseal_ tr.abs.precv.get!.2 ()).get!.1 = tr.abs.precv.get!.1 then tr.abs.precv
      else sp.node.precv := by
  have e : (AbstractEphemeralBroadcast.nextNodeLocal pcall crypto
      codec sp tr).precv =
      (AbstractEphemeralBroadcast.nextNodeRule pcall crypto codec sp
          tr).precv := by
    rfl
  rw [e]
  unfold AbstractEphemeralBroadcast.nextNodeRule
  simp only [hr, ↓reduceIte, hb]
  generalize (if sp.node.precv.isSome = true then sp.node.precv
      else if tr.abs.precv.isSome = true ∧ (c.unseal_ tr.abs.precv.get!.2
                                                   ()).isSome = true ∧
          (c.unseal_ tr.abs.precv.get!.2 ()).get!.1 = tr.abs.precv.get!.1 then tr.abs.precv
      else sp.node.precv) = P
  repeat' split
  all_goals rfl

theorem reachable_node_next_precv {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (id : NodeID)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome) (h3 :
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
    (h4 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (hnrs :
      (match tr.base with | .local_ dest _ _ => dest =
                           id | .global _ => False) →
      ¬ RetiringStep st tr) :
    let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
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
    (interpretNode codec st' id st'.nodes[id]!.get!).precv =
      (AbstractEphemeralBroadcast.nextNode ((interpretPrivateCall pcall0) codec)
        crypto codec ast atr id
        (interpretNode codec st id st.nodes[id]!.get!)).precv := by
  intro spec1 spec2 spec3 ctx0 ast atr pcall st'
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h4; exact h4.elim
  have hatr : atr.base = tr.base := rfl
  have hNN :
      AbstractEphemeralBroadcast.nextNode ((interpretPrivateCall pcall0) codec)
      crypto codec ast atr id (interpretNode codec st id st.nodes[id]!.get!) =
      if id = d then AbstractEphemeralBroadcast.nextNodeLocal
                      (interpretPrivateCall pcall0 codec)
        crypto codec (AbstractEphemeralBroadcast.proxy c.unseal_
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
    have hnr1 : ¬ AbstractPreprepare.Retiring st.time
        (transition1 crypto codec tr ctx0 (some q)) := fun h =>
        hnr ((transition1_retiring crypto codec tr ctx0 q id c l st hb).1 h)
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl),
      abstract_nextNodeLocal_precv _ _ _ _ _ id c l (by rw [hatr, hb])
        (fun h => hnr ((abs_retiring_iff st tr atr hatr).1 h))]
    set node := st.nodes[id]!.get! with hnode
    have hRpp : st'.nodes[id]!.get!.pp =
        AbstractPreprepare.nextNodeLocal crypto codec pcall.pp
        st.extra.pp (decide (LeaderOkC st)) (leader st) st.time
        (transition1 crypto codec tr ctx0 (some q)) node.pp := by
      rw [hN, nextNodes_local pcall crypto codec ctx0 st tr
          (some q) id c l hb h2]
      simp [h2.1, hnode]
    have hlen' :
        st'.nodes.length = st.nodes.length := by rw [hN, nextNodes_length]
    have hs' : st'.nodes[id]!.isSome := by rw [hN, nextNodes_isSome]; exact h2.2
    have hprecv : atr.abs.precv = st'.nodes[id]!.get!.pp.recv := by
      show (match tr.base with
        | .local_ dest _ _ =>
          if dest < st'.nodes.length ∧
              st'.nodes[dest]!.isSome then st'.nodes[dest]!.get!.pp.recv
          else none
        | .global _ => none) = _
      rw [hb]
      simp only [hlen', h2.1, hs', and_self, ↓reduceIte]
    have hsn : (AbstractEphemeralBroadcast.proxy c.unseal_
        (interpretPrivateCall pcall0 codec) crypto
        ast (interpretNodeHelper node)).node.precv = node.pp.recv := rfl
    show st'.nodes[id]!.get!.pp.recv = _
    rw [hsn, hprecv, hRpp]
    by_cases hr : node.pp.recv.isSome
    · rw [preprepare_nextNodeLocal_recv _ _ _ _ _ _ _ _ _ hr hnr1,
        ite_eq_left_of_eq_true _ _ (eq_true hr)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)]
      rcases preprepare_nextNodeLocal_cases crypto codec pcall.pp
          st.extra.pp _ _ _
          (transition1 crypto codec tr ctx0 (some q)) node.pp
            hnr1 with hk | ⟨-, d1, ctx1, l1, msg, sigs, hb1, -, hacc, hrec⟩
      · rw [hk, ite_eq_right_of_eq_false _ _ (eq_false (by simp [hr]))]
      · rw [hrec]
        have hctx : ctx1.unseal_ = c.unseal_ := by
          rw [transition1_local crypto codec tr ctx0 q id c l hb] at hb1
          obtain ⟨l', hl', -⟩ :=
            lockstep1_local codec id (EphemeralBroadcastImplementation.context
            codec (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
          rw [hl'] at hb1
          simp only [EnumeratedNetwork.Transition.local_.injEq] at hb1
          rw [← hb1.2.1]; rfl
        have hu := hacc.2.2.2.1
        rw [hctx] at hu
        rw [ite_eq_left_of_eq_true _ _
            (eq_true ⟨rfl, by simpa using hu, by simp [hctx]⟩)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hid)]
    show st'.nodes[id]!.get!.pp.recv = st.nodes[id]!.get!.pp.recv
    rw [hN, nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy id
          (by rw [hb]; exact Ne.symm hid)]

theorem abstract_node_ext (a b : AbstractEphemeralBroadcast.Node)
    (h1 : a.vproof = b.vproof) (h2 : a.pcert = b.pcert) (h3 : a.ccert = b.ccert)
    (h4 : a.precv = b.precv) (h5 : a.cvote = b.cvote)
    (h6 : a.retired = b.retired) : a = b := by
  cases a; cases b
  simp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4 h5 h6
  rfl

theorem reachable_node_next_local_retiring {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (id : NodeID)

    (h1 : Invar crypto codec st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h4 :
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
    (h5 : match tr.base with
      | .local_ dest ctx l =>
        dest = id ∧ ctx.retire () = true ∧
            (match l with | .timeout t => t ≤ st.time | _ => True)
      | .global _ => False) :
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

    interpretNode codec st' id st'.nodes[id]!.get! =
      AbstractEphemeralBroadcast.nextNode ((interpretPrivateCall pcall0) codec)
        crypto codec ast atr id
        (interpretNode codec st id st.nodes[id]!.get!) := by
  intro spec1 spec2 spec3 ctx0 ast atr pcall st'
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h5; exact h5.elim
  rw [hb] at h5
  obtain ⟨rfl, hret, htime⟩ := h5
  have hatr : atr.base = tr.base := rfl
  have hrs :
      RetiringStep st tr := by unfold RetiringStep; rw [hb]; exact ⟨hret, htime⟩
  obtain ⟨q, rfl⟩ :=
      queryValidity_some crypto codec _ st tr.base qy h4 d c l hb h3
  have hNN :
      AbstractEphemeralBroadcast.nextNode ((interpretPrivateCall pcall0) codec)
      crypto codec ast atr d (interpretNode codec st d st.nodes[d]!.get!) =
      AbstractEphemeralBroadcast.nextNodeLocal
        (interpretPrivateCall pcall0 codec) crypto codec
          (AbstractEphemeralBroadcast.proxy c.unseal_
          (interpretPrivateCall pcall0 codec)
          crypto ast (interpretNodeHelper st.nodes[d]!.get!)) atr := by
    show (match atr.base with
      | .local_ dest ctx _ => if d = dest then _ else _
      | .global _ => _) = _
    rw [hatr, hb]
    exact ite_eq_left_of_eq_true _ _ (eq_true rfl)
  rw [hNN]
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := abstract_nextNodeLocal_retiring
    (interpretPrivateCall pcall0 codec) crypto codec
    (AbstractEphemeralBroadcast.proxy c.unseal_
      (interpretPrivateCall pcall0 codec)
      crypto ast (interpretNodeHelper st.nodes[d]!.get!)) atr
    ((abs_retiring_iff st tr atr hatr).2 hrs)
  obtain ⟨hpp1, hpp2, hp', hc'⟩ :=
    (nextNodes_dest_retired pcall crypto codec ctx0 st tr q d c l hb h3).1 hrs
  have hn' : st'.nodes[d]!.get! =
      (nextNodes crypto codec ctx0 pcall st tr (some q))[d]!.get! := by
    rw [(next_nodes_extra pcall crypto codec ctx0 st tr (some q)).1]
  have hqs := queryValidity_some crypto codec _ st tr.base (some q) h4
  have F := nextNodes_node_facts pcall crypto codec ctx0 st tr (some q) hqs d h3
  apply abstract_node_ext
  · show st'.nodes[d]!.get!.p.vproof = _
    rw [e1, hn', hp']
  · show (interpretNodeHelper st'.nodes[d]!.get!).pcert = _
    rw [e2, hn']
    simp only [interpretNodeHelper, hp']
  · show st'.nodes[d]!.get!.c.recv = _
    rw [e3, hn', hc']
  · show st'.nodes[d]!.get!.pp.recv = _
    rw [e4, hn', hpp1]
  · show st'.nodes[d]!.get!.c.send = _
    rw [e5, hn', hc']
    rfl
  · show decide (RetiredAt st'.nodes[d]!.get!) = _
    rw [e6]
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
    have hL : AbstractEphemeralBroadcast.leader
          (AbstractEphemeralBroadcast.proxy c.unseal_
          (interpretPrivateCall pcall0 codec) crypto ast
          (interpretNodeHelper st.nodes[d]!.get!)).extra.params
        (AbstractEphemeralBroadcast.proxy c.unseal_
          (interpretPrivateCall pcall0 codec) crypto ast
          (interpretNodeHelper st.nodes[d]!.get!)).size = leader st :=
            abstract_leader_interpret codec st
    have hlok : (AbstractEphemeralBroadcast.proxy c.unseal_
          (interpretPrivateCall pcall0 codec) crypto ast
          (interpretNodeHelper st.nodes[d]!.get!)).leaderok =
            decide (LeaderOkA st) :=
      proxy_leaderok c.unseal_ (interpretPrivateCall pcall0 codec)
        crypto codec st (interpretNodeHelper st.nodes[d]!.get!)
    have hsend : (AbstractEphemeralBroadcast.proxy c.unseal_
          (interpretPrivateCall pcall0 codec) crypto ast
          (interpretNodeHelper st.nodes[d]!.get!)).extra.send =
            interpretSend st := rfl
    have hnode : (AbstractEphemeralBroadcast.proxy c.unseal_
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
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [interpretNodeHelper, decide_eq_false_iff_not]
        exact fun h => hR' (F.2.2.1 h)
      · apply Bool.eq_false_iff.mpr
        intro h
        apply hR'
        unfold RetiredAt; right; right
        rw [hc']; show (_ || _) = true
        simp only [interpretNodeHelper] at h; rw [h, Bool.or_true]
      · apply Bool.eq_false_iff.mpr
        intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hA, hdl⟩, hIS⟩ := h
        have hpp : st.extra.pp.send.isSome := by
          by_contra hn
          unfold interpretSend at hIS
          simp only [hn, ↓reduceIte, hA, not_true_eq_false, false_and] at hIS
          simp at hIS
        apply hR'
        unfold RetiredAt; left
        rw [hpp2, hdl, hpp]; simp

theorem ite_cases' {α : Type} {p : α → Prop} (c : Prop) [Decidable c] (a b : α)
    (ha : c → p a) (hb : ¬ c → p b) : p (if c then a else b) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact ha h
  · rw [ite_eq_right h]; exact hb h

theorem absNode_cvote_form (nd : AbstractEphemeralBroadcast.Node)
    (a : Option (ViewProof × ViewValue × Option ValueCertificate))
    (b : Option (ViewValue × ViewProof))
    (cc : Option (ValueCertificate × ViewValue)) (P : Option
        (ValueCertificate × ViewValue)) (t : Bool) (hnone : nd.pcert = none) :
    let cv : Option ViewValue :=
      if P.isSome ∧ t then some P.get!.2 else nd.cvote
    let n' : AbstractEphemeralBroadcast.Node :=
      { nd with vproof := a, precv := b, pcert := P, cvote := cv, ccert := cc }
    (n'.cvote = nd.cvote ∧ n'.pcert = nd.pcert) ∨ (nd.pcert = none ∧
      n'.pcert.isSome ∧ n'.cvote = (if t then some n'.pcert.get!.2 else nd.cvote)) :=
          by
  intro cv n'
  cases P with
  | none => exact Or.inl ⟨by simp [n', cv], by simp [n', hnone]⟩
  | some x => exact Or.inr ⟨hnone, rfl, by simp only [n', cv]; cases t <;> simp⟩

theorem abstract_nextNodeLocal_cvote {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractEphemeralBroadcast.StateProxy Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce)
    (d : Nat) (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l)
    (hr : ¬ AbstractEphemeralBroadcast.Retiring sp.time tr) :
    let n' := AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec sp tr
    n'.retired = sp.node.retired ∧
    ((n'.cvote = sp.node.cvote ∧ n'.pcert = sp.node.pcert) ∨
      (sp.node.pcert = none ∧ n'.pcert.isSome ∧ n'.cvote =
          (if !c.checkTimedOut () then
            some n'.pcert.get!.2 else sp.node.cvote))) := by
  intro n'
  have hn' :
      n' = AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec sp tr :=
      rfl
  clear_value n'
  subst hn'
  obtain ⟨base, abs⟩ := tr
  unfold AbstractEphemeralBroadcast.nextNodeLocal
  unfold AbstractEphemeralBroadcast.nextNodeRule
  simp only [hr, ↓reduceIte]
  simp only at hb
  subst hb
  rcases l with _ | _ | ⟨cr, src, msg, ps⟩
  all_goals dsimp only
  all_goals split
  all_goals try
    (split <;> (try split) <;> exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
  all_goals refine ⟨?_, ?_⟩
  all_goals try
    (rw [apply_ite AbstractEphemeralBroadcast.Node.retired]; exact ite_self _)
  all_goals
    refine ite_cases' (p := fun n' : AbstractEphemeralBroadcast.Node =>
      (n'.cvote = sp.node.cvote ∧ n'.pcert = sp.node.pcert) ∨
      (sp.node.pcert = none ∧ n'.pcert.isSome ∧ n'.cvote =
          (if !c.checkTimedOut () then
            some n'.pcert.get!.2 else sp.node.cvote))) _ _ _
      (fun hB => ?_) (fun _ => Or.inl ⟨rfl, rfl⟩)
    exact absNode_cvote_form _ _ _ _ _ _ (Option.isNone_iff_eq_none.mp hB.2.2.2.1)

theorem reachable_node_next_local {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (id : NodeID)

    (hok : Sane st)
    (hbcs : BroadcastContextStep codec st tr)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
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
    (h4 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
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

    interpretNode codec st' id st'.nodes[id]!.get! =
      AbstractEphemeralBroadcast.nextNode ((interpretPrivateCall pcall0) codec)
        crypto codec ast atr id
        (interpretNode codec st id st.nodes[id]!.get!) := by
  have hlatch : LatchStep st tr := hbcs.1
  intro spec1 spec2 spec3 ctx0 ast atr pcall st'
  by_cases hret : match tr.base with
      | .local_ dest ctx l =>
        dest = id ∧ ctx.retire () = true ∧
            (match l with | .timeout t => t ≤ st.time | _ => True)
      | .global _ => False
  · exact reachable_node_next_local_retiring pcall0 crypto cparams codec st tr
        qy id hok h2 h3 hret
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h4; exact h4.elim
  rw [hb] at hret
  have hatr : atr.base = tr.base := rfl
  have hN := (next_nodes_extra pcall crypto codec ctx0 st tr qy).1
  have hNN :
      AbstractEphemeralBroadcast.nextNode ((interpretPrivateCall pcall0) codec)
      crypto codec ast atr id (interpretNode codec st id st.nodes[id]!.get!) =
      if id = d then AbstractEphemeralBroadcast.nextNodeLocal
                      (interpretPrivateCall pcall0 codec)
        crypto codec (AbstractEphemeralBroadcast.proxy c.unseal_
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
    hok hlatch h2 h3 (by rw [hb]; trivial)
  have hpc :=
    reachable_node_next_local_prepare_receipt pcall0 crypto cparams codec st tr
    qy id hok hlatch hret' h2 h3 (by rw [hb]; trivial)
  have hcc := reachable_node_next_local_commit_certificate pcall0 crypto cparams
    codec st tr qy id hok hbcs h2 h3 (by rw [hb]; trivial)
  have hpr :=
    reachable_node_next_precv pcall0 crypto cparams codec st tr qy id h2 h3
    (by rw [hb]; trivial) (fun _ => hrs)
  obtain ⟨q, rfl⟩ :=
      queryValidity_some crypto codec _ st tr.base qy h3 id c l hb h2
  have hnrA : ¬ AbstractEphemeralBroadcast.Retiring st.time atr :=
    fun h => hrs ((abs_retiring_iff st tr atr hatr).1 h)
  obtain ⟨er, ecv⟩ :=
    abstract_nextNodeLocal_cvote (interpretPrivateCall pcall0 codec) crypto
    codec
    (AbstractEphemeralBroadcast.proxy c.unseal_
      (interpretPrivateCall pcall0 codec)
      crypto ast (interpretNodeHelper st.nodes[id]!.get!)) atr id c l
      (by rw [hatr, hb]) hnrA
  have hqs := queryValidity_some crypto codec _ st tr.base (some q) h3
  have F :=
      nextNodes_node_facts pcall crypto codec ctx0 st tr (some q) hqs id h2
  rw [← hN] at F
  have hinv' : Invar crypto codec st' :=
    reachable_invar_next pcall0 crypto cparams codec st tr (some q) hok hbcs h3
  have hid' : id < st'.nodes.length ∧ st'.nodes[id]!.isSome := by
    rw [hN, nextNodes_length, nextNodes_isSome]; exact h2
  have hni' := hinv'.nodes id hid'
  have hni := hok.nodes id h2
  have hpcE : (interpretNode codec st' id st'.nodes[id]!.get!).pcert =
      (AbstractEphemeralBroadcast.nextNode ((interpretPrivateCall pcall0) codec)
        crypto codec ast atr id
        (interpretNode codec st id st.nodes[id]!.get!)).pcert := hpc
  rw [hNN, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hpcE
  refine abstract_node_ext _ _ hvp hpc hcc hpr ?_ ?_
  ·
    obtain ⟨-, hB, hA⟩ := p_cert_dest pcall0 crypto cparams codec st tr
      (some q) hok h3 id c l hb h2 hlatch hrs
    rw [hNN, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    show st'.nodes[id]!.get!.c.send = _
    have hpc' : st'.nodes[id]!.get!.p.recv = _ := hpcE
    by_cases hr0 : RetiredAt st.nodes[id]!.get!
    · obtain ⟨t, ht⟩ := retired_timeout st tr id c l hlatch hb h2 hr0 hrs
      subst ht
      obtain ⟨-, e2, -, e4, -⟩ :=
        nextNodes_dest_timeout pcall crypto codec ctx0 st tr q id c t hb h2 hrs
      rw [← hN] at e2 e4
      have hp0 : st.nodes[id]!.get!.p.recv = none :=
        Option.isNone_iff_eq_none.mp (hni.retiredReset hr0).2.2
      rcases ecv with ⟨e, -⟩ | ⟨-, e, -⟩
      · rw [e4, e]; rfl
      · rw [e2, hp0] at hpc'
        rw [← hpc'] at e; simp at e
    · have hr0' : ¬ RetiredAt st'.nodes[id]!.get! :=
          fun h => hr0 ((F.2.2.2 hrs).1 h)
      have c9 := hni'.cSendRecv hr0'
      rcases ecv with ⟨e, ep⟩ | ⟨ep0, ep, e⟩
      · rw [e]
        show st'.nodes[id]!.get!.c.send = st.nodes[id]!.get!.c.send
        cases hcs : st.nodes[id]!.get!.c.send with
        | some v => rw [← hcs]; exact F.2.1 (by rw [hcs]; rfl)
        | none =>
          cases hcs' : st'.nodes[id]!.get!.c.send with
          | none => rfl
          | some v =>
            exfalso
            obtain ⟨hpr', -⟩ := c9 (by rw [hcs']; rfl)
            have E : st'.nodes[id]!.get!.p.recv = st.nodes[id]!.get!.p.recv :=
              hpc'.trans ep
            rw [E, hA hr0 hcs (by rw [hcs']; rfl)] at hpr'
            cases hpr'
      · have hpr' : st'.nodes[id]!.get!.p.recv.isSome := by rw [hpc']; exact ep
        have hcs := hB ep0 hpr'
        rw [e, ← hpc', ← hcs]
        cases hcs' : st'.nodes[id]!.get!.c.send with
        | some v =>
          obtain ⟨-, hv⟩ := c9 (by rw [hcs']; rfl)
          rw [hcs'] at hv
          simp only [Option.isSome_some, ↓reduceIte]
          rw [← hv]; rfl
        | none =>
          have hn0 : st.nodes[id]!.get!.c.send = none := by
            cases hcs : st.nodes[id]!.get!.c.send with
            | none => rfl
            | some v =>
              have := F.2.1 (by rw [hcs]; rfl)
              rw [hcs, hcs'] at this; cases this
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          exact hn0.symm
  ·
    rw [hNN, ite_eq_left_of_eq_true _ _ (eq_true rfl), er]
    show decide (RetiredAt st'.nodes[id]!.get!) =
        decide (RetiredAt st.nodes[id]!.get!)
    exact decide_eq_decide.mpr (F.2.2.2 hrs)

theorem nodesCommitSends_unique (nodes : List (Option Node)) (j : NodeID)
    (h1 : j < nodes.length) (h2 : (SpecLibrary.honestMajorities
      (Partition.count (AbstractEphemeralBroadcast.seqHonest nodes))
      (nodesCommitSends nodes))[j]!)
    (h3 : (nodesCommitSends nodes)[j]!.isSome) :
    computeCommitSend nodes = (nodesCommitSends nodes)[j]! := by
  rw [computeCommitSend_by]
  exact sends_unique_by (·.c.send) nodes j h1 h2 h3
theorem computeCommitSend_monotonic {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (h3 :
      let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
       (Nonce := Nonce)
      let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      ProofBuilder.QueryValidity crypto codec (AbstractProtocol3.QueryOk
          (spec1.Qyp crypto (AbstractProtocol3.codec1 codec) pcall0.pp)
          (spec2.Qyp crypto (AbstractProtocol3.codec2 codec) pcall0.p)
          (spec3.Qyp crypto (AbstractProtocol3.codec3 codec) pcall0.c))
          st tr.base qy) :

    let pcall := applyCodec pcall0 codec
    let spec1 :=
        AbstractPreprepare.spec (Private := P1) (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
    let st' := next pcall crypto codec ctx0 st tr qy
    (computeCommitSend st.nodes).isSome →
      computeCommitSend st.nodes = computeCommitSend st'.nodes := by
  intro pcall spec1 spec2 spec3 ctx0 st' h
  have hq := queryValidity_some crypto codec _ st tr.base qy h3
  exact (computeCommitSend_next pcall crypto codec ctx0 st tr qy
    (fun i hi hn hs =>
      (nextNodes_node_facts pcall crypto codec ctx0 st tr qy hq i
          ⟨hi, hn⟩).2.1 hs) h).symm
end EphemeralBroadcastRestriction
