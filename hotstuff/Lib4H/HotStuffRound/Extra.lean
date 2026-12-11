import Lib4H.HotStuffRound.Invar

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffRoundRestriction

theorem prepare_send_on_preprepare_dest {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hq1 : _root_.AbstractPreprepare.QueryValidHelper (codecPP codec)
        (pcall0.first (codecPP codec)) (AbstractProtocol2Sum.state1 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first)
    (hq3 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.p (codecPC codec)) (codecPC codec)
        (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.p)
    (hq4 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.c (codecC codec)) (codecC codec)
        (AbstractProtocol3.state3 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.c)
    (hto : ¬ c.stopped ())
    (hmv : ∀ s, q.first.nowSendableMessage c.unseal_ () = some s →
      c.mayVote s.2.2 = true) (h0 : st.nodes[d]!.get!.second.pp.send = none)
    (hr0 : st.nodes[d]!.get!.first.recv = none)
    (hnr1 : ¬ _root_.AbstractPreprepare.Retiring st.time
        (transition1 crypto codec tr ctx0 (some q)))
    (hl1 : _root_.AbstractPreprepare.RetireOk st.nodes[d]!.get!.first
        (transition1 crypto codec tr ctx0 (some q)))
    (hk2 : ¬ AbstractRelayedVote.Broken st.extra.second.pp
      st.nodes[d]!.get!.second.pp (transition2 crypto codec tr ctx0 (some q)))
    (hnr2 : ¬ AbstractRelayedVote.Retiring st.time
        (transition2 crypto codec tr ctx0 (some q)))
    (hr : (_root_.AbstractPreprepare.nextNodeLocal crypto (codecPP codec)
      (applyCodec pcall0 codec).first st.extra.first
      (decide (LeaderOkC st)) (leader st) st.time
      (transition1 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.first).recv.isSome) :
    (AbstractRelayedVote.nextNodeLocal (applyCodec pcall0 codec).second.pp
      crypto (codecP codec) (computePrepareSend st.nodes) st.extra.second.pp
        st.nodes.length st.time (transition2 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.pp).send.isSome := by
  rcases preprepare_nextNodeLocal_cases crypto (codecPP codec)
      (applyCodec pcall0 codec).first st.extra.first (decide (LeaderOkC st))
      (leader st) st.time (transition1 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.first hnr1 hl1 with
    hk | ⟨-, d1, ctx1, l1, msg, sigs, hb1, he1, hacc, -⟩
  · rw [hk, hr0] at hr; simp at hr
  · rw [transition1_local crypto codec tr ctx0 q d c l hb] at hb1 he1
    generalize hC : HotStuffRoundImplementation.context codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q c = C at hb1 he1
    cases l with
    | message cr src lmsg ps =>
      rcases hdec : codec.dec lmsg with _ | m | m <;>
        simp only [AbstractProtocol2Sum.lockstep1, hdec] at hb1 he1
      all_goals try (simp [EnumeratedNetwork.transitionEvent] at he1; done)
      simp only [EnumeratedNetwork.Transition.local_.injEq] at hb1
      obtain ⟨rfl, rfl, -⟩ := hb1
      simp only [EnumeratedNetwork.transitionEvent,
          Runtime.Event.message.injEq] at he1
      obtain ⟨rfl, rfl⟩ := he1
      have he : EnumeratedNetwork.transitionEvent crypto tr.base =
          .message lmsg (EnumeratedNetwork.signMessages crypto ps src) := by
        rw [hb]; rfl
      have htr2 := transition2_local crypto codec tr ctx0 q d c _ hb
      rw [(lockstep_preprepare codec d _ cr src lmsg ps m hdec).2.1] at htr2
      have hpcv : q.second.p.nowEnterView c.unseal_ = none := by
        cases hx : q.second.p.nowEnterView c.unseal_ with
        | none => rfl
        | some _ =>
          exfalso
          have := ((pc_view_spec pcall0 crypto codec st tr q d c hq3).mp
            (by simp [hx])).2.2.2
          rw [he] at this
          rcases this with ha | ha
          · obtain ⟨m3, hm3⟩ := decode3_precommit codec lmsg ha.2.1
            rw [hdec] at hm3; cases hm3
          · obtain ⟨m3, hm3⟩ := decode3_precommit codec lmsg ha.1
            rw [hdec] at hm3; cases hm3
      have hcv : q.second.c.nowEnterView c.unseal_ = none := by
        cases hx : q.second.c.nowEnterView c.unseal_ with
        | none => rfl
        | some _ =>
          exfalso
          have := ((c_view_spec pcall0 crypto codec st tr q d c hq4).mp
            (by simp [hx])).2.2.2
          rw [he] at this
          rcases this with ha | ha
          · obtain ⟨m3, hm3⟩ := decode4_commit codec lmsg ha.2.1
            rw [hdec] at hm3; cases hm3
          · obtain ⟨m3, hm3⟩ := decode4_commit codec lmsg ha.1
            rw [hdec] at hm3; cases hm3
      subst hC
      have hns : (q.first.nowSendableMessage c.unseal_ ()).isSome :=
        (AbstractPreprepare.nowSendable_old (hq1.1 c.unseal_)).1.mpr
          ⟨by simp only [AbstractProtocol2Sum.state1,
                ← AbstractProtocol2Sum.nodes1_spec]; exact hd.1,
           by simp only [AbstractProtocol2Sum.state1, getElem!_sumNodes1,
                Option.isSome_map]; exact hd.2,
           by rw [leaderok_state1, he]
              simp only [AbstractProtocol2Sum.state1, nodes1_get]
              exact hacc⟩
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hns
      have hm := hmv s hs
      apply Option.isSome_iff_exists.mpr
      refine ⟨s.1, vote_nextNodeLocal_send_interrupt _ _ _ _ _ _ _ _ _ hk2 hnr2
          d _ s.1 s.2.2 (by rw [htr2]) ?_ h0⟩
      show HotStuffRoundImplementation.prepareInterruptHelper q c
        (EnumeratedNetwork.transitionEvent crypto tr.base) = _
      rw [he]
      unfold HotStuffRoundImplementation.prepareInterruptHelper
      simp [HotStuffRoundImplementation.isWakeInterrupt,
        HotStuffRoundImplementation.isMessage,
        HotStuffRoundImplementation.enterEither, hpcv, hcv, hto, hs, hm]
    | interrupt =>
      simp [AbstractProtocol2Sum.lockstep1,
          EnumeratedNetwork.transitionEvent] at he1
    | timeout t =>
      simp [AbstractProtocol2Sum.lockstep1,
          EnumeratedNetwork.transitionEvent] at he1

theorem opt_isNone_of_imp {α β : Type _} {a : Option α} {b : Option β}
    (h : a.isSome → b.isSome) (hb : b.isNone) : a.isNone := by
  cases a <;> cases b <;> simp_all

theorem opt_not_isSome_of_isNone {α : Type _} {a : Option α} (h : a.isNone) :
    ¬ a.isSome := by
  cases a <;> simp_all

theorem protocolStable_node_for_congr (pcok pcok' : Bool)
    (nodes nodes' : List (Option Node)) (id : Nat)
    (hp : pcok' = true → pcok = true)
    (hl : nodes'.length = nodes.length) (he : nodes'[id]! = nodes[id]!)
    (h : InterpretProtocolStableNodeFor pcok nodes id) :
      InterpretProtocolStableNodeFor pcok' nodes' id := by
  unfold InterpretProtocolStableNodeFor at h ⊢
  rw [hl, he]
  exact fun hd => ⟨(h hd).1, (h hd).2.1, fun hq => (h hd).2.2 (hp hq)⟩

theorem vote_nextNodeLocal_recv_cases_ok {Private Message Nonce : Type}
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
      (AbstractRelayedVote.AcceptCertificateHelper codec
        (RelayedVoteAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv send
          size node d lmsg (EnumeratedNetwork.signMessages crypto ps src) ∨
       AbstractRelayedVote.AcceptRelayedCertificateHelper codec
        (RelayedVoteAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv send
          size node d lmsg (EnumeratedNetwork.signMessages crypto ps
              src))) := by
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
    | (right
       obtain ⟨hr1, -⟩ := h4
       exact ⟨by simpa [Option.isNone_iff_eq_none] using hr1.2.2.2.1, _, _, _,
         _, _, _, rfl, Or.inl hr1⟩)
    | (right
       exact ⟨by simpa [Option.isNone_iff_eq_none] using h6.2.2.1, _, _, _,
         _, _, _, rfl, Or.inr h6⟩)

theorem vote_nextExtra_ctxok {Private : Type}
    (certx : Private → ValueCertificate → Option ViewValue)
    (stable : Bool) (time delay : Time)
    (ex : AbstractRelayedVote.ExtraState Private)
    (validContext ctxstep perturb : Bool) (send send' : Option ViewValue)
    (delivered' retiring latchbreak leaderHonest : Bool)
    (certok : Bool) (tr : AbstractRelayedVote.ExtraTransition Private) :
    (AbstractRelayedVote.nextExtra certx stable time delay ex validContext
      ctxstep perturb send send' delivered' retiring latchbreak
        leaderHonest certok tr).ctxok = ((ex.ctxok && ctxstep) || tr.ctxok) := by
  rfl

def EngagedAt {P1 P2 P3 P4 Nonce : Type} (nodes' : List (Option Node))
    (tr : Transition P1 P2 P3 P4 Nonce) : Prop :=
  match tr.base with
  | .local_ d _ _ => nodes'[d]!.get!.first.recv.isSome = true ∨
      nodes'[d]!.get!.second.pp.recv.isSome = true ∨
      nodes'[d]!.get!.second.p.recv.isSome = true
  | .global _ => True

noncomputable def postNodes {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) :
    List (Option Node) :=
  let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
    (Message := M1) (Nonce := Nonce)
  let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
    (Nonce := Nonce)
  let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
    (Nonce := Nonce)
  let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
    (Nonce := Nonce)
  let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
  (next (applyCodec pcall0 codec) crypto codec ctx0 st tr qy).nodes

def NodeBridge {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) : Prop :=
  ∀ d c l, tr.base = .local_ d c l →
    d < st.nodes.length ∧ st.nodes[d]!.isSome →
    AbstractHotStuffRound.nextNodeLocal (interpretPrivateCall pcall0 codec)
        crypto codec
        (AbstractHotStuffRound.proxy c.unseal_ (interpretPrivateCall pcall0 codec)
          crypto (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
            interpretNode st)
          (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
            interpretNode st).nodes[d]!.get!)
        ({ base := tr.base, abs := interpretTransition pcall0 cparams crypto
            codec st tr qy } :
          AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce) =
      interpretNodeHelper (postNodes pcall0 crypto codec st tr qy)[d]!.get!

theorem engaged_interpret (n : Node) :
    AbstractHotStuffRound.Engaged (interpretNodeHelper n) ↔
      (n.first.recv.isSome = true ∨ n.second.pp.recv.isSome = true ∨
        n.second.p.recv.isSome = true) := by
  unfold AbstractHotStuffRound.Engaged interpretNodeHelper
  dsimp only
  cases n.second.pp.recv <;> cases n.second.p.recv <;> simp

theorem interpretNodeHelper_ccert (n : Node) :
    (interpretNodeHelper n).ccert = n.second.c.recv := rfl

theorem protocolStable_nodes_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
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
    (h3 : EngagedAt (postNodes pcall0 crypto codec st tr qy) tr →
      match tr.base with
      | .local_ d ctx _ => ¬ ctx.stopped () ∨
          st.nodes[d]!.get!.second.c.recv.isSome
      | .global _ => True)
    (hmv : EngagedAt (postNodes pcall0 crypto codec st tr qy) tr →
      match tr.base, qy with
      | .local_ d ctx _, some q => st.nodes[d]!.get!.second.pp.send.isNone →
        st.nodes[d]!.get!.second.p.recv.isNone →
        st.nodes[d]!.get!.second.c.recv.isNone → ∀ s,
        q.first.nowSendableMessage ctx.unseal_ () = some s →
          ctx.mayVote s.2.2 = true
      | _, _ => True)
    (hcsp :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
      match tr.base, qy with
      | .local_ _ _ _, some q =>
        AbstractRelayedVote.ContextStepOk (pcNodeAt st tr)
          (transition3 crypto codec tr ctx0 (some q)) ∧
        AbstractRelayedVote.ContextStepOk (cNodeAt st tr)
          (transition4 crypto codec tr ctx0 (some q))
      | _, _ => True)
    (h4 : InterpretProtocolStableNodes st.extra.second.p.ctxok st.nodes)
    (hico : InterpretContextOk st)
    (hlatch : LatchStep st tr) (hnr : ¬ SomeRetired st.nodes)
      (hnrs : ¬ RetiringStep st tr) :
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
    InterpretProtocolStableNodes st'.extra.second.p.ctxok st'.nodes := by
  intro pcall spec1 spec2 spec3 spec4 ctx0 st'
  have hI' : Invar crypto codec st' :=
      reachable_invar_next pcall0 crypto cparams codec st tr qy h1 hlatch h2
  have hpc : st.extra.second.p.ctxok = true := hico.2.2.1
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr qy
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr qy := hN
  have hlen : st'.nodes.length = st.nodes.length := by rw [hN, nextNodes_length]
  intro id
  rcases nextNodes_getElem! pcall crypto codec ctx0 st tr qy
      id with he | ⟨c, l, hb, hd, hs, he⟩
  · exact protocolStable_node_for_congr _ _ _ _ id (fun _ => hpc) hlen
      (by rw [hN, he]) (h4 id)
  · obtain ⟨q, hq, hq1, hq2, hq3, hq4⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy id c l h2 hb ⟨hd, hs⟩
    subst hq
    by_cases hEg : EngagedAt st'.nodes tr
    swap
    ·
      have hE' := hEg
      unfold EngagedAt at hE'
      rw [hb] at hE'
      simp only [not_or, Bool.not_eq_true] at hE'
      obtain ⟨e1, e2, e3⟩ := hE'
      unfold InterpretProtocolStableNodeFor
      intro _
      dsimp only
      refine ⟨fun _ _ h => ?_, fun _ h => ?_, fun _ _ h => ?_⟩
      · rw [e1] at h; cases h
      · rw [e2] at h; cases h
      · rw [e3] at h; cases h
    have hto0 : ¬ c.stopped () ∨ st.nodes[id]!.get!.second.c.recv.isSome := by
      have := h3 hEg; rw [hb] at this; exact this
    have hmv' : st.nodes[id]!.get!.second.pp.send.isNone →
        st.nodes[id]!.get!.second.p.recv.isNone →
        st.nodes[id]!.get!.second.c.recv.isNone →
        ∀ s, q.first.nowSendableMessage c.unseal_ () = some s →
        c.mayVote s.2.2 = true := by
      have := hmv hEg; simp only [hb] at this; exact this
    have hcsp' := hcsp
    simp only [hb] at hcsp'
    rw [pcNodeAt_local st tr id c l hb ⟨hd, hs⟩,
      cNodeAt_local st tr id c l hb ⟨hd, hs⟩] at hcsp'
    have hpctx : st.extra.second.pp.ctxok := h1.2.2.2.2.1
    have hcs2 :=
      (vote_contextStepOk_local pcall0 crypto cparams codec st tr q id
      c l hpctx hlatch h2 hb).1
    rw [pNodeAt_local st tr id c l hb ⟨hd, hs⟩] at hcs2
    have ho := h4 id ⟨hd, hs⟩
    obtain ⟨hk2, hk3, hk4⟩ := not_broken_children crypto codec st tr ctx0 q id
        c l h1 hlatch hb ⟨hd, hs⟩
    obtain ⟨hl1, -, -⟩ :=
        latchStep_children crypto codec st tr ctx0 q id c l hlatch hb ⟨hd, hs⟩
    have hnr1 : ¬ _root_.AbstractPreprepare.Retiring st.time
        (transition1 crypto codec tr ctx0 (some q)) := fun h =>
        hnrs ((transition1_retiring crypto codec tr ctx0 q id c l st hb).1 h)
    have hnr2 : ¬ AbstractRelayedVote.Retiring st.time
        (transition2 crypto codec tr ctx0 (some q)) := fun h =>
        hnrs ((transition2_retiring crypto codec tr ctx0 q id c l st hb).1 h)
    have hnr3 : ¬ AbstractRelayedVote.Retiring st.time
        (transition3 crypto codec tr ctx0 (some q)) := fun h =>
        hnrs ((transition3_retiring crypto codec tr ctx0 q id c l st hb).1 h)
    have hnr4 : ¬ AbstractRelayedVote.Retiring st.time
        (transition4 crypto codec tr ctx0 (some q)) := fun h =>
        hnrs ((transition4_retiring crypto codec tr ctx0 q id c l st hb).1 h)
    have hret0 : ¬ RetiredAt st.nodes[id]!.get! := fun h => hnr ⟨id, hd, hs, h⟩
    have hqs := queryValidity_some crypto codec _ st tr.base (some q) h2
    have hretiff := (nextNodes_node_facts pcall crypto codec ctx0 st tr (some q)
      h1 hlatch hqs id ⟨hd, hs⟩).2.2.2.2 hnrs
    have hEx := nextExtra_local pcall crypto codec ctx0 st tr q
      (nextNodes crypto codec ctx0 pcall st tr (some q)) id c l hb ⟨hd, hs⟩
    rw [← hE] at hEx
    replace hEx : st'.extra = _ := hEx
    have htr3a : (transition3 crypto codec tr ctx0 (some q)).abs =
        tr.abs.second.p := by
      rw [transition3_local crypto codec tr ctx0 q id c l hb]
    have hvok : st'.extra.second.p.ctxok = true →
        (st.extra.second.p.ctxok && ((st.extra.second.p.ctxok &&
          decide (AbstractRelayedVote.ContextStepOk st.nodes[id]!.get!.second.p
            (transition3 crypto codec tr ctx0 (some q)))) ||
          (transition3 crypto codec tr ctx0 (some q)).abs.ctxok)) = true := by
      intro b
      rw [hEx, vote_nextExtra_ctxok, hpc] at b
      rw [htr3a, hpc, ← pcNodeAt_local st tr id c l hb ⟨hd, hs⟩]
      exact b
    intro hid'
    have hret' : ¬ RetiredAt st'.nodes[id]!.get! := by
      rw [hN]; exact fun h => hret0 (hretiff.1 h)
    have o7' := (hI'.1 id hid').2.2.2.2.2.2.2.1 hret'
    have o8' := (hI'.1 id hid').2.2.2.2.2.2.2.2.1 hret'
    have hpok : st'.extra.second.p.ctxok = true → _ := hvok
    rw [hN, he] at o7' o8'
    simp only [Option.get!_some] at o7' o8'
    rw [hN, he]
    simp only [Option.get!_some]
    set node := st.nodes[id]!.get! with hnode
    have hmp := vote_nextNodeLocal_recv pcall.second.p crypto (codecPC codec)
      (computePrecommitSend st.nodes) st.extra.second.p st.nodes.length st.time
      _ _ hk3 hnr3 hpc hcsp'.1
    have hmc := vote_nextNodeLocal_recv pcall.second.c crypto (codecC codec)
      (computeCommitSend st.nodes) st.extra.second.c st.nodes.length st.time
      _ _ hk4 hnr4 hico.2.2.2.1 hcsp'.2
    refine ⟨fun hp' hc' hr => ?_, fun hc' hr => ?_, fun hpok' hc' hr => ?_⟩
    · have hpo : node.second.p.recv.isNone = true := opt_isNone_of_imp hmp hp'
      have hco : node.second.c.recv.isNone = true := opt_isNone_of_imp hmc hc'
      have hto : ¬ c.stopped () := hto0.resolve_right (opt_not_isSome_of_isNone hco)
      suffices hps : (AbstractRelayedVote.nextNodeLocal pcall.second.pp crypto
          (codecP codec) (computePrepareSend st.nodes)
            st.extra.second.pp st.nodes.length
          st.time (transition2 crypto codec tr ctx0 (some q))
            node.second.pp).send.isSome by
        obtain ⟨-, heq⟩ := o7' hps
        rw [← heq]; exact (Option.some_get! _ hps).symm
      by_cases h0 : node.second.pp.send.isSome
      · rw [vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ hk2 h0]; exact h0
      · by_cases hr0 : node.first.recv.isSome
        · exact absurd (by rw [(ho.1 hpo hco hr0)]; rfl) h0
        · exact prepare_send_on_preprepare_dest pcall0 crypto codec ctx0 st tr q
            id c l hb ⟨hd, hs⟩ hq1 hq3 hq4 hto
            (hmv' (by cases hx : node.second.pp.send <;> simp_all) hpo hco)
            (Option.not_isSome_iff_eq_none.mp h0)
            (Option.not_isSome_iff_eq_none.mp hr0) hnr1 hl1 hk2 hnr2 hr
    · have hco : node.second.c.recv.isNone = true := opt_isNone_of_imp hmc hc'
      have hto : ¬ c.stopped () := hto0.resolve_right (opt_not_isSome_of_isNone hco)
      suffices hcs : (AbstractRelayedVote.nextNodeLocal pcall.second.p crypto
          (codecPC codec) (computePrecommitSend st.nodes)
            st.extra.second.p st.nodes.length
          st.time (transition3 crypto codec tr ctx0 (some q))
            node.second.p).send.isSome by
        obtain ⟨-, heq⟩ := o8' hcs
        rw [← heq]; exact (Option.some_get! _ hcs).symm
      by_cases h0 : node.second.p.send.isSome
      · rw [vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ hk3 h0]; exact h0
      · by_cases hr0 : node.second.pp.recv.isSome
        · exact absurd (by rw [(ho.2.1 hco hr0)]; rfl) h0
        · obtain ⟨msg, sigs, he', hacc⟩ :=
            prepare_receive_fresh_dest pcall0 crypto codec ctx0 st tr q
            id c l hb hpctx hk2 hnr2 hcs2 (Option.not_isSome_iff_eq_none.mp hr0)
              hr
          rw [precommit_send_dest pcall0 crypto codec ctx0 st tr q id c l
            hb hpctx hk3 hnr3
            (fun h => hret0 (Or.inr (Or.inl h))) ⟨hd, hs⟩ hq1 hq2
            msg sigs he' hacc hto (Option.not_isSome_iff_eq_none.mp h0)]
          rfl
    ·
      have hco : node.second.c.recv.isNone = true := opt_isNone_of_imp hmc hc'
      have hto : ¬ c.stopped () := hto0.resolve_right (opt_not_isSome_of_isNone hco)
      have hnode0 := hico.2.2.2.2.1 id ⟨hd, hs⟩
      rcases vote_nextNodeLocal_recv_cases_ok pcall.second.p crypto
          (codecPC codec) (computePrecommitSend st.nodes) st.extra.second.p
          st.nodes.length st.time (transition3 crypto codec tr ctx0 (some q))
          node.second.p hk3 hnr3 (hvok hpok') with
        h | ⟨h0, d', ctx', cr, src, lmsg, ps, hb3, hacc⟩
      ·
        rw [h] at hr ⊢
        have hc := ho.2.2 hpc hco hr
        rw [vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ hk4 (by rw [hc]; rfl), hc]
      ·
        have hcs3 : AbstractRelayedVote.ContextStepOk node.second.p
            (transition3 crypto codec tr ctx0 (some q)) :=
          ⟨by rw [hb3]; simp, retireOk_of_not_broken _ _ _ hk3⟩
        have hb3' := hb3
        rw [transition3_local crypto codec tr ctx0 q id c l hb] at hb3'
        obtain ⟨hdd, hcc, hll⟩ :=
            lockstep3_message_inv codec id _ l d' ctx' cr src lmsg ps hb3'
        subst hll
        rw [hdd, hcc] at hacc
        have he' : EnumeratedNetwork.transitionEvent crypto tr.base =
            .message lmsg (EnumeratedNetwork.signMessages crypto ps src) := by
          rw [hb]; rfl
        rcases vote_nextNodeLocal_recv_cases pcall.second.p crypto
            (codecPC codec) (computePrecommitSend st.nodes) st.extra.second.p
            st.nodes.length st.time (transition3 crypto codec tr ctx0 (some q))
            node.second.p hk3 hnr3 hpc hcs3 with h' | ⟨-, -, cert, hrv⟩
        · rw [h', h0] at hr; simp at hr
        · rw [hrv]
          simp only [Option.get!_some]
          have hc0 : node.second.c.send = none := by
            cases hx : node.second.c.send with
            | none => rfl
            | some _ =>
              have := (hnode0.2.2.2.2.2.1 hret0
                (by show node.second.c.send.isSome; rw [hx]; rfl)).1
              rw [h0] at this; simp at this
          exact commit_send_dest pcall0 crypto codec ctx0 st tr q id c _
            hb hpc hk4 hnr4
            (fun h => hret0 (Or.inr (Or.inr (Or.inl h)))) ⟨hd, hs⟩ hq1 hq3
            lmsg _ he' hacc hto hc0

theorem vote_nextExtra_pstable_true {Private : Type}
    (certx : Private → ValueCertificate → Option ViewValue)
    (stable : Bool) (time delay : Time)
    (ex : AbstractRelayedVote.ExtraState Private)
    (validContext ctxstep perturb : Bool) (send send' : Option ViewValue)
    (delivered' retiring latchbreak leaderHonest : Bool) (certok : Bool)
    (tr : AbstractRelayedVote.ExtraTransition Private)
    (hc : ex.ctxok = true) (hs : ctxstep = true) (hp : ex.pstable = true)
    (hr : retiring = false) (hco : certok = true)
    (hor : (stable = true ∧ validContext = true) ∨ perturb = false) :
    (AbstractRelayedVote.nextExtra certx stable time delay ex validContext
      ctxstep perturb send
      send' delivered' retiring latchbreak leaderHonest certok tr).pstable = true := by
  unfold AbstractRelayedVote.nextExtra
  rcases hor with ⟨h1, h2⟩ | h1
  · simp [hc, hs, hp, hr, hco, h1, h2]
  · simp [hc, hs, hp, hr, hco, h1]

theorem preprepare_nextExtra_deadline_some {Private : Type}
    (ex : _root_.AbstractPreprepare.ExtraState Private)
    (stable : Bool) (time delay : Time) (newsend delivered' : Bool)
    (deadline : Option Time) (interrupt : PreprepareAPI.InterruptQ)
    (retiring leaderRetiring : Bool) (hr : retiring = false)
    (hlr : leaderRetiring = false)
    (hst : stable = true) (hdl : delivered' = false)
    (hex : ex.send.isSome → ex.deadline.isSome)
    (hs : (_root_.AbstractPreprepare.nextExtra ex stable time delay
      newsend delivered'
      deadline interrupt retiring leaderRetiring).send.isSome) :
    (_root_.AbstractPreprepare.nextExtra ex stable
      time delay newsend delivered' deadline
      interrupt retiring leaderRetiring).deadline.isSome := by
  unfold _root_.AbstractPreprepare.nextExtra at hs ⊢
  subst hst hdl hr hlr
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or,
    Bool.not_false, Bool.and_true, Bool.true_and] at hs ⊢
  split_ifs at hs ⊢ with c1 c2 c3
  all_goals first
    | rfl
    | exact absurd hs c3
    | (rename_i hh; exact hh.1)
    | exact c2
    | (exfalso; exact c2 (hex hs))

theorem unanimousPrepare_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hs : Sane st) (hl : LatchStep st tr)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome →
      ∃ q, qy = some q) (h : (computePrepareSend st.nodes).isSome ∧
      UnanimousPrepare st.nodes (computePrepareSend st.nodes).get!) :
    (computePrepareSend (next pcall crypto codec ctx0 st tr qy).nodes).isSome ∧
      UnanimousPrepare (next pcall crypto codec ctx0 st tr qy).nodes
        (computePrepareSend
            (next pcall crypto codec ctx0 st tr qy).nodes).get! := by
  have F := nextNodes_node_facts pcall crypto codec ctx0 st tr qy hs hl hq
  rw [computePrepareSend_next pcall crypto codec ctx0 st tr qy
    (fun i hi hn hs' => (F i ⟨hi, hn⟩).1 hs') h.1]
  refine ⟨h.1, fun i ⟨hi, hs⟩ => ?_⟩
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1] at hi hs ⊢
  rw [nextNodes_length] at hi
  rw [nextNodes_isSome] at hs
  have := h.2 i ⟨hi, hs⟩
  rw [(F i ⟨hi, hs⟩).1 this.1]
  exact this

theorem unanimousPrecommit_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hs : Sane st) (hl : LatchStep st tr)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome →
      ∃ q, qy = some q) (h : (computePrecommitSend st.nodes).isSome ∧
      UnanimousPrecommit st.nodes (computePrecommitSend st.nodes).get!) :
    (computePrecommitSend
        (next pcall crypto codec ctx0 st tr qy).nodes).isSome ∧
      UnanimousPrecommit (next pcall crypto codec ctx0 st tr qy).nodes
        (computePrecommitSend
            (next pcall crypto codec ctx0 st tr qy).nodes).get! := by
  have F := nextNodes_node_facts pcall crypto codec ctx0 st tr qy hs hl hq
  rw [computePrecommitSend_next pcall crypto codec ctx0 st tr qy
    (fun i hi hn hs' => (F i ⟨hi, hn⟩).2.1 hs') h.1]
  refine ⟨h.1, fun i ⟨hi, hs⟩ => ?_⟩
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1] at hi hs ⊢
  rw [nextNodes_length] at hi
  rw [nextNodes_isSome] at hs
  have := h.2 i ⟨hi, hs⟩
  rw [(F i ⟨hi, hs⟩).2.1 this.1]
  exact this

theorem unanimousCommit_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) (hs : Sane st) (hl : LatchStep st tr)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome →
      ∃ q, qy = some q) (h : (computeCommitSend st.nodes).isSome ∧
      UnanimousCommit st.nodes (computeCommitSend st.nodes).get!) :
    (computeCommitSend (next pcall crypto codec ctx0 st tr qy).nodes).isSome ∧
      UnanimousCommit (next pcall crypto codec ctx0 st tr qy).nodes
        (computeCommitSend
            (next pcall crypto codec ctx0 st tr qy).nodes).get! := by
  have F := nextNodes_node_facts pcall crypto codec ctx0 st tr qy hs hl hq
  rw [computeCommitSend_next pcall crypto codec ctx0 st tr qy
    (fun i hi hn hs' => (F i ⟨hi, hn⟩).2.2.1 hs') h.1]
  refine ⟨h.1, fun i ⟨hi, hs⟩ => ?_⟩
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1] at hi hs ⊢
  rw [nextNodes_length] at hi
  rw [nextNodes_isSome] at hs
  have := h.2 i ⟨hi, hs⟩
  rw [(F i ⟨hi, hs⟩).2.2.1 this.1]
  exact this

theorem next_noop_local {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (d : Nat)
    (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l)
    (hd : ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome)) :
    next pcall crypto codec ctx0 st tr none = st := by
  rw [next_local pcall crypto codec ctx0 st tr none d c l hb,
    nextNodes_noop pcall crypto codec ctx0 st tr none (by rw [hb]; exact hd),
    nextExtra_noop pcall crypto codec ctx0 st tr none _ (by simp)]

theorem readyPrepare_of_all_nodes {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (h1 : Invar crypto codec st) (hok : InterpretContextOk st)
    (hstab : InterpretProtocolStableNodes st.extra.second.p.ctxok st.nodes)
    (hC1 : CertAtLeaderPrepare st) (hnr : ¬ SomeRetired st.nodes)
    (hla : LeaderOkA st) (hrv : RecvVproof st)
    (hall : AllPreprepareDelivered st.nodes) :
    ReadyPrepare st.extra.second.pp.params st.nodes := by
  have hs : Sane st := h1
  have hni : NodesInvar st := hs.1
  have hctx : InterpretContextOkNode st := hok.2.2.2.2.1
  have hnret : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
      ¬ RetiredAt st.nodes[i]!.get! := fun i hi hn hr => hnr ⟨i, hi, hn, hr⟩
  rcases allPreprepareDelivered_unanimous crypto codec st h1 hstab hctx hall
      ⟨hla.1, hla.2.1⟩ hC1 hnr with ⟨hps, hu⟩ | hL
  · refine ⟨hps, Or.inl ?_⟩
    have e := Option.some_get! _ hps
    rw [← e]
    refine unanimousSend_pp_of_all st.nodes _ (fun i hi hn => ?_)
    have := hu i ⟨hi, hn⟩
    rw [← this.2]; exact (Option.some_get! _ this.1).symm
  · refine ⟨((hni _ ⟨hL.1, hL.2.1⟩).2.2.2.2.2.2.1 hL.2.2).1,
      Or.inr (leaderHolds_pp_of st hs hL ?_)⟩
    intro j hj hjn
    rw [(hni j ⟨hj, hjn⟩).1]
    by_cases hp : st.nodes[j]!.get!.second.p.recv.isSome
    · exact (hrv j ⟨hj, hjn⟩).1 hok.2.2.1 hp
    by_cases hc : st.nodes[j]!.get!.second.c.recv.isSome
    · rw [(hctx j ⟨hj, hjn⟩).2.2.2.2.2.2.2.1]; exact (hrv j ⟨hj, hjn⟩).2 hok.2.2.2.1 hc
    have hpp := (hstab j ⟨hj, hjn⟩).1 (by simpa using hp) (by simpa using hc)
      (hall j ⟨hj, hjn⟩)
    rw [← (hni j ⟨hj, hjn⟩).1]
    exact (hni j ⟨hj, hjn⟩).2.1 (hnret j hj hjn) (by rw [hpp]; rfl)

def VoteDeadlineReadyNext {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) : Prop :=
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
  ∀ d c l q, tr.base = .local_ d c l →
  d < st.nodes.length ∧ st.nodes[d]!.isSome → qy = some q →
  Sane st → LatchStep st tr → ¬ RetiringStep st tr → LeaderOkA st →
  st.extra.second.pp.ctxok = true → st.extra.second.p.ctxok = true →
  st.extra.second.c.ctxok = true →
  AbstractRelayedVote.ContextStepOk (pNodeAt st tr)
    (transition2 crypto codec tr ctx0 (some q)) →
  AbstractRelayedVote.ContextStepOk (pcNodeAt st tr)
    (transition3 crypto codec tr ctx0 (some q)) →
  AbstractRelayedVote.ContextStepOk (cNodeAt st tr)
    (transition4 crypto codec tr ctx0 (some q)) →
  st'.extra.second.pp.pstable = true → st'.extra.second.p.pstable = true →
  st'.extra.second.c.pstable = true →
  InterpretProtocolStableLive st → ¬ SomeRetired st'.nodes → LeaderOkA st' →
  (ReadyPrepare st'.extra.second.pp.params st'.nodes ∧
    ¬ AllPrepareDelivered st'.nodes → st'.extra.second.pp.deadline.isSome) ∧
  (ReadyPrecommit st'.extra.second.p.params st'.nodes ∧
    ¬ AllPrecommitDelivered st'.nodes → st'.extra.second.p.deadline.isSome) ∧
  (ReadyCommit st'.extra.second.c.params st'.nodes ∧
    ¬ AllCommitDelivered st'.nodes → st'.extra.second.c.deadline.isSome)

def RecvKeptNext {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) : Prop :=
  ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
    (st.nodes[i]!.get!.first.recv.isSome →
      (next pcall crypto codec ctx0 st tr qy).nodes[i]!.get!.first.recv.isSome) ∧
    (st.nodes[i]!.get!.second.pp.recv.isSome →
      (next pcall crypto codec ctx0 st tr qy).nodes[i]!.get!.second.pp.recv.isSome) ∧
    (st.nodes[i]!.get!.second.p.recv.isSome →
      (next pcall crypto codec ctx0 st tr qy).nodes[i]!.get!.second.p.recv.isSome) ∧
    (st.nodes[i]!.get!.second.c.recv.isSome →
      (next pcall crypto codec ctx0 st tr qy).nodes[i]!.get!.second.c.recv.isSome)

def RecvVproofNext {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) : Prop :=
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
  RecvVproof st →
  st.extra.second.p.ctxok = true → st.extra.second.c.ctxok = true →
  (∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
    st.nodes[d]!.isSome → ∃ q, qy = some q) →
  RecvVproof (next pcall crypto codec ctx0 st tr qy)

theorem recvVproofNext_holds {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) : RecvVproofNext pcall0 crypto codec st tr qy :=
  fun hrv hp hc hq => recvVproof_next _ crypto codec _ st tr qy hrv hp hc hq

def RecvKeptStep {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) : Prop :=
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
  let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
    interpretNode st
  Invar crypto codec st → InterpretContextOk st → LatchStep st tr →
  (∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
    st.nodes[d]!.isSome → ∃ q, qy = some q) →
  (∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
    st.nodes[d]!.isSome → ¬ RetiringStep st tr) →
  ProofBuilder.QueryValidity crypto codec (AbstractProtocol2Sum.QueryOk
      (spec1.Qyp crypto (codecPP codec) pcall0.first)
      (AbstractProtocol3.QueryOk
        (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
        (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
        (spec4.Qyp crypto (codecC codec) pcall0.second.c))) st tr.base qy →
  (∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
    st.nodes[d]!.isSome →
    AbstractHotStuffRound.ValidContextExtra ast.extra c.unseal_ ∧
    AbstractHotStuffRound.ValidContextNodes ast.nodes c.unseal_) →
  RecvKeptNext pcall crypto codec ctx0 st tr qy

def ReadyNext {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) : Prop :=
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
  Invar crypto codec st → LatchStep st tr →
  (∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
    st.nodes[d]!.isSome → ∃ q, qy = some q) →
  (∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
    st.nodes[d]!.isSome → ¬ RetiringStep st tr) →
  RecvKeptNext pcall crypto codec ctx0 st tr qy →
  ¬ SomeRetired st'.nodes →
  (ReadyPrepare st.extra.second.pp.params st.nodes →
    ReadyPrepare st'.extra.second.pp.params st'.nodes) ∧
  (ReadyPrecommit st.extra.second.p.params st.nodes →
    ReadyPrecommit st'.extra.second.p.params st'.nodes) ∧
  (ReadyCommit st.extra.second.c.params st.nodes →
    ReadyCommit st'.extra.second.c.params st'.nodes)

def ChildrenCertAtLeader {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4)
    (nodes : List (Option Node)) : Prop :=
  AbstractRelayedVote.CertAtLeader st.extra.second.pp.params
    (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes)) ∧
  AbstractRelayedVote.CertAtLeader st.extra.second.p.params
    (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes)) ∧
  AbstractRelayedVote.CertAtLeader st.extra.second.c.params
    (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes))

theorem notRetiringStep_of_match {P1 P2 P3 P4 Nonce : Type}
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (h : match tr.base with
      | .local_ dest ctx _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome →
          ¬ ctx.retire () = true
      | .global _ => True) :
    ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ¬ RetiringStep st tr := by
  intro d c l hb hd hr
  unfold RetiringStep at hr; rw [hb] at hr h
  exact h hd hr.1

def ChildrenCertNext {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) : Prop :=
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
  ∀ d c l q, tr.base = .local_ d c l →
  d < st.nodes.length ∧ st.nodes[d]!.isSome → qy = some q →
  Sane st → LatchStep st tr → ¬ RetiringStep st tr → LeaderOkA st →
  st.extra.second.pp.ctxok = true → st.extra.second.p.ctxok = true →
  st.extra.second.c.ctxok = true →
  AbstractRelayedVote.ContextStepOk (pNodeAt st tr)
    (transition2 crypto codec tr ctx0 (some q)) →
  AbstractRelayedVote.ContextStepOk (pcNodeAt st tr)
    (transition3 crypto codec tr ctx0 (some q)) →
  AbstractRelayedVote.ContextStepOk (cNodeAt st tr)
    (transition4 crypto codec tr ctx0 (some q)) →
  CertAtLeaderPrepare st → CertAtLeaderPrecommit st → CertAtLeaderCommit st →
  ProofBuilder.QueryValidity crypto codec
    (AbstractProtocol2Sum.QueryOk
      (spec1.Qyp crypto (codecPP codec) pcall0.first)
      (AbstractProtocol3.QueryOk
        (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
        (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
        (spec4.Qyp crypto (codecC codec) pcall0.second.c))) st tr.base qy →
  st.extra.second.pp.pstable = true → st.extra.second.p.pstable = true →
  st.extra.second.c.pstable = true →
  ChildrenCertAtLeader st st'.nodes

def FreshSendNotReady {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) : Prop :=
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
  Invar crypto codec st → LatchStep st tr →
  ProofBuilder.QueryValidity crypto codec
    (AbstractProtocol2Sum.QueryOk
      (spec1.Qyp crypto (codecPP codec) pcall0.first)
      (AbstractProtocol3.QueryOk
        (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
        (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
        (spec4.Qyp crypto (codecC codec) pcall0.second.c))) st tr.base qy →
  InterpretContextOkNode st' →
  st.extra.first.send = none → LeaderOkA st →
  ¬ ReadyPrepare st'.extra.second.pp.params st'.nodes ∧
  ¬ ReadyPrecommit st'.extra.second.p.params st'.nodes ∧
  ¬ ReadyCommit st'.extra.second.c.params st'.nodes

def RoundStepHyps {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) : Prop :=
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
  VoteDeadlineReadyNext pcall0 crypto codec st tr qy ∧
  ReadyNext pcall0 crypto codec st tr qy ∧
  ChildrenCertNext pcall0 crypto codec st tr qy ∧
  FreshSendNotReady pcall0 crypto codec st tr qy ∧
  RecvKeptStep pcall0 crypto codec st tr qy
theorem protocolStable_monotonic {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (h1 : Invar crypto codec st) (hlatch : LatchStep st tr) (h2 :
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

    (h3 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h4 : EngagedAt (postNodes pcall0 crypto codec st tr qy) tr →
      match tr.base with
      | .local_ d ctx _ => ¬ ctx.stopped () ∨
          st.nodes[d]!.get!.second.c.recv.isSome
      | .global _ => True)
    (h5 : st.stable)
    (h6 : InterpretContextOk st)
    (h7 : InterpretProtocolStable st)
    (hmv : EngagedAt (postNodes pcall0 crypto codec st tr qy) tr →
      match tr.base, qy with
      | .local_ d ctx _, some q => st.nodes[d]!.get!.second.pp.send.isNone →
        st.nodes[d]!.get!.second.p.recv.isNone →
        st.nodes[d]!.get!.second.c.recv.isNone → ∀ s,
        q.first.nowSendableMessage ctx.unseal_ () = some s →
          ctx.mayVote s.2.2 = true
      | _, _ => True)
    (hret : match tr.base with
      | .local_ dest ctx l =>
        ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome ∧
          ctx.retire () = true ∧
          (match l with | .timeout t => t ≤ st.time | _ => True))
      | .global _ => True)

    (h8 :
      let refn := @interpretNode M1 M2 M3 M4 P1 P2 P3 P4
      let refst := @interpretExtraState M1 M2 M3 M4 P1 P2 P3 P4
      let ast := ProofBuilder.semiInterpretStateExtra codec refst refn st
      match tr.base with
      | .local_ dest ctx _ =>
        (dest < st.nodes.length ∧ st.nodes[dest]!.isSome →
          AbstractHotStuffRound.ValidContextExtra ast.extra ctx.unseal_ ∧
          AbstractHotStuffRound.ValidContextNodes ast.nodes ctx.unseal_)
      | .global _ => True)
    (hsd : RoundStepHyps pcall0 crypto codec st tr qy) :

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
    InterpretProtocolStable st' := by
  intro pcall spec1 spec2 spec3 spec4 ctx0 st'
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h3; exact h3.elim
  have hto0 : EngagedAt (postNodes pcall0 crypto codec st tr qy) tr →
      ¬ c.stopped () ∨ st.nodes[d]!.get!.second.c.recv.isSome := by
    have := h4; rw [hb] at this; exact this
  by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
  swap
  · have hq :=
        (queryValidity_local crypto codec _ st tr.base qy d c l hb h2).2 hd
    subst hq
    have hst : st' = st :=
        next_noop_local pcall crypto codec ctx0 st tr d c l hb hd
    rw [hst]; exact h7
  have h8' : AbstractHotStuffRound.ValidContextExtra
      (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st).extra c.unseal_ ∧
      AbstractHotStuffRound.ValidContextNodes
        (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
            interpretNode st).nodes
        c.unseal_ := by
    have := h8; simp only [hb] at this; exact this hd
  obtain ⟨q, hq, hq1, hq2, hq3, hq4⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h2 hb hd
  subst hq
  have hs : Sane st := h1
  have hqs := queryValidity_some crypto codec _ st tr.base (some q) h2
  have hnrs : ¬ RetiringStep st tr := by
    intro h; unfold RetiringStep
        at h; rw [hb] at h hret; exact hret ⟨hd.1, hd.2, h⟩
  have SD :=
      sends_durable_core pcall crypto codec ctx0 st tr (some q) hs hlatch hqs
  by_cases hsr : SomeRetired st.nodes
  · exact Or.inl (SD.2.2.2.2.2.2.2.1 hsr)
  have hnr' : ¬ SomeRetired st'.nodes :=
      fun h => hsr ((SD.2.2.2.2.2.2.2.2 hnrs).1 h)
  have hlen' : st'.nodes.length = st.nodes.length := SD.1
  have hP : st'.extra.first.params = st.extra.first.params :=
    (leader_next pcall crypto codec ctx0 st tr (some q)).1
  have hL : leader st' = leader st := by unfold leader; rw [hlen', hP]
  by_cases hla' : LeaderOkA st'
  swap
  · exact Or.inr (Or.inl hla')
  have hla : LeaderOkA st := by
    obtain ⟨a, b, -⟩ := hla'
    rw [hL, hlen'] at a
    rw [hL] at b
    have b' : st.nodes[leader st]!.isSome := by rw [← SD.2.1 _ a]; exact b
    exact ⟨a, b', fun hr => hsr ⟨_, a, b', hr⟩⟩
  have h7l : InterpretProtocolStableLive st :=
    (h7.resolve_left hsr).resolve_left (not_not.2 hla)
  refine Or.inr (Or.inr ?_)
  have hpctx : st.extra.second.pp.ctxok := h1.2.2.2.2.1
  have hnr1 : ¬ _root_.AbstractPreprepare.Retiring st.time
      (transition1 crypto codec tr ctx0 (some q)) := fun h =>
      hnrs ((transition1_retiring crypto codec tr ctx0 q d c l st hb).1 h)
  have hnr2 : ¬ AbstractRelayedVote.Retiring st.time
      (transition2 crypto codec tr ctx0 (some q)) := fun h =>
      hnrs ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h)
  have hnr3 : ¬ AbstractRelayedVote.Retiring st.time
      (transition3 crypto codec tr ctx0 (some q)) := fun h =>
      hnrs ((transition3_retiring crypto codec tr ctx0 q d c l st hb).1 h)
  have hnr4 : ¬ AbstractRelayedVote.Retiring st.time
      (transition4 crypto codec tr ctx0 (some q)) := fun h =>
      hnrs ((transition4_retiring crypto codec tr ctx0 q d c l st hb).1 h)
  have hinv' : Invar crypto codec st' :=
    reachable_invar_next pcall0 crypto cparams codec st tr _ h1 hlatch h2
  have hok' : InterpretContextOk st' :=
    reachable_context_ok_next_aux pcall0 crypto cparams codec st tr _
      h1 hlatch h6 h2 (by rw [hb]; exact fun _ => h8')
  obtain ⟨hvpp, hvp, hvpc⟩ :=
    concrete_validContext pcall0 crypto cparams codec st tr q
    (EnumeratedNetwork.transitionEvent crypto tr.base) (by rw [hb]; trivial)
      (by rw [hb]; exact h8') h1
  simp only [hb] at hvpp hvp hvpc
  have hvc := valid_prepare_commitContext pcall0 crypto cparams codec st tr q
    (EnumeratedNetwork.transitionEvent crypto tr.base) (by rw [hb]; trivial) h1
      h6.2.2.2.2.1 hlatch (by rw [hb]; exact hvpc)
  simp only [hb] at hvc
  have hcs := vote_contextStepOk_local pcall0 crypto cparams codec st tr q d c l
      hpctx hlatch h2 hb
  have hcs2 := hcs.1
  have hcs3 := hcs.2.1 hvp
  have hcs4 := hcs.2.2 h6.2.2.1 hvpc
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr (some q) :=
      hN
  have hEx := nextExtra_local pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
  rw [← hE] at hEx
  replace hEx : st'.extra = _ := hEx
  have hnodes' : InterpretProtocolStableNodes st'.extra.second.p.ctxok
      st'.nodes :=
    protocolStable_nodes_next pcall0 crypto cparams codec st tr _ h1 h2
      (by rw [hb]; exact hto0) hmv (by simp only [hb]; exact ⟨hcs3, hcs4⟩)
      h7l.2.2.2.2.1 h6 hlatch hsr hnrs
  obtain ⟨hVD, hRP, hCN, -, hRKs⟩ := hsd
  have hRV := recvVproofNext_holds pcall0 crypto codec st tr _
    (recvVproof_of_ok st h6) h6.2.2.1 h6.2.2.2.1 (fun _ _ _ _ _ => ⟨q, rfl⟩)
  have hRK := hRKs h1 h6 hlatch (fun _ _ _ _ _ => ⟨q, rfl⟩)
    (fun _ _ _ _ _ => hnrs) h2
    (fun _ _ _ hb' hd' => by have h8' := h8; rw [hb'] at h8'; exact h8' hd')
  have hCS2 : AbstractRelayedVote.ContextStepOk (pNodeAt st tr)
      (transition2 crypto codec tr ctx0 (some q)) := by
    exact hcs2
  have hCS3 : AbstractRelayedVote.ContextStepOk (pcNodeAt st tr)
      (transition3 crypto codec tr ctx0 (some q)) := by
    exact hcs3
  have hCS4 : AbstractRelayedVote.ContextStepOk (cNodeAt st tr)
      (transition4 crypto codec tr ctx0 (some q)) := by
    exact hcs4
  have hCA : ChildrenCertAtLeader st st'.nodes :=
    hCN d c l q hb hd rfl hs hlatch hnrs hla hpctx h6.2.2.1 h6.2.2.2.1
      hCS2 hCS3 hCS4 h7l.2.2.2.2.2.2.2.2.1 h7l.2.2.2.2.2.2.2.2.2.1
      h7l.2.2.2.2.2.2.2.2.2.2 h2 h7l.2.1 h7l.2.2.1 h7l.2.2.2.1
  have hpP : st'.extra.second.pp.pstable = true := by
    rw [hEx]
    exact vote_nextExtra_pstable_true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpctx
      (decide_eq_true hcs2) h7l.2.1 (decide_eq_false hnr2)
      (decide_eq_true (by rw [← hN]; exact hCA.1))
      (Or.inl ⟨h5, decide_eq_true (fun _ => hvp)⟩)
  have hpcP : st'.extra.second.p.pstable = true := by
    rw [hEx]
    exact vote_nextExtra_pstable_true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h6.2.2.1
      (decide_eq_true hcs3) h7l.2.2.1 (decide_eq_false hnr3)
      (decide_eq_true (by rw [← hN]; exact hCA.2.1))
      (Or.inl ⟨h5, decide_eq_true (fun _ => hvpc)⟩)
  have hcP : st'.extra.second.c.pstable = true := by
    rw [hEx]
    exact vote_nextExtra_pstable_true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h6.2.2.2.1
      (decide_eq_true hcs4) h7l.2.2.2.1 (decide_eq_false hnr4)
      (decide_eq_true (by rw [← hN]; exact hCA.2.2))
      (Or.inl ⟨h5, decide_eq_true (fun _ => hvc)⟩)
  have hsane' : Sane st' := hinv'
  have hL' : leader st' < st'.nodes.length ∧ st'.nodes[leader st']!.isSome :=
    ⟨hla'.1, hla'.2.1⟩
  have hC1' : CertAtLeaderPrepare st' :=
    certAtLeaderPrepare_of_stable st' hsane' hL'
      (fun _ => by
        show AbstractRelayedVote.CertAtLeader st'.extra.second.pp.params
          (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 st'.nodes))
        rw [hEx]; exact hCA.1) hpP
  have hC2' : CertAtLeaderPrecommit st' :=
    certAtLeaderPrecommit_of_stable st' hsane' hL'
      (fun _ => by
        show AbstractRelayedVote.CertAtLeader st'.extra.second.p.params
          (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 st'.nodes))
        rw [hEx]; exact hCA.2.1) hpcP
  have hC3' : CertAtLeaderCommit st' :=
    certAtLeaderCommit_of_stable st' hsane' hL'
      (fun _ => by
        show AbstractRelayedVote.CertAtLeader st'.extra.second.c.params
          (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st'.nodes))
        rw [hEx]; exact hCA.2.2) hcP
  obtain ⟨hL1, hL2, hL3⟩ := hVD d c l q hb hd rfl hs hlatch hnrs hla hpctx h6.2.2.1
    h6.2.2.2.1 hCS2 hCS3 hCS4 hpP hpcP hcP h7l hnr' hla'
  refine ⟨?_, hpP, hpcP, hcP, hnodes', hL1, hL2, hL3, hC1', hC2', hC3'⟩
  rintro ⟨hs', hnu'⟩
  have hnu : ¬ ReadyPrepare st.extra.second.pp.params st.nodes :=
    fun h => hnu' ((hRP h1 hlatch (fun _ _ _ _ _ => ⟨q, rfl⟩) (fun _ _ _ _ _ => hnrs) hRK hnr').1 h)
  have hdl : decide (AllPreprepareDelivered
      (nextNodes crypto codec ctx0 pcall st tr (some q))) = false := by
    apply decide_eq_false
    intro hall
    rw [← hN] at hall
    exact hnu' (readyPrepare_of_all_nodes crypto codec st' hinv' hok' hnodes'
      hC1' hnr' hla' hRV hall)
  rw [hEx] at hs' ⊢
  exact preprepare_nextExtra_deadline_some _ _ _ _ _ _ _ _ _ _
    (decide_eq_false hnr1) (decide_eq_false (fun h => hnr1 h.1)) h5 hdl
    (fun hs0 => h7l.1 ⟨hs0, hnu⟩) hs'

theorem interpretNodes_valid {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (i : Nat) :
    (i < (ProofBuilder.semiInterpretNodes interpretNode codec st).length ∧
      (ProofBuilder.semiInterpretNodes interpretNode codec st)[i]!.isSome) ↔
    (i < st.nodes.length ∧ st.nodes[i]!.isSome) := by
  rw [ProofBuilder.semiInterpretNodes_spec, getElem!_interpretNodes,
      Option.isSome_map]

section NoPerturb
variable {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)

theorem prepare_send_pp_send {Message : Type} (codec : Codec.Bytes Message)
    (st : State P1 P2 P3 P4) (h1 : Invar crypto codec st) (hlok : LeaderOkC st)
    (h : (computePrepareSend st.nodes).isSome) :
    st.extra.first.send.isSome := by
  obtain ⟨k, hk, hkn, hks⟩ := computePrepareSend_isSome_node st.nodes h
  have hps : st.nodes[k]!.get!.second.pp.send.isSome := by rw [hks]; exact h
  have o := h1.1 k ⟨hk, hkn⟩
  exact o.2.2.2.2.2.2.2.2.2.2.1 ⟨hps, hlok⟩

theorem pp_now_sendable_none
    (hq1 : _root_.AbstractPreprepare.QueryValidHelper (codecPP codec)
        (pcall0.first (codecPP codec)) (AbstractProtocol2Sum.state1 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first)
            (hlok : LeaderOkC st)
    (hcase :
      (∀ msg sigs, EnumeratedNetwork.transitionEvent crypto tr.base ≠
          .message msg sigs) ∨
      st.extra.first.send = none) :
    q.first.nowSendableMessage c.unseal_ () = none := by
  cases hx : q.first.nowSendableMessage c.unseal_ () with
  | none => rfl
  | some _ =>
    exfalso
    have hacc := ((AbstractPreprepare.nowSendable_old (hq1.1 c.unseal_)).1.mp
        (by simp [hx])).2.2
    rw [leaderok_state1] at hacc
    revert hacc hcase
    generalize EnumeratedNetwork.transitionEvent crypto tr.base = evt
    intro hcase hacc
    cases evt with
    | message msg sigs =>
      have := (hacc.2.2.2.2.2 (decide_eq_true hlok)).1
      rcases hcase with h | h
      · exact h msg sigs rfl
      · simp [AbstractProtocol2Sum.state1, h] at this
    | _ => exact hacc

theorem p_now_sendable_none (hpc : st.extra.second.pp.ctxok)
    (hpr : ¬ st.nodes[d]!.get!.second.pp.retired = true)
    (hq2 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.pp (codecP codec)) (codecP codec)
        (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.pp) (hcase :
      (∀ msg sigs, EnumeratedNetwork.transitionEvent crypto tr.base ≠
          .message msg sigs) ∨
      computePrepareSend st.nodes = none) :
    q.second.pp.nowSendableMessage (HotStuffRoundAPI.checkViewProof c.unseal_) =
      none := by
  cases hx : q.second.pp.nowSendableMessage
      (HotStuffRoundAPI.checkViewProof c.unseal_) with
  | none => rfl
  | some _ =>
    exfalso
    have hacc := (((AbstractRelayedVote.nowSendableMessageOkAt_old.1
      (qv2_send pcall0 codec st d _ q hq2 hpc hpr
      (HotStuffRoundAPI.checkViewProof c.unseal_)))).1.mp
      (by simp [hx])).2.2
    revert hacc hcase
    generalize EnumeratedNetwork.transitionEvent crypto tr.base = evt
    intro hcase hacc
    cases evt with
    | message msg sigs =>
      have := hacc.elim (·.1) (·.1)
      simp only [AbstractProtocol3.state1, AbstractProtocol2Sum.state2,
        computeSend_nodes2] at this
      rcases hcase with h | h
      · exact h msg sigs rfl
      · rw [h] at this; simp at this
    | _ => exact hacc

theorem pc_now_sendable_none (hpc : st.extra.second.p.ctxok)
    (hpr : ¬ st.nodes[d]!.get!.second.p.retired = true)
    (hq3 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.p (codecPC codec)) (codecPC codec)
        (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.p) (hcase :
      (∀ msg sigs, EnumeratedNetwork.transitionEvent crypto tr.base ≠
          .message msg sigs) ∨
      computePrecommitSend st.nodes = none) :
    q.second.p.nowSendableMessage (HotStuffRoundAPI.checkViewProof c.unseal_) =
      none := by
  cases hx : q.second.p.nowSendableMessage
      (HotStuffRoundAPI.checkViewProof c.unseal_) with
  | none => rfl
  | some _ =>
    exfalso
    have hacc := (((AbstractRelayedVote.nowSendableMessageOkAt_old.1
      (qv3_send pcall0 codec st d _ q hq3 hpc hpr
      (HotStuffRoundAPI.checkViewProof c.unseal_)))).1.mp
      (by simp [hx])).2.2
    revert hacc hcase
    generalize EnumeratedNetwork.transitionEvent crypto tr.base = evt
    intro hcase hacc
    cases evt with
    | message msg sigs =>
      have := hacc.elim (·.1) (·.1)
      simp only [AbstractProtocol3.state2, AbstractProtocol2Sum.state2,
        computeSend_nodes3] at this
      rcases hcase with h | h
      · exact h msg sigs rfl
      · rw [h] at this; simp at this
    | _ => exact hacc

theorem prepareInterruptHelper_not_send (evt : Event)
    (hpp : q.first.nowSendableMessage c.unseal_ () = none)
    (v : ViewValue) (pf : ViewProof) :
    HotStuffRoundImplementation.prepareInterruptHelper q c evt ≠
      .send v pf := by
  intro h
  have := (prepareInterruptHelper_send q c evt v pf h).1
  rw [hpp] at this; simp at this

theorem precommitInterruptHelper_not_send (evt : Event)
    (hp : q.second.pp.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_) = none)
    (v : ViewValue) (pf : ViewProof) :
    HotStuffRoundImplementation.precommitInterruptHelper q c evt ≠
      .send v pf := by
  intro h
  have := (precommitInterruptHelper_send q c evt v pf h).1
  rw [hp] at this; simp at this

theorem commitInterruptHelper_not_send (evt : Event)
    (hp : q.second.p.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_) = none)
    (v : ViewValue) (pf : ViewProof) :
    HotStuffRoundImplementation.commitInterruptHelper q c evt ≠ .send v pf := by
  intro h
  have := (commitInterruptHelper_send q c evt v pf h).1
  rw [hp] at this; simp at this

theorem lockstep_message_eq {l l1 : EnumeratedNetwork.LocalTransition Nonce}
    {cr : Time} {src : NodeID} {msg : EnumeratedNetwork.Message}
    {ps : List (EnumeratedNetwork.Message × Nonce)}
        (hl1 : l1 = l ∨ l1 = .interrupt)
    (hl2 : EnumeratedNetwork.LocalTransition.message cr src msg ps = l1 ∨
      EnumeratedNetwork.LocalTransition.message cr src msg ps = .interrupt) :
    l = .message cr src msg ps := by
  rcases hl2 with h2 | h2
  · subst h2
    rcases hl1 with h1 | h1
    · exact h1.symm
    · cases h1
  · cases h2

theorem honest_children_at {nodes' : List (Option Node)} {d : Nat} {x : Node}
    (hlen : d < nodes'.length) (hx : nodes'[d]! = some x) :
    HonestNode (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes')) d
      x.second.pp ∧
    HonestNode (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes')) d
      x.second.p ∧
    HonestNode (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes')) d
      x.second.c := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [honestNode_iff_get!]
  · refine ⟨by rw [← AbstractProtocol3.nodes1_spec,
      ← AbstractProtocol2Sum.nodes2_spec]; exact hlen, ?_, ?_⟩ <;>
      rw [getElem!_nodes1, getElem!_sumNodes2, hx] <;> rfl
  · refine ⟨by rw [← AbstractProtocol3.nodes2_spec,
      ← AbstractProtocol2Sum.nodes2_spec]; exact hlen, ?_, ?_⟩ <;>
      rw [getElem!_nodes2, getElem!_sumNodes2, hx] <;> rfl
  · refine ⟨by rw [← AbstractProtocol3.nodes3_spec,
      ← AbstractProtocol2Sum.nodes2_spec]; exact hlen, ?_, ?_⟩ <;>
      rw [getElem!_nodes3, getElem!_sumNodes2, hx] <;> rfl

theorem not_perturb_prepare_dest {nodes' : List (Option Node)} (hb : tr.base = .local_ d c l)
    (hpp : q.first.nowSendableMessage c.unseal_ () = none)
    (hsrc : ∀ cr src msg ps, l = .message cr src msg ps →
      src < st.nodes.length →
      st.nodes[src]!.isSome → st.nodes[src]!.get!.second.pp.send = none ∧
        st.nodes[src]!.get!.second.pp.recv = none)
    (hnl : ∀ cr src msg ps, l = .message cr src msg ps →
      d = AbstractRelayedVote.leaderOf st.extra.second.pp.params
        st.nodes.length →
      d < nodes'.length ∧ ∃ x : Node, nodes'[d]! = some x ∧
        x.second.pp.recv = none) :
    ¬ PerturbPrepareProtocolStable st nodes'
      (transition2 crypto codec tr ctx0 (some q)) := by
  have hne := prepareInterruptHelper_not_send q c
      (EnumeratedNetwork.transitionEvent crypto tr.base) hpp
  unfold PerturbPrepareProtocolStable
  rw [transition2_local crypto codec tr ctx0 q d c l hb]
  generalize EnumeratedNetwork.transitionEvent crypto tr.base = evt at hne ⊢
  have hint : ¬ (match
      (HotStuffRoundImplementation.context codec evt q c).second.pp.interrupt
      () with
      | .send .. => True | _ => False) := by
    show ¬ (match HotStuffRoundImplementation.prepareInterruptHelper q c
        evt with
      | .send .. => True | _ => False)
    split
    · exact fun _ => hne _ _ (by assumption)
    · exact id
  obtain ⟨l1, h1, hl1⟩ := sumLockstep2_local codec d
    (HotStuffRoundImplementation.context codec evt q c) l
  obtain ⟨l2, h2, hl2⟩ := lockstep1_local (AbstractProtocol2Sum.codec2 codec) d
    (HotStuffRoundImplementation.context codec evt q c).second l1
  rw [h1, h2]
  rintro ⟨-, -, h | ⟨-, h⟩ | ⟨hm, h⟩⟩
  · cases l2 with
    | message cr src msg ps =>
      have hl := lockstep_message_eq hl1 hl2
      obtain ⟨hs, hn, hp⟩ := h
      obtain ⟨e1, e2⟩ := hsrc cr src msg ps hl hs hn
      rw [e1, e2] at hp; simp at hp
    | _ => exact h
  · exact hint h
  · cases l2 with
    | message cr src msg ps =>
      obtain ⟨hdl, hall⟩ := h
      obtain ⟨hlen, x, hx, hr⟩ :=
        hnl cr src msg ps (lockstep_message_eq hl1 hl2) hdl
      have hh := hall _ (honest_children_at hlen hx).1
      rw [hr] at hh; cases hh
    | _ => exact hm

theorem not_perturb_precommit_dest {nodes' : List (Option Node)} (hb : tr.base = .local_ d c l)
    (hp : q.second.pp.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_) = none)
    (hsrc : ∀ cr src msg ps, l = .message cr src msg ps →
      src < st.nodes.length →
      st.nodes[src]!.isSome → st.nodes[src]!.get!.second.p.send = none ∧
        st.nodes[src]!.get!.second.p.recv = none)
    (hnl : ∀ cr src msg ps, l = .message cr src msg ps →
      d = AbstractRelayedVote.leaderOf st.extra.second.p.params
        st.nodes.length →
      d < nodes'.length ∧ ∃ x : Node, nodes'[d]! = some x ∧
        x.second.p.recv = none) :
    ¬ PerturbPrecommitProtocolStable st nodes'
      (transition3 crypto codec tr ctx0 (some q)) := by
  have hne := precommitInterruptHelper_not_send q c
      (EnumeratedNetwork.transitionEvent crypto tr.base) hp
  unfold PerturbPrecommitProtocolStable
  rw [transition3_local crypto codec tr ctx0 q d c l hb]
  generalize EnumeratedNetwork.transitionEvent crypto tr.base = evt at hne ⊢
  have hint : ¬ (match
      (HotStuffRoundImplementation.context codec evt q c).second.p.interrupt
      () with
      | .send .. => True | _ => False) := by
    show ¬ (match HotStuffRoundImplementation.precommitInterruptHelper q c
        evt with
      | .send .. => True | _ => False)
    split
    · exact fun _ => hne _ _ (by assumption)
    · exact id
  obtain ⟨l1, h1, hl1⟩ := sumLockstep2_local codec d
    (HotStuffRoundImplementation.context codec evt q c) l
  obtain ⟨l2, h2, hl2⟩ := lockstep2_local (AbstractProtocol2Sum.codec2 codec) d
    (HotStuffRoundImplementation.context codec evt q c).second l1
  rw [h1, h2]
  rintro ⟨-, -, h | ⟨-, h⟩ | ⟨hm, h⟩⟩
  · cases l2 with
    | message cr src msg ps =>
      have hl := lockstep_message_eq hl1 hl2
      obtain ⟨hs, hn, hp⟩ := h
      obtain ⟨e1, e2⟩ := hsrc cr src msg ps hl hs hn
      rw [e1, e2] at hp; simp at hp
    | _ => exact h
  · exact hint h
  · cases l2 with
    | message cr src msg ps =>
      obtain ⟨hdl, hall⟩ := h
      obtain ⟨hlen, x, hx, hr⟩ :=
        hnl cr src msg ps (lockstep_message_eq hl1 hl2) hdl
      have hh := hall _ (honest_children_at hlen hx).2.1
      rw [hr] at hh; cases hh
    | _ => exact hm

theorem not_perturb_commit_dest {nodes' : List (Option Node)} (hb : tr.base = .local_ d c l)
    (hp : q.second.p.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_) = none)
    (hsrc : ∀ cr src msg ps, l = .message cr src msg ps →
      src < st.nodes.length →
      st.nodes[src]!.isSome → st.nodes[src]!.get!.second.c.send = none ∧
        st.nodes[src]!.get!.second.c.recv = none)
    (hnl : ∀ cr src msg ps, l = .message cr src msg ps →
      d = AbstractRelayedVote.leaderOf st.extra.second.c.params
        st.nodes.length →
      d < nodes'.length ∧ ∃ x : Node, nodes'[d]! = some x ∧
        x.second.c.recv = none) :
    ¬ PerturbCommitProtocolStable st nodes'
      (transition4 crypto codec tr ctx0 (some q)) := by
  have hne := commitInterruptHelper_not_send q c
      (EnumeratedNetwork.transitionEvent crypto tr.base) hp
  unfold PerturbCommitProtocolStable
  rw [transition4_local crypto codec tr ctx0 q d c l hb]
  generalize EnumeratedNetwork.transitionEvent crypto tr.base = evt at hne ⊢
  have hint : ¬ (match
      (HotStuffRoundImplementation.context codec evt q c).second.c.interrupt
      () with
      | .send .. => True | _ => False) := by
    show ¬ (match HotStuffRoundImplementation.commitInterruptHelper q c evt with
      | .send .. => True | _ => False)
    split
    · exact fun _ => hne _ _ (by assumption)
    · exact id
  obtain ⟨l1, h1, hl1⟩ := sumLockstep2_local codec d
    (HotStuffRoundImplementation.context codec evt q c) l
  obtain ⟨l2, h2, hl2⟩ := lockstep3_local (AbstractProtocol2Sum.codec2 codec) d
    (HotStuffRoundImplementation.context codec evt q c).second l1
  rw [h1, h2]
  rintro ⟨-, -, h | ⟨-, h⟩ | ⟨hm, h⟩⟩
  · cases l2 with
    | message cr src msg ps =>
      have hl := lockstep_message_eq hl1 hl2
      obtain ⟨hs, hn, hp⟩ := h
      obtain ⟨e1, e2⟩ := hsrc cr src msg ps hl hs hn
      rw [e1, e2] at hp; simp at hp
    | _ => exact h
  · exact hint h
  · cases l2 with
    | message cr src msg ps =>
      obtain ⟨hdl, hall⟩ := h
      obtain ⟨hlen, x, hx, hr⟩ :=
        hnl cr src msg ps (lockstep_message_eq hl1 hl2) hdl
      have hh := hall _ (honest_children_at hlen hx).2.2
      rw [hr] at hh; cases hh
    | _ => exact hm

theorem not_interruptTransitionOk_dest (leader : NodeID) (leaderok : Bool)
    (ex : _root_.AbstractPreprepare.ExtraState P1)
    (hb : tr.base = .local_ d c l)
    (hni : l = .interrupt → ∀ v pf oc, c.interrupt () ≠ .send v pf oc) :
    ¬ _root_.AbstractPreprepare.InterruptTransitionOk leader leaderok ex
      (transition1 crypto codec tr ctx0 (some q)) := by
  unfold _root_.AbstractPreprepare.InterruptTransitionOk
  rw [transition1_local crypto codec tr ctx0 q d c l hb]
  have he : EnumeratedNetwork.transitionEvent crypto tr.base =
    EnumeratedNetwork.transitionEvent crypto
    (EnumeratedNetwork.Transition.local_ d c l : EnumeratedNetwork.Transition
        HotStuffRoundAPI.Context Nonce) := by
    rw [hb]
  rw [he]
  cases l with
  | interrupt =>
    simp only [AbstractProtocol2Sum.lockstep1,
      HotStuffRoundImplementation.context,
      HotStuffRoundImplementation.preprepareContext,
      HotStuffRoundImplementation.preprepareInterrupt,
          EnumeratedNetwork.transitionEvent]
    rintro ⟨-, -, -, -, h⟩
    split at h
    next v pf oc hx =>
      revert hx; split
      · rename_i v' pf' oc' hc; intro _; exact hni rfl v' pf' oc' hc
      · simp
    · exact h
  | timeout t =>
    simp only [AbstractProtocol2Sum.lockstep1]
    rintro ⟨h, -⟩; exact h
  | message cr src msg ps =>
    simp only [AbstractProtocol2Sum.lockstep1,
      HotStuffRoundImplementation.context,
      HotStuffRoundImplementation.preprepareContext,
          EnumeratedNetwork.transitionEvent]
    rcases hdec : codec.dec msg with _ | m | m <;>
      simp [HotStuffRoundImplementation.preprepareInterrupt]

end NoPerturb

theorem leaderOf_children {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4)
    (hs : Sane st) :
    AbstractRelayedVote.leaderOf st.extra.second.pp.params st.nodes.length =
      leader st ∧
    AbstractRelayedVote.leaderOf st.extra.second.p.params st.nodes.length =
      leader st ∧
    AbstractRelayedVote.leaderOf st.extra.second.c.params st.nodes.length =
      leader st := by
  obtain ⟨-, -, -, -, -, hv1, hv2, hv3, hl1, hl2, hl3, -⟩ := hs
  unfold AbstractRelayedVote.leaderOf leader
  exact ⟨by rw [← hv1, ← hl1], by rw [← hv2, ← hl2], by rw [← hv3, ← hl3]⟩

theorem protocolStable_unperturbed {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (h1 : Invar crypto codec st) (hlatch : LatchStep st tr) (h2 :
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
    (hto : EngagedAt (postNodes pcall0 crypto codec st tr qy) tr →
      ¬ c.stopped () ∨ st.nodes[d]!.get!.second.c.recv.isSome)
    (hsd : RoundStepHyps pcall0 crypto codec st tr qy)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (h6 : InterpretContextOk st)
    (h7 : InterpretProtocolStable st)
    (h8 : AbstractHotStuffRound.ValidContextExtra
        (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
          interpretNode st).extra c.unseal_ ∧
      AbstractHotStuffRound.ValidContextNodes
        (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
          interpretNode st).nodes c.unseal_)
    (hlok : LeaderOkC st)
    (hnr : ¬ SomeRetired st.nodes) (hnrs : ¬ RetiringStep st tr)
    (hnm : ∀ cr src msg ps, l = .message cr src msg ps →
        st.extra.first.send = none)
    (hni : l = .interrupt → ∀ v pf oc, c.interrupt () ≠ .send v pf oc)
    (hnl : ∀ cr src msg ps, l = .message cr src msg ps → d = leader st →
      d < (postNodes pcall0 crypto codec st tr qy).length ∧ ∃ x : Node,
        (postNodes pcall0 crypto codec st tr qy)[d]! = some x ∧
        x.second.pp.recv = none ∧ x.second.p.recv = none ∧
        x.second.c.recv = none) :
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
    InterpretProtocolStable st' := by
  intro pcall spec1 spec2 spec3 spec4 ctx0 st'
  obtain ⟨q, hq, hq1, hq2, hq3, hq4⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h2 hb hd
  subst hq
  have hs : Sane st := h1
  have hni1 := hs.1
  have hpctx : st.extra.second.pp.ctxok := hs.2.2.2.2.1
  have hnotmsg :
      (∀ msg sigs, EnumeratedNetwork.transitionEvent crypto tr.base ≠
          .message msg sigs) ∨
      ∃ cr src msg ps, l = .message cr src msg ps := by
    cases l with
    | message cr src msg ps => exact Or.inr ⟨cr, src, msg, ps, rfl⟩
    | _ => left; intro msg sigs; rw [hb]; simp
        [EnumeratedNetwork.transitionEvent]
  have hpp : q.first.nowSendableMessage c.unseal_ () = none := by
    refine pp_now_sendable_none pcall0 crypto codec st tr q d c hq1 hlok ?_
    rcases hnotmsg with h | ⟨cr, src, msg, ps, hl⟩
    · exact Or.inl h
    · exact Or.inr (hnm cr src msg ps hl)
  by_cases hst : st.stable
  · exact protocolStable_monotonic pcall0 crypto cparams codec st tr
      (some q) h1 hlatch h2 (by rw [hb]; trivial) (by rw [hb]; exact hto) hst
      h6 h7 (by simp only [hb]; intro _ _ _ _ s hs'; rw [hpp] at hs'; cases hs')
      (by rw [hb]; exact fun ⟨_, _, h⟩ => hnrs
           (by unfold RetiringStep; rw [hb]; exact h))
      (by simp only [hb]; exact fun _ => h8) hsd
  have hqs := queryValidity_some crypto codec _ st tr.base (some q) h2
  have SD :=
      sends_durable_core pcall crypto codec ctx0 st tr (some q) hs hlatch hqs
  have hnr' : ¬ SomeRetired st'.nodes :=
      fun h => hnr ((SD.2.2.2.2.2.2.2.2 hnrs).1 h)
  have hlen' : st'.nodes.length = st.nodes.length := SD.1
  have hP : st'.extra.first.params = st.extra.first.params :=
    (leader_next pcall crypto codec ctx0 st tr (some q)).1
  have hL : leader st' = leader st := by unfold leader; rw [hlen', hP]
  by_cases hla' : LeaderOkA st'
  swap
  · exact Or.inr (Or.inl hla')
  have hla : LeaderOkA st := by
    obtain ⟨a, b, -⟩ := hla'
    rw [hL, hlen'] at a
    rw [hL] at b
    have b' : st.nodes[leader st]!.isSome := by rw [← SD.2.1 _ a]; exact b
    exact ⟨a, b', fun hr => hnr ⟨_, a, b', hr⟩⟩
  have h7l : InterpretProtocolStableLive st :=
    (h7.resolve_left hnr).resolve_left (not_not.2 hla)
  refine Or.inr (Or.inr ?_)
  have hnr2 : ¬ AbstractRelayedVote.Retiring st.time
      (transition2 crypto codec tr ctx0 (some q)) := fun h =>
      hnrs ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h)
  have hnr3 : ¬ AbstractRelayedVote.Retiring st.time
      (transition3 crypto codec tr ctx0 (some q)) := fun h =>
      hnrs ((transition3_retiring crypto codec tr ctx0 q d c l st hb).1 h)
  have hnr4 : ¬ AbstractRelayedVote.Retiring st.time
      (transition4 crypto codec tr ctx0 (some q)) := fun h =>
      hnrs ((transition4_retiring crypto codec tr ctx0 q d c l st hb).1 h)
  have hinv' : Invar crypto codec st' :=
    reachable_invar_next pcall0 crypto cparams codec st tr _ h1 hlatch h2
  have hppd : st.extra.first.deadline.isSome = false := by
    cases hx : st.extra.first.deadline.isSome
    · rfl
    · exact absurd (hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hx).2.2.1 hst
  have hA : st.extra.first.send.isSome →
      ReadyPrepare st.extra.second.pp.params st.nodes :=
        fun hs => by
    by_contra hn
    have := h7l.1 ⟨hs, hn⟩
    rw [hppd] at this; exact absurd this (by simp)
  have hpsn : ∀ cr src msg ps, l = .message cr src msg ps →
      computePrepareSend st.nodes = none := by
    intro cr src msg ps hl
    cases hx : computePrepareSend st.nodes with
    | none => rfl
    | some _ =>
      have := prepare_send_pp_send crypto codec st h1 hlok (by simp [hx])
      rw [hnm cr src msg ps hl] at this; simp at this
  have hpcsn : ∀ cr src msg ps, l = .message cr src msg ps →
      computePrecommitSend st.nodes = none := by
    intro cr src msg ps hl
    cases hx : computePrecommitSend st.nodes with
    | none => rfl
    | some _ =>
      obtain ⟨k, hk, hkn, hks⟩ :=
        computePrecommitSend_isSome_node st.nodes (by simp [hx])
      have := ((hni1 k ⟨hk, hkn⟩).2.2.2.2.2.2.2.2.2.1 (by rw [hks, hx]; rfl)).1
      rw [hpsn cr src msg ps hl] at this; simp at this
  have hcsn : ∀ cr src msg ps, l = .message cr src msg ps →
      computeCommitSend st.nodes = none := by
    intro cr src msg ps hl
    cases hx : computeCommitSend st.nodes with
    | none => rfl
    | some _ =>
      obtain ⟨k, hk, hkn, hks⟩ :=
        computeCommitSend_isSome_node st.nodes (by simp [hx])
      have := ((h6.2.2.2.2.1 k ⟨hk, hkn⟩).2.2.2.2.2.2.1
        (by rw [hks, hx]; rfl)).1
      rw [hpsn cr src msg ps hl] at this; simp at this
  have hp : q.second.pp.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_) =
      none := by
    refine p_now_sendable_none pcall0 crypto codec st tr q d c hpctx
      (fun h => hnr ⟨d, hd.1, hd.2, Or.inr (Or.inl h)⟩) hq2 ?_
    rcases hnotmsg with h | ⟨cr, src, msg, ps, hl⟩
    · exact Or.inl h
    · exact Or.inr (hpsn cr src msg ps hl)
  have hpc : q.second.p.nowSendableMessage
        (HotStuffRoundAPI.checkViewProof c.unseal_) =
      none := by
    refine pc_now_sendable_none pcall0 crypto codec st tr q d c h6.2.2.1
      (fun h => hnr ⟨d, hd.1, hd.2, Or.inr (Or.inr (Or.inl h))⟩) hq3 ?_
    rcases hnotmsg with h | ⟨cr, src, msg, ps, hl⟩
    · exact Or.inl h
    · exact Or.inr (hpcsn cr src msg ps hl)
  obtain ⟨hlpp, hlp, hlc⟩ := leaderOf_children st hs
  have hnp2 : ¬ PerturbPrepareProtocolStable st st'.nodes
      (transition2 crypto codec tr ctx0 (some q)) := by
    refine not_perturb_prepare_dest crypto codec ctx0 st tr q d c l hb hpp ?_
      (fun cr src msg ps hl hdl => by
        rw [hlpp] at hdl
        obtain ⟨h1', x, hx, hr, -, -⟩ := hnl cr src msg ps hl hdl
        exact ⟨h1', x, hx, hr⟩)
    intro cr src msg ps hl hs hn
    have o := hni1 src ⟨hs, hn⟩
    constructor
    · cases hx : st.nodes[src]!.get!.second.pp.send with
      | none => rfl
      | some _ =>
        have := o.2.2.2.2.2.2.2.2.2.2.1 ⟨by rw [hx]; rfl, hlok⟩
        rw [hnm cr src msg ps hl] at this; simp at this
    · cases hx : st.nodes[src]!.get!.second.pp.recv with
      | none => rfl
      | some _ =>
        have := (o.2.2.2.2.2.2.1 (by rw [hx]; rfl)).1
        rw [hpsn cr src msg ps hl] at this; simp at this
  have hnp3 : ¬ PerturbPrecommitProtocolStable st st'.nodes
      (transition3 crypto codec tr ctx0 (some q)) := by
    refine not_perturb_precommit_dest crypto codec ctx0 st tr q d c l hb hp ?_
      (fun cr src msg ps hl hdl => by
        rw [hlp] at hdl
        obtain ⟨h1', x, hx, -, hr, -⟩ := hnl cr src msg ps hl hdl
        exact ⟨h1', x, hx, hr⟩)
    intro cr src msg ps hl hs hn
    constructor
    · cases hx : st.nodes[src]!.get!.second.p.send with
      | none => rfl
      | some _ =>
        have := ((hni1 src ⟨hs, hn⟩).2.2.2.2.2.2.2.2.2.1 (by rw [hx]; rfl)).1
        rw [hpsn cr src msg ps hl] at this; simp at this
    · cases hx : st.nodes[src]!.get!.second.p.recv with
      | none => rfl
      | some _ =>
        have := ((h6.2.2.2.2.1 src ⟨hs, hn⟩).2.1 (by rw [hx]; rfl)).1
        rw [hpcsn cr src msg ps hl] at this; simp at this
  have hnp4 : ¬ PerturbCommitProtocolStable st st'.nodes
      (transition4 crypto codec tr ctx0 (some q)) := by
    refine not_perturb_commit_dest crypto codec ctx0 st tr q d c l hb hpc ?_
      (fun cr src msg ps hl hdl => by
        rw [hlc] at hdl
        obtain ⟨h1', x, hx, -, -, hr⟩ := hnl cr src msg ps hl hdl
        exact ⟨h1', x, hx, hr⟩)
    intro cr src msg ps hl hs hn
    have o := h6.2.2.2.2.1 src ⟨hs, hn⟩
    constructor
    · cases hx : st.nodes[src]!.get!.second.c.send with
      | none => rfl
      | some _ =>
        have := (o.2.2.2.2.2.2.1 (by rw [hx]; rfl)).1
        rw [hpsn cr src msg ps hl] at this; simp at this
    · cases hx : st.nodes[src]!.get!.second.c.recv with
      | none => rfl
      | some _ =>
        have := (o.2.2.1 (by rw [hx]; rfl)).1
        rw [hcsn cr src msg ps hl] at this; simp at this
  have hok' : InterpretContextOk st' :=
    reachable_context_ok_next_aux pcall0 crypto cparams codec st tr _
      h1 hlatch h6 h2 (by rw [hb]; exact fun _ => h8)
  obtain ⟨-, hvp, hvpc⟩ :=
    concrete_validContext pcall0 crypto cparams codec st tr q
    (EnumeratedNetwork.transitionEvent crypto tr.base) (by rw [hb]; trivial)
      (by rw [hb]; exact h8) h1
  simp only [hb] at hvp hvpc
  have hcs := vote_contextStepOk_local pcall0 crypto cparams codec st tr q d c l
      hpctx hlatch h2 hb
  have hcs2 := hcs.1
  have hcs3 := hcs.2.1 hvp
  have hcs4 := hcs.2.2 h6.2.2.1 hvpc
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr (some q) :=
      hN
  have hEx := nextExtra_local pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
  rw [← hE] at hEx
  replace hEx : st'.extra = _ := hEx
  have hnodes' : InterpretProtocolStableNodes st'.extra.second.p.ctxok
      st'.nodes :=
    protocolStable_nodes_next pcall0 crypto cparams codec st tr _ h1 h2
      (by rw [hb]; exact hto)
      (by simp only [hb]; intro _ _ _ _ s hs'; rw [hpp] at hs'; cases hs')
      (by simp only [hb]; exact ⟨hcs3, hcs4⟩) h7l.2.2.2.2.1 h6 hlatch hnr hnrs
  obtain ⟨hVD, hRP, hCN, -, hRKs⟩ := hsd
  have hRV := recvVproofNext_holds pcall0 crypto codec st tr _
    (recvVproof_of_ok st h6) h6.2.2.1 h6.2.2.2.1 (fun _ _ _ _ _ => ⟨q, rfl⟩)
  have hRK := hRKs h1 h6 hlatch (fun _ _ _ _ _ => ⟨q, rfl⟩)
    (fun _ _ _ _ _ => hnrs) h2
    (fun _ _ _ hb' _ => by rw [hb] at hb'; cases hb'; exact h8)
  have hCS2 : AbstractRelayedVote.ContextStepOk (pNodeAt st tr)
      (transition2 crypto codec tr ctx0 (some q)) := by
    exact hcs2
  have hCS3 : AbstractRelayedVote.ContextStepOk (pcNodeAt st tr)
      (transition3 crypto codec tr ctx0 (some q)) := by
    exact hcs3
  have hCS4 : AbstractRelayedVote.ContextStepOk (cNodeAt st tr)
      (transition4 crypto codec tr ctx0 (some q)) := by
    exact hcs4
  have hCA : ChildrenCertAtLeader st st'.nodes :=
    hCN d c l q hb hd rfl hs hlatch hnrs hla hpctx h6.2.2.1 h6.2.2.2.1
      hCS2 hCS3 hCS4 h7l.2.2.2.2.2.2.2.2.1 h7l.2.2.2.2.2.2.2.2.2.1
      h7l.2.2.2.2.2.2.2.2.2.2 h2 h7l.2.1 h7l.2.2.1 h7l.2.2.2.1
  have hpP : st'.extra.second.pp.pstable = true := by
    rw [hEx]
    exact vote_nextExtra_pstable_true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpctx
      (decide_eq_true hcs2) h7l.2.1 (decide_eq_false hnr2)
      (decide_eq_true (by rw [← hN]; exact hCA.1))
      (Or.inr (decide_eq_false (by first | exact hnp2 | (rw [← hN]; exact hnp2))))
  have hpcP : st'.extra.second.p.pstable = true := by
    rw [hEx]
    exact vote_nextExtra_pstable_true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h6.2.2.1
      (decide_eq_true hcs3) h7l.2.2.1 (decide_eq_false hnr3)
      (decide_eq_true (by rw [← hN]; exact hCA.2.1))
      (Or.inr (decide_eq_false (by first | exact hnp3 | (rw [← hN]; exact hnp3))))
  have hcP : st'.extra.second.c.pstable = true := by
    rw [hEx]
    exact vote_nextExtra_pstable_true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h6.2.2.2.1
      (decide_eq_true hcs4) h7l.2.2.2.1 (decide_eq_false hnr4)
      (decide_eq_true (by rw [← hN]; exact hCA.2.2))
      (Or.inr (decide_eq_false (by first | exact hnp4 | (rw [← hN]; exact hnp4))))
  have hsane' : Sane st' := hinv'
  have hL' : leader st' < st'.nodes.length ∧ st'.nodes[leader st']!.isSome :=
    ⟨hla'.1, hla'.2.1⟩
  have hC1' : CertAtLeaderPrepare st' :=
    certAtLeaderPrepare_of_stable st' hsane' hL'
      (fun _ => by
        show AbstractRelayedVote.CertAtLeader st'.extra.second.pp.params
          (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 st'.nodes))
        rw [hEx]; exact hCA.1) hpP
  have hC2' : CertAtLeaderPrecommit st' :=
    certAtLeaderPrecommit_of_stable st' hsane' hL'
      (fun _ => by
        show AbstractRelayedVote.CertAtLeader st'.extra.second.p.params
          (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 st'.nodes))
        rw [hEx]; exact hCA.2.1) hpcP
  have hC3' : CertAtLeaderCommit st' :=
    certAtLeaderCommit_of_stable st' hsane' hL'
      (fun _ => by
        show AbstractRelayedVote.CertAtLeader st'.extra.second.c.params
          (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st'.nodes))
        rw [hEx]; exact hCA.2.2) hcP
  obtain ⟨hL1, hL2, hL3⟩ := hVD d c l q hb hd rfl hs hlatch hnrs hla hpctx h6.2.2.1
    h6.2.2.2.1 hCS2 hCS3 hCS4 hpP hpcP hcP h7l hnr' hla'
  refine ⟨?_, hpP, hpcP, hcP, hnodes', hL1, hL2, hL3, hC1', hC2', hC3'⟩
  rintro ⟨hs', hnu'⟩
  exfalso
  apply hnu'
  suffices hsend : st.extra.first.send.isSome = true by
    exact (hRP h1 hlatch (fun _ _ _ _ _ => ⟨q, rfl⟩) (fun _ _ _ _ _ => hnrs) hRK hnr').1 (hA hsend)
  have hito := not_interruptTransitionOk_dest crypto codec ctx0 tr q d c l
    (HotStuffRoundRestriction.leader st)
    (decide (HotStuffRoundRestriction.leader st < st.nodes.length ∧
        st.nodes[HotStuffRoundRestriction.leader st]!.isSome))
      st.extra.first hb hni
  rw [hEx] at hs'
  have hf :=
    (preprepare_nextExtra_facts st.extra.first st.stable st.time st.delay _ _
    tr.abs.first.deadline _ _ _ (decide_eq_false (not_and_of_not_left _
      (fun h => hnrs
        ((transition1_retiring crypto codec tr ctx0 q d c l st hb).1 h))))
    (fun h => absurd (of_decide_eq_true h) hito)).2.1 hs'
  rcases hf with hf | hf
  · exact hf
  · exact absurd (of_decide_eq_true hf) hito

theorem abstract_nextBase_pstable {Private Message Nonce : Type}
    (pcall0 : Codec.Bytes Message → AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHotStuffRound.State Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce) :
    (AbstractHotStuffRound.nextBase (pcall0 codec) crypto codec st tr).pstable =
      match tr.base with
      | .global _ => st.extra.pstable
      | .local_ dest ctx _ =>
        if dest < st.nodes.length ∧ st.nodes[dest]!.isSome then
          let sp := AbstractHotStuffRound.proxy ctx.unseal_
            (pcall0 codec) crypto st st.nodes[dest]!.get!
          decide (AbstractHotStuffRound.NextProtocolStable (pcall0 codec) crypto codec sp tr
            (sp.extra.ctxok && decide
              (AbstractHotStuffRound.ValidContextExtra sp.extra
              ctx.unseal_ ∧ sp.xz.validContext = true ∧
                AbstractHotStuffRound.RetireOk sp.node tr)))
        else st.extra.pstable := by
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · simp only [AbstractHotStuffRound.nextBase_old, hb]
  · simp only [AbstractHotStuffRound.nextBase_old, hb]
    by_cases h1 : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · simp only [h1, not_true_eq_false, ↓reduceIte, and_self]
      unfold AbstractHotStuffRound.nextExtra
      rw [hb]
    · simp only [h1, not_false_eq_true, ↓reduceIte]

theorem abstract_leader_interpret {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4) :
    AbstractHotStuffRound.leader
      (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
          interpretNode st).extra.params
      (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
          interpretNode st).nodes.length = leader st := by
  simp only [AbstractHotStuffRound.leader, ProofBuilder.semiInterpretStateExtra,
    ProofBuilder.semiInterpretNodes_spec, leader]
  rfl

theorem decide_congr_iff {p q : Prop} (h : p ↔ q) : decide p = decide q := by
  by_cases hp : p
  · simp [hp, h.mp hp]
  · simp [hp, (not_congr h).mp hp]

theorem proxy_leaderok {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (u : PreprepareAPI.UnsealQ)
    (pcall : AbstractHotStuffRound.PrivateCall (Private P1 P2 P3 P4))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (n : AbstractHotStuffRound.Node) :
    (AbstractHotStuffRound.proxy u pcall crypto
      (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
          interpretNode st) n).leaderok = decide (LeaderOkA st) := by
  simp only [AbstractHotStuffRound.proxy_old]
  rw [abstract_leader_interpret, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  have e : (ProofBuilder.semiInterpretStateExtra codec
      interpretExtraState interpretNode
      st).nodes = ProofBuilder.semiInterpretNodes interpretNode codec st := rfl
  rw [e, getElem!_interpretNodes, ProofBuilder.semiInterpretNodes_spec]
  unfold LeaderOkA
  cases h : st.nodes[leader st]! <;> simp [interpretNodeHelper]

theorem interpret_node_at {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (d : Nat) (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
    (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
      interpretNode st).nodes[d]!.get! = interpretNodeHelper st.nodes[d]!.get! := by
  have e : (ProofBuilder.semiInterpretStateExtra codec
      interpretExtraState interpretNode
      st).nodes = ProofBuilder.semiInterpretNodes interpretNode codec st := rfl
  rw [e, getElem!_interpretNodes]
  obtain ⟨-, h⟩ := hd
  cases hx : st.nodes[d]! with
  | none => rw [hx] at h; simp at h
  | some n => rfl

theorem prepare_mayVote_of_send {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (q : Query) (d : Nat)
    (c : HotStuffRoundAPI.Context)
    (hq1 : _root_.AbstractPreprepare.QueryValidHelper (codecPP codec)
        (pcall0.first (codecPP codec)) (AbstractProtocol2Sum.state1 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first)
            (hlok : LeaderOkC st)
    (hmvs : AbstractHotStuffRound.MayVoteSend
      (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st).extra (interpretNodeHelper st.nodes[d]!.get!) c) :
    st.nodes[d]!.get!.second.pp.send.isNone →
    st.nodes[d]!.get!.second.p.recv.isNone →
    st.nodes[d]!.get!.second.c.recv.isNone →
    ∀ s, q.first.nowSendableMessage c.unseal_ () = some s →
      c.mayVote s.2.2 = true := by
  intro hpv hpr hcr s hs
  have hcr' : st.nodes[d]!.get!.second.c.recv = none :=
    Option.isNone_iff_eq_none.mp hcr
  have hpr' : st.nodes[d]!.get!.second.p.recv = none :=
    Option.isNone_iff_eq_none.mp hpr
  have h := AbstractPreprepare.nowSendable_old (hq1.1 c.unseal_)
  have hsome : (q.first.nowSendableMessage c.unseal_ ()).isSome := by
    rw [hs]; rfl
  have hacc := (h.1.mp hsome).2.2
  have heqs := h.2 hsome
  rw [hs, Option.get!_some] at heqs
  rw [leaderok_state1, decide_eq_true hlok] at hacc
  obtain ⟨msg, sigs, hev⟩ : ∃ msg sigs,
      EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs := by
    cases he : EnumeratedNetwork.transitionEvent crypto tr.base with
    | message msg sigs => exact ⟨_, _, rfl⟩
    | _ =>
      rw [he] at hacc
      simp [_root_.AbstractPreprepare.AcceptMessage] at hacc
  rw [hev] at hacc heqs
  obtain ⟨hpps', hsend⟩ := hacc.2.2.2.2.2 rfl
  rw [heqs]
  show c.mayVote ((pcall0.first (codecPP codec)).decode msg).get! = true
  rw [hsend]
  have hpps : st.extra.first.send.isSome = true := hpps'
  have hIS : interpretSend st = some (st.extra.first.send.get!.1,
      some st.extra.first.send.get!.2) := by
    unfold interpretSend; simp [hpps]
  have hm := hmvs ⟨by show (interpretSend st).isSome = true; rw [hIS]; rfl,
    by show (interpretSend st).get!.2.isSome = true; rw [hIS]; rfl, hpv,
    by simp only [interpretNodeHelper, hpr', Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, Option.isNone_none],
    by simp only [interpretNodeHelper, hcr', Option.isNone_none]⟩
  rw [show (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
    interpretNode st).extra.send = interpretSend st from rfl, hIS] at hm
  simp only [Option.get!_some] at hm
  exact hm

theorem reachable_nextExtra_protocolStable
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (h1 : Invar crypto codec st) (hlatch : LatchStep st tr) (h2 :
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
    (hsd : RoundStepHyps pcall0 crypto codec st tr qy)
    (hbg : NodeBridge pcall0 crypto cparams codec st tr qy) :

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

    let refn := @interpretNode M1 M2 M3 M4 P1 P2 P3 P4
    let refst := @interpretExtraState M1 M2 M3 M4 P1 P2 P3 P4
    let reftr := interpretTransition (Nonce := Nonce) pcall0 cparams
    let ast := ProofBuilder.semiInterpretStateExtra codec refst refn st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := reftr crypto codec st tr qy }

    let avv := interpretPrivateCall pcall0

    (interpretExtraState codec st').pstable =
      (AbstractHotStuffRound.nextBase (avv codec) crypto codec ast
          atr).pstable := by
  intro pcall spec1 spec2 spec3 spec4 ctx0 st' refn refst reftr ast atr avv
  rw [abstract_nextBase_pstable]
  have hA : ast.extra.pstable = decide (InterpretProtocolStable st) := rfl
  have hW : atr.abs.pstable = decide (InterpretProtocolStable st') := rfl
  have hatr : atr.base = tr.base := rfl
  show decide (InterpretProtocolStable st') = _
  rw [hatr]
  rcases hb : tr.base with g | ⟨d, c, l⟩
  ·
    obtain ⟨hn, he⟩ := next_global pcall crypto codec ctx0 st tr qy g hb
    rw [hA]
    apply decide_congr_iff
    unfold InterpretProtocolStable InterpretProtocolStableLive
      CertAtLeaderPrepare CertAtLeaderPrecommit CertAtLeaderCommit LeaderOkA
      leader
    rw [show st'.nodes = st.nodes from hn, show st'.extra = st.extra from he]
  · have hvalid := interpretNodes_valid codec st d
    by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
    swap
    · have hd' : ¬ (d < ast.nodes.length ∧ ast.nodes[d]!.isSome) :=
          fun h => hd (hvalid.mp h)
      simp only [hd', ↓reduceIte]
      rw [hA]
      have hq :=
          (queryValidity_local crypto codec _ st tr.base qy d c l hb h2).2 hd
      subst hq
      have hst : st' = st :=
          next_noop_local pcall crypto codec ctx0 st tr d c l hb hd
      rw [hst]
    have hd' : d < ast.nodes.length ∧ ast.nodes[d]!.isSome := hvalid.mpr hd
    simp only [hd', and_self, ↓reduceIte]
    apply decide_congr_iff
    unfold AbstractHotStuffRound.NextProtocolStable
    rw [hatr, hb]
    dsimp only
    rw [hW]
    split_ifs with hc
    · refine ⟨fun h => Or.inr (Or.inr (decide_eq_true h)), fun h => ?_⟩
      obtain ⟨hc1, hc2, hEng, hnret⟩ := hc
      have hnrs : ¬ RetiringStep st tr := by
        unfold RetiringStep; rw [hb]; intro h'; apply hnret
        unfold AbstractHotStuffRound.Retiring; rw [hatr, hb]; exact h'
      have hs : Sane st := h1
      obtain ⟨q, hq, hq1, -, -, -⟩ :=
          queryOk_dest pcall0 crypto cparams codec st tr qy d c l h2 hb hd
      subst hq
      have hbr : AbstractHotStuffRound.nextNodeLocal (avv codec) crypto codec
          (AbstractHotStuffRound.proxy c.unseal_ (avv codec) crypto ast
            ast.nodes[d]!.get!) atr =
          interpretNodeHelper st'.nodes[d]!.get! := by
        exact hbg d c l hb hd
      have hEngC : EngagedAt (postNodes pcall0 crypto codec st tr (some q)) tr →
          AbstractHotStuffRound.Engaged (AbstractHotStuffRound.nextNodeLocal
            (avv codec) crypto codec (AbstractHotStuffRound.proxy c.unseal_
              (avv codec) crypto ast ast.nodes[d]!.get!) atr) := by
        intro hE
        have hE' : EngagedAt st'.nodes tr := hE
        unfold EngagedAt at hE'; rw [hb] at hE'
        rw [hbr, engaged_interpret]; exact hE'
      have hqs := queryValidity_some crypto codec _ st tr.base (some q) h2
      have SD := sends_durable_core pcall crypto codec ctx0 st tr
            (some q) hs hlatch hqs
      by_cases hsr' : SomeRetired st'.nodes
      · exact Or.inl hsr'
      have hsr : ¬ SomeRetired st.nodes := fun h => hsr' (SD.2.2.2.2.2.2.2.1 h)
      have hlen' : st'.nodes.length = st.nodes.length := SD.1
      have hP : st'.extra.first.params = st.extra.first.params :=
        (leader_next pcall crypto codec ctx0 st tr (some q)).1
      have hL : leader st' = leader st := by unfold leader; rw [hlen', hP]
      by_cases hla' : LeaderOkA st'
      swap
      · exact Or.inr (Or.inl hla')
      have hla : LeaderOkA st := by
        obtain ⟨a, b, -⟩ := hla'
        rw [hL, hlen'] at a
        rw [hL] at b
        have b' : st.nodes[leader st]!.isSome := by rw [← SD.2.1 _ a]; exact b
        exact ⟨a, b', fun hr => hsr ⟨_, a, b', hr⟩⟩
      have hlok' : LeaderOkC st := leaderOkA_to_c st hla
      have h7 : InterpretProtocolStable st := of_decide_eq_true hc1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
      obtain ⟨hc2, hctx, hvn, -⟩ := hc2
      have h6 : InterpretContextOk st := of_decide_eq_true hc2
      have h8 := And.intro hctx (of_decide_eq_true hvn)
      have hnd := interpret_node_at codec st d hd
      have hto0 : EngagedAt (postNodes pcall0 crypto codec st tr (some q)) tr →
          AbstractHotStuffRound.StopOk
          (interpretNodeHelper st.nodes[d]!.get!) c := by
        intro hE; rw [← hnd]; exact (hEng (hEngC hE)).1
      have hmvs0 : EngagedAt (postNodes pcall0 crypto codec st tr (some q)) tr →
          AbstractHotStuffRound.MayVoteSend
          (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
            interpretNode st).extra (interpretNodeHelper st.nodes[d]!.get!) c := by
        intro hE; rw [← hnd]; exact (hEng (hEngC hE)).2
      have hto : EngagedAt (postNodes pcall0 crypto codec st tr (some q)) tr →
          ¬ c.stopped () ∨ st.nodes[d]!.get!.second.c.recv.isSome := hto0
      have hmv := fun hE => prepare_mayVote_of_send pcall0 crypto codec st tr q
        d c hq1 hlok' (hmvs0 hE)
      rcases h with hs | hnp | hp
      · exact protocolStable_monotonic pcall0 crypto cparams codec st tr
          (some q) h1 hlatch h2 (by rw [hb]; trivial) (by rw [hb]; exact hto)
          hs h6 h7 (by simp only [hb]; exact hmv)
          (by rw [hb]; exact fun ⟨_, _, h'⟩ => hnrs
               (by unfold RetiringStep; rw [hb]; exact h'))
          (by simp only [hb]; exact fun _ => h8) hsd
      · unfold AbstractHotStuffRound.PerturbProtocolStable at hnp
        rw [hatr, hb] at hnp
        dsimp only at hnp
        simp only [not_or] at hnp
        obtain ⟨-, -, hnm, hni, hnl⟩ := hnp
        have hnm' : ∀ cr src msg ps, l = .message cr src msg ps →
            st.extra.first.send = none := by
          intro cr src msg ps hl
          subst hl
          cases hx : st.extra.first.send with
          | none => rfl
          | some _ =>
            exfalso
            apply hnm
            refine ⟨trivial, ?_⟩
            simp [AbstractHotStuffRound.proxy_old, ast, refst,
                  ProofBuilder.semiInterpretStateExtra,
              interpretExtraState, interpretSend, hx]
        have hni' : l = .interrupt →
            ∀ v pf oc, c.interrupt () ≠ .send v pf oc := by
          intro hl v pf oc hci
          subst hl
          exact hni ⟨trivial, by rw [hci]; trivial⟩
        have hnl' : ∀ cr src msg ps, l = .message cr src msg ps →
            d = leader st →
            d < (postNodes pcall0 crypto codec st tr (some q)).length ∧
            ∃ x : Node, (postNodes pcall0 crypto codec st tr (some q))[d]! =
              some x ∧ x.second.pp.recv = none ∧ x.second.p.recv = none ∧
              x.second.c.recv = none := by
          intro cr src msg ps hl hdl
          subst hl
          have hnE : ¬ (AbstractHotStuffRound.Engaged
                (interpretNodeHelper st'.nodes[d]!.get!) ∨
              (interpretNodeHelper st'.nodes[d]!.get!).ccert.isSome = true) := by
            rw [← hbr]
            intro hE
            apply hnl
            refine ⟨trivial, ?_, hE⟩
            rw [hdl]
            exact (abstract_leader_interpret codec st).symm
          rw [engaged_interpret, interpretNodeHelper_ccert] at hnE
          simp only [not_or, Option.not_isSome_iff_eq_none] at hnE
          obtain ⟨⟨-, e2, e3⟩, e4⟩ := hnE
          have hl' : d < st'.nodes.length := by rw [hlen']; exact hd.1
          have hs' : st'.nodes[d]!.isSome := by rw [SD.2.1 _ hd.1]; exact hd.2
          refine ⟨hl', st'.nodes[d]!.get!, ?_, e2, e3, e4⟩
          show st'.nodes[d]! = _
          cases hx : st'.nodes[d]! with
          | none => rw [hx] at hs'; cases hs'
          | some y => rfl
        exact protocolStable_unperturbed pcall0 crypto cparams codec st tr
          (some q) h1 hlatch h2 d c l hb hto hsd hd h6 h7 h8 hlok' hsr hnrs hnm'
          hni' hnl'
      · exact of_decide_eq_true hp
    · exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

theorem abstract_nextNodeLocal_ccert_other {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l)
    (hk : ¬ AbstractHotStuffRound.Broken sp.extra sp.node tr)
    (hr : ¬ AbstractHotStuffRound.Retiring sp.time tr)
    (hcr : ¬ AbstractHotStuffRound.CommitReceiveTransitionOk codec
      c.unseal_ pcall sp.xz.csend sp.size sp.extra.priv sp.node d
        (EnumeratedNetwork.transitionEvent crypto tr.base)) :
    (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr).ccert =
      if (sp.extra.ctxok && ((sp.extra.ctxok && decide
          (AbstractHotStuffRound.ValidContextExtra sp.extra c.unseal_ ∧
          sp.xz.validContext = true ∧
            AbstractHotStuffRound.RetireOk sp.node tr)) ||
          tr.abs.ctxok)) = true then sp.node.ccert
      else tr.abs.commit := by
  unfold AbstractHotStuffRound.nextNodeLocal
  simp only [hk, not_false_eq_true, ↓reduceIte]
  unfold AbstractHotStuffRound.nextNodeRule
  simp only [hr, ↓reduceIte]
  rw [hb] at hcr
  simp only [hb, hcr, ↓reduceIte]
  split_ifs <;> rfl

theorem abstract_nextNodeLocal_ccert_commit {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (d : Nat) (c : HotStuffRoundAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)
    (msg : Runtime.Message) (sigs : List Signature) (pcert : ValueCertificate)
    (val : ViewValue) (hb : tr.base = .local_ d c l)
    (hk : ¬ AbstractHotStuffRound.Broken sp.extra sp.node tr)
    (hr : ¬ AbstractHotStuffRound.Retiring sp.time tr)
    (he : EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs)
    (hph : pcall.phase (HotStuffRoundAPI.checkViewProof c.unseal_)
      sp.extra.priv d msg sigs = .commit pcert val)
    (hcr : AbstractHotStuffRound.CommitReceiveTransitionOk codec c.unseal_
      pcall sp.xz.csend sp.size sp.extra.priv sp.node d
        (EnumeratedNetwork.transitionEvent crypto tr.base)) :
    (AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr).ccert =
      if (sp.extra.ctxok && ((sp.extra.ctxok && decide
          (AbstractHotStuffRound.ValidContextExtra sp.extra c.unseal_ ∧
          sp.xz.validContext = true ∧
            AbstractHotStuffRound.RetireOk sp.node tr)) ||
          tr.abs.ctxok)) = true then
        (if sp.extra.send.isSome then
          some ({ pcert with view := sp.extra.params.view },
              sp.extra.send.get!.1) else none)
      else tr.abs.commit := by
  unfold AbstractHotStuffRound.nextNodeLocal
  simp only [hk, not_false_eq_true, ↓reduceIte]
  unfold AbstractHotStuffRound.nextNodeRule
  simp only [hr, ↓reduceIte]
  rw [hb] at hcr he
  simp only [hb]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcr)]
  simp only [he, hph]

theorem lockstep4_message_inv {M1 M2 M3 M4 C1 C2 C3 C4 Nonce : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (d : Nat)
    (ctx : JoinProgram2Sum.X2 C1 (JoinProgram3.X3 C2 C3 C4))
    (l : EnumeratedNetwork.LocalTransition Nonce) (d' : Nat) (ctx' : C4)
    (cr : Time) (src : NodeID) (m : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (h : AbstractProtocol3.lockstep3 (AbstractProtocol2Sum.codec2 codec)
        (AbstractProtocol2Sum.lockstep2 codec (.local_ d ctx l)) =
        .local_ d' ctx' (.message cr src m ps)) :
    d' = d ∧ ctx' = ctx.second.c ∧ l = .message cr src m ps := by
  unfold AbstractProtocol2Sum.lockstep2 at h
  cases l with
  | message cr' src' m' ps' =>
    dsimp only at h
    split at h <;>
      (unfold AbstractProtocol3.lockstep3 at h; dsimp only at h
       first | (split_ifs at h <;> simp_all) | simp_all)
  | _ => unfold AbstractProtocol3.lockstep3 at h; simp_all

theorem interpretPhase_commit {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4)
    (pfcheck : HotStuffRoundAPI.CheckViewProofQ)
    (st : State P1 P2 P3 P4) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hacc : AbstractRelayedVote.AcceptCertificateHelper
      (codecC codec) pfcheck pcall.second.c st.extra.second.c.params
        st.extra.second.c.priv (computeCommitSend st.nodes) st.nodes.length
        st.nodes[d]!.get!.second.c d msg sigs) :
    interpretPhaseHelper codec pcall pfcheck (interpretPrivate st) d msg sigs =
      .commit
        { view := st.extra.second.pp.params.view, votedata :=
            (pcall.second.c.decode msg sigs).get!.raw,
          voters := pcall.second.c.newCertificate st.extra.second.c.priv d
            (pcall.second.c.decode msg sigs).get!.src
            (pcall.second.c.decode msg sigs).get!.raw sigs }
        (pcall.second.c.decode msg sigs).get!.val := by
  unfold interpretPhaseHelper interpretPrivate
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd), ite_eq_left_of_eq_true _ _
      (eq_true hacc)]

theorem interpretPhase_commit_relayed {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4)
    (pfcheck : HotStuffRoundAPI.CheckViewProofQ)
    (st : State P1 P2 P3 P4) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hnv : ¬ AbstractRelayedVote.AcceptCertificateHelper
      (codecC codec) pfcheck pcall.second.c st.extra.second.c.params
        st.extra.second.c.priv (computeCommitSend st.nodes) st.nodes.length
        st.nodes[d]!.get!.second.c d msg sigs)
    (hacc : AbstractRelayedVote.AcceptRelayedCertificateHelper
      (codecC codec) pfcheck pcall.second.c st.extra.second.c.params
        st.extra.second.c.priv (computeCommitSend st.nodes) st.nodes.length
        st.nodes[d]!.get!.second.c d msg sigs) :
    interpretPhaseHelper codec pcall pfcheck (interpretPrivate st) d msg sigs =
      .commit
        { view := st.extra.second.pp.params.view, votedata :=
            (pcall.second.c.decodeCert msg sigs).get!.1,
          voters := (pcall.second.c.decodeCert msg sigs).get!.2.1 }
        (computeCommitSend st.nodes).get! := by
  unfold interpretPhaseHelper interpretPrivate
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd), ite_eq_right_of_eq_false _ _
      (eq_false hnv), ite_eq_left_of_eq_true _ _ (eq_true hacc)]

theorem interpretPhase_commit_inv {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4)
    (pfcheck : HotStuffRoundAPI.CheckViewProofQ)
    (st : State P1 P2 P3 P4) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature)
    (h : interpretPhaseHelper codec pcall pfcheck (interpretPrivate st) d msg
        sigs ≠ .noop) : (d < st.nodes.length ∧ st.nodes[d]!.isSome) ∧
    (AbstractRelayedVote.AcceptCertificateHelper
      (codecC codec) pfcheck pcall.second.c st.extra.second.c.params
        st.extra.second.c.priv (computeCommitSend st.nodes) st.nodes.length
        st.nodes[d]!.get!.second.c d msg sigs ∨
     AbstractRelayedVote.AcceptRelayedCertificateHelper
      (codecC codec) pfcheck pcall.second.c st.extra.second.c.params
        st.extra.second.c.priv (computeCommitSend st.nodes) st.nodes.length
        st.nodes[d]!.get!.second.c d msg sigs) := by
  unfold interpretPhaseHelper interpretPrivate at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  · exact ⟨h1, Or.inl h2⟩
  · exact ⟨h1, Or.inr h3⟩
  · exact absurd rfl h
  · exact absurd rfl h

theorem commitCert_dest {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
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
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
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
    st'.nodes[d]!.get!.second.c.recv =
      (AbstractHotStuffRound.nextNodeLocal (avv codec) crypto codec
        (AbstractHotStuffRound.proxy c.unseal_ (avv codec) crypto ast
          (interpretNodeHelper st.nodes[d]!.get!)) atr).ccert := by
  intro pcall spec1 spec2 spec3 spec4 ctx0 st' ast atr avv
  obtain ⟨q, hq, hq1, hq2, hq3, hq4⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h2 hb hd
  subst hq
  have hinv := h1
  have hs : Sane st := h1
  have hni := hs.1
  have hv2 : st.extra.first.params.view = st.extra.second.c.params.view :=
    hs.2.2.2.2.2.2.2.1
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr (some q) :=
      hN
  set node := st.nodes[d]!.get! with hnode
  have hR : st'.nodes[d]!.get!.second.c =
        AbstractRelayedVote.nextNodeLocal pcall.second.c crypto
      (codecC codec) (computeCommitSend st.nodes) st.extra.second.c
        st.nodes.length
      st.time (transition4 crypto codec tr ctx0 (some q)) node.second.c := by
    rw [hN, nextNodes_local pcall crypto codec ctx0 st tr (some q) d c l hb hd]
    simp [hd.1, hnode]
  have hlen' :
      st'.nodes.length = st.nodes.length := by rw [hN, nextNodes_length]
  have hs' : st'.nodes[d]!.isSome := by rw [hN, nextNodes_isSome]; exact hd.2
  have hatrb : atr.base = .local_ d c l := hb
  have hcommit : atr.abs.commit = st'.nodes[d]!.get!.second.c.recv := by
    show (match tr.base with
      | .local_ dest _ _ =>
        if dest < st'.nodes.length ∧
            st'.nodes[dest]!.isSome then st'.nodes[dest]!.get!.second.c.recv
        else none
      | .global _ => none) = _
    rw [hb]
    simp only [hlen', hd.1, hs', and_self, ↓reduceIte]
  have hcs_eq : AbstractHotStuffRound.computeCommitSend ast.nodes =
      computeCommitSend st.nodes := computeCommitSend_interpret codec st
  set sp := AbstractHotStuffRound.proxy c.unseal_ (avv codec) crypto ast
    (interpretNodeHelper node) with hsp
  by_cases hbr : AbstractHotStuffRound.Broken sp.extra sp.node atr
  · unfold AbstractHotStuffRound.nextNodeLocal
    simp only [hbr, not_true_eq_false, ↓reduceIte]
    exact hcommit.symm
  have hlatch : LatchStep st tr := by
    unfold LatchStep; rw [hb]
    rintro ⟨-, -, hr⟩
    have : AbstractHotStuffRound.RetireOk sp.node atr := by
      by_contra h; exact hbr (Or.inr ⟨by rw [hatrb]; trivial, h⟩)
    unfold AbstractHotStuffRound.RetireOk at this
    rw [hatrb] at this
    exact this
        (by show (interpretNodeHelper node).retired = true; simp
             only [interpretNodeHelper, decide_eq_true_eq]; exact hr)
  obtain ⟨-, -, hk3⟩ :=
      not_broken_children crypto codec st tr ctx0 q d c l hs hlatch hb hd
  by_cases hret : AbstractHotStuffRound.Retiring sp.time atr
  · have hrs : RetiringStep st tr := by
      unfold RetiringStep; rw [hb]
      unfold AbstractHotStuffRound.Retiring
          at hret; rw [hatrb] at hret; exact hret
    have h3r := (transition4_retiring crypto codec tr ctx0 q d c l st hb).2 hrs
    unfold AbstractHotStuffRound.nextNodeLocal
    simp only [hbr, not_false_eq_true, ↓reduceIte]
    unfold AbstractHotStuffRound.nextNodeRule
    simp only [hret, ↓reduceIte, hatrb]
    rw [hR, vote_nextNodeLocal_active _ _ _ _ _ _ _ _ _ hk3,
      vote_nextNodeActive_retiring _ _ _ _ _ _ _ _ _ _ h3r]
  have hnrs : ¬ RetiringStep st tr := fun h => hret (by
    unfold RetiringStep at h; rw [hb] at h
    unfold AbstractHotStuffRound.Retiring; rw [hatrb]; exact h)
  have hnr3 : ¬ AbstractRelayedVote.Retiring st.time
      (transition4 crypto codec tr ctx0 (some q)) := fun h =>
      hnrs ((transition4_retiring crypto codec tr ctx0 q d c l st hb).1 h)
  have hsp_csend : sp.xz.csend = computeCommitSend st.nodes := hcs_eq
  have hloc : (sp.extra.ctxok && ((sp.extra.ctxok &&
      decide (AbstractHotStuffRound.ValidContextExtra sp.extra c.unseal_ ∧
        sp.xz.validContext = true ∧
          AbstractHotStuffRound.RetireOk sp.node atr)) ||
        atr.abs.ctxok)) = true →
      st.extra.second.c.ctxok = true ∧ st'.extra.second.c.ctxok = true := by
    intro hok
    have := commitContext_ok_localizes pcall0 crypto cparams codec st tr
        (some q) h1 hlatch h2
    simp only [hb] at this
    refine this hd ?_
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
    obtain ⟨a, b⟩ := hok
    refine ⟨a, ?_⟩
    rcases b with ⟨b1, b2, b3, -⟩ | b
    · exact Or.inl ⟨b1, b2, of_decide_eq_true b3⟩
    · exact Or.inr b
  have hEx := nextExtra_local pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
  rw [← hE] at hEx
  replace hEx : st'.extra = _ := hEx
  have htr3a : (transition4 crypto codec tr ctx0 (some q)).abs =
      tr.abs.second.c := by
    rw [transition4_local crypto codec tr ctx0 q d c l hb]
  have hvok : (sp.extra.ctxok && ((sp.extra.ctxok &&
      decide (AbstractHotStuffRound.ValidContextExtra sp.extra c.unseal_ ∧
        sp.xz.validContext = true ∧
          AbstractHotStuffRound.RetireOk sp.node atr)) ||
        atr.abs.ctxok)) = true →
      (st.extra.second.c.ctxok && ((st.extra.second.c.ctxok &&
        decide (AbstractRelayedVote.ContextStepOk node.second.c
          (transition4 crypto codec tr ctx0 (some q)))) ||
        (transition4 crypto codec tr ctx0 (some q)).abs.ctxok)) = true := by
    intro hok
    obtain ⟨a, b⟩ := hloc hok
    rw [hEx, vote_nextExtra_ctxok, a] at b
    rw [htr3a, a, ← cNodeAt_local st tr d c l hb hd]
    exact b
  have hph_eq : ∀ msg sigs,
      (avv codec).phase (HotStuffRoundAPI.checkViewProof c.unseal_)
      sp.extra.priv d msg sigs = interpretPhaseHelper codec pcall
        (HotStuffRoundAPI.checkViewProof c.unseal_)
          (interpretPrivate st) d msg sigs :=
    fun _ _ => rfl
  by_cases hcr : AbstractHotStuffRound.CommitReceiveTransitionOk codec
      c.unseal_ (avv codec) sp.xz.csend sp.size sp.extra.priv sp.node d
        (EnumeratedNetwork.transitionEvent crypto atr.base)
  ·
    cases l with
    | message cr src lmsg ps =>
      have he : EnumeratedNetwork.transitionEvent crypto atr.base =
          .message lmsg (EnumeratedNetwork.signMessages crypto ps src) := by
            rw [hatrb]; rfl
      have hcr' := hcr
      rw [he] at hcr'
      obtain ⟨-, -, hphc, -, -, hccert⟩ := hcr'
      have hnn : interpretPhaseHelper codec pcall
          (HotStuffRoundAPI.checkViewProof c.unseal_)
          (interpretPrivate st) d lmsg
              (EnumeratedNetwork.signMessages crypto ps src) ≠
            .noop := by
        intro hn
        rw [hph_eq, hn] at hphc
        exact hphc
      obtain ⟨-, hacc⟩ :=
          interpretPhase_commit_inv codec pcall _ st d lmsg _ hnn
      by_cases hv : AbstractRelayedVote.AcceptCertificateHelper (codecC codec)
          (HotStuffRoundAPI.checkViewProof c.unseal_) pcall.second.c
          st.extra.second.c.params st.extra.second.c.priv
          (computeCommitSend st.nodes) st.nodes.length
          st.nodes[d]!.get!.second.c d lmsg
          (EnumeratedNetwork.signMessages crypto ps src)
      ·
        have hph := interpretPhase_commit codec pcall _ st d lmsg _ hd hv
        rw [abstract_nextNodeLocal_ccert_commit (avv codec) crypto codec
          sp atr d c _ lmsg
          (EnumeratedNetwork.signMessages crypto ps src) _ _ hatrb hbr hret he
            (by rw [hph_eq, hph]) hcr]
        by_cases hok : (sp.extra.ctxok && ((sp.extra.ctxok && decide
              (AbstractHotStuffRound.ValidContextExtra sp.extra c.unseal_ ∧
              sp.xz.validContext = true ∧
                AbstractHotStuffRound.RetireOk sp.node atr)) ||
              atr.abs.ctxok)) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hok)]
          have hcok := (hloc hok).1
          obtain ⟨m, hm⟩ := decode4_commit codec lmsg hv.2.1.2.1
          have htr3 := transition4_local crypto codec tr ctx0 q d c _ hb
          rw [(lockstep_commit codec d _ cr src lmsg ps m hm).2.2.2] at htr3
          have hcert :=
            hq4.2.2.2.2.2.2.2.2.2.1 d lmsg
                (EnumeratedNetwork.signMessages crypto ps src)
            hv.2.1.2.2.2.1 hv.2.2.2.2.1
          have hrec := vote_nextNodeLocal_recv_accept pcall.second.c crypto
            (codecC codec)
            (computeCommitSend st.nodes) st.extra.second.c st.nodes.length
            st.time (transition4 crypto codec tr ctx0 (some q)) node.second.c
              hk3 hnr3 d
              (HotStuffRoundImplementation.context codec
                (EnumeratedNetwork.transitionEvent crypto tr.base) q c).second.c
              cr src lmsg ps hcok (by rw [htr3]) hv hcert
          rw [hR, hrec]
          have hok' : InterpretContextOk st := by
            simp only [Bool.and_eq_true] at hok; exact of_decide_eq_true hok.1
          have hcs :
              (AbstractHotStuffRound.computeCommitSend ast.nodes).isSome :=
              by rw [hcs_eq]; exact hv.1
          obtain ⟨hsend, hval⟩ := commit_send_is_proposal codec st hok' hcs
          have hsend' : sp.extra.send.isSome := hsend
          rw [ite_eq_left_of_eq_true _ _ (eq_true hsend')]
          have hvv : (pcall.second.c.decode lmsg
              (EnumeratedNetwork.signMessages crypto ps src)).get!.val =
              sp.extra.send.get!.1 := by
            rw [hv.2.2.2.2.2]
            rw [← hcs_eq]; exact hval
          rw [hvv]
          congr 3
          show st.extra.second.c.params.view = st.extra.first.params.view
          rw [hv2]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hok), hcommit]
      ·
        have hr := hacc.resolve_left hv
        have hph := interpretPhase_commit_relayed codec pcall _ st d lmsg _ hd
          hv hr
        rw [abstract_nextNodeLocal_ccert_commit (avv codec) crypto codec
          sp atr d c _ lmsg
          (EnumeratedNetwork.signMessages crypto ps src) _ _ hatrb hbr hret he
            (by rw [hph_eq, hph]) hcr]
        by_cases hok : (sp.extra.ctxok && ((sp.extra.ctxok && decide
              (AbstractHotStuffRound.ValidContextExtra sp.extra c.unseal_ ∧
              sp.xz.validContext = true ∧
                AbstractHotStuffRound.RetireOk sp.node atr)) ||
              atr.abs.ctxok)) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hok)]
          have hcok := (hloc hok).1
          obtain ⟨m, hm⟩ := decode4_commit codec lmsg hr.2.1.1
          have htr3 := transition4_local crypto codec tr ctx0 q d c _ hb
          rw [(lockstep_commit codec d _ cr src lmsg ps m hm).2.2.2] at htr3
          have hcs3 := (⟨by rw [htr3]; simp, retireOk_of_not_broken _ _ _ hk3⟩ :
            AbstractRelayedVote.ContextStepOk node.second.c
              (transition4 crypto codec tr ctx0 (some q)))
          have hrec := vote_nextNodeLocal_recv_relayed pcall.second.c crypto
            (codecC codec)
            (computeCommitSend st.nodes) st.extra.second.c st.nodes.length
            st.time (transition4 crypto codec tr ctx0 (some q)) node.second.c
              hk3 hnr3 d
              (HotStuffRoundImplementation.context codec
                (EnumeratedNetwork.transitionEvent crypto tr.base) q c).second.c
              cr src lmsg ps hcok hcs3 hq4.2.2.2.2.2.2.2.2.2.2.2.1
              (by rw [htr3]) hr
          rw [hR, hrec]
          have hok' : InterpretContextOk st := by
            simp only [Bool.and_eq_true] at hok; exact of_decide_eq_true hok.1
          have hcs :
              (AbstractHotStuffRound.computeCommitSend ast.nodes).isSome :=
              by rw [hcs_eq]; exact hr.1
          obtain ⟨hsend, hval⟩ := commit_send_is_proposal codec st hok' hcs
          have hsend' : sp.extra.send.isSome := hsend
          rw [ite_eq_left_of_eq_true _ _ (eq_true hsend')]
          have hvv : (computeCommitSend st.nodes).get! =
              sp.extra.send.get!.1 := by
            rw [← hcs_eq]; exact hval
          rw [hvv]
          congr 3
          show st.extra.second.c.params.view = st.extra.first.params.view
          rw [hv2]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hok), hcommit]
    | interrupt =>
      exfalso; rw [hatrb] at hcr; exact hcr
    | timeout t =>
      exfalso; rw [hatrb] at hcr; exact hcr
  ·
    rw [abstract_nextNodeLocal_ccert_other (avv codec) crypto codec sp atr d c l
        hatrb hbr hret hcr]
    by_cases hok : (sp.extra.ctxok && ((sp.extra.ctxok && decide
          (AbstractHotStuffRound.ValidContextExtra sp.extra c.unseal_ ∧
          sp.xz.validContext = true ∧
            AbstractHotStuffRound.RetireOk sp.node atr)) ||
          atr.abs.ctxok)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hok), hR]
      show _ = node.second.c.recv
      rcases vote_nextNodeLocal_recv_cases_ok pcall.second.c crypto
          (codecC codec)
          (computeCommitSend st.nodes) st.extra.second.c st.nodes.length st.time
          (transition4 crypto codec tr ctx0 (some q)) node.second.c hk3 hnr3
            (hvok hok) with
        h | ⟨h0, d', ctx', cr, src, lmsg, ps, hb3, hacc⟩
      · exact h
      · exfalso
        apply hcr
        rw [transition4_local crypto codec tr ctx0 q d c l hb] at hb3
        obtain ⟨hdd, hcc, hll⟩ :=
            lockstep4_message_inv codec d _ l d' ctx' cr src lmsg ps hb3
        subst hll
        rw [hdd, hcc] at hacc
        have he : EnumeratedNetwork.transitionEvent crypto atr.base =
            .message lmsg (EnumeratedNetwork.signMessages crypto ps src) := by
              rw [hatrb]; rfl
        rw [he]
        have hok' : InterpretContextOk st := by
          simp only [Bool.and_eq_true] at hok; exact of_decide_eq_true hok.1
        have hpc : node.second.p.vproof = node.second.c.vproof :=
          (hok'.2.2.2.2.1 d hd).2.2.2.2.2.2.2.1
        have hnv : sp.node.vproof = node.second.p.vproof := rfl
        rcases hacc with hacc | hr
        · obtain ⟨m, hm⟩ := decode4_commit codec lmsg hacc.2.1.2.1
          have hph := interpretPhase_commit codec pcall
            (HotStuffRoundAPI.checkViewProof c.unseal_) st d lmsg _ hd hacc
          refine ⟨by simp [hm], by rw [hsp_csend]; exact hacc.1, ?_, ?_, ?_,
            ?_⟩
          · rw [hph_eq, hph]; trivial
          · rw [hph_eq, hph, hsp_csend]; exact hacc.2.2.2.2.2
          · intro hvn
            exfalso
            have hpv : node.second.p.vproof.isSome := by
              rw [hpc]; exact hacc.2.2.1
            rw [hnv] at hvn
            cases hx : node.second.p.vproof
            · rw [hx] at hpv; exact absurd hpv (by simp)
            · rw [hx] at hvn; exact absurd hvn (by simp)
          · show node.second.c.recv.isNone
            rw [h0]; rfl
        · by_cases hv : AbstractRelayedVote.AcceptCertificateHelper
              (codecC codec) (HotStuffRoundAPI.checkViewProof c.unseal_)
              pcall.second.c st.extra.second.c.params st.extra.second.c.priv
              (computeCommitSend st.nodes) st.nodes.length
              st.nodes[d]!.get!.second.c d lmsg
              (EnumeratedNetwork.signMessages crypto ps src)
          · obtain ⟨m, hm⟩ := decode4_commit codec lmsg hv.2.1.2.1
            have hph := interpretPhase_commit codec pcall
              (HotStuffRoundAPI.checkViewProof c.unseal_) st d lmsg _ hd hv
            refine ⟨by simp [hm], by rw [hsp_csend]; exact hv.1, ?_, ?_, ?_,
              ?_⟩
            · rw [hph_eq, hph]; trivial
            · rw [hph_eq, hph, hsp_csend]; exact hv.2.2.2.2.2
            · intro hvn
              exfalso
              have hpv : node.second.p.vproof.isSome := by
                rw [hpc]; exact hv.2.2.1
              rw [hnv] at hvn
              cases hx : node.second.p.vproof
              · rw [hx] at hpv; exact absurd hpv (by simp)
              · rw [hx] at hvn; exact absurd hvn (by simp)
            · show node.second.c.recv.isNone
              rw [h0]; rfl
          obtain ⟨mm, hm⟩ := decode4_commit codec lmsg hr.2.1.1
          have hph := interpretPhase_commit_relayed codec pcall
            (HotStuffRoundAPI.checkViewProof c.unseal_) st d lmsg _ hd hv hr
          refine ⟨by simp [hm], by rw [hsp_csend]; exact hr.1, ?_, ?_, ?_, ?_⟩
          · rw [hph_eq, hph]; trivial
          · rw [hph_eq, hph, hsp_csend]
          · intro hvn
            have hpn : node.second.p.vproof = none := by
              rw [hnv] at hvn; simpa using hvn
            have hcn : node.second.c.vproof = none := by rw [← hpc]; exact hpn
            obtain ⟨-, ⟨hdec, hdc, hfl, hlv, hpf, hcx⟩, -, -⟩ := hr
            have hpf' := hpf.resolve_left (by rw [hcn]; simp)
            have hex : AbstractRelayedVote.DecodeExclusive pcall.second.c :=
              hq4.2.2.2.2.2.2.2.2.2.2.2.1
            have hdn : (pcall.second.c.decode lmsg
                (EnumeratedNetwork.signMessages crypto ps src)).isSome
                    = false := by
              cases h : (pcall.second.c.decode lmsg
                  (EnumeratedNetwork.signMessages crypto ps src)).isSome
              · rfl
              · have := hex lmsg _ h
                rw [Option.isNone_iff_eq_none] at this
                rw [this] at hdc; exact absurd hdc (by simp)
            have hmp : AbstractRelayedVote.messageProof pcall.second.c lmsg
                (EnumeratedNetwork.signMessages crypto ps src) =
                (pcall.second.c.decodeCert lmsg
                  (EnumeratedNetwork.signMessages crypto ps
                      src)).get!.2.2.get! := by
              unfold AbstractRelayedVote.messageProof; simp [hdn]
            have hvp : (avv codec).vproof c.unseal_ sp.extra.priv d lmsg
                (EnumeratedNetwork.signMessages crypto ps src) =
                some (AbstractRelayedVote.messageProof pcall.second.c lmsg
                  (EnumeratedNetwork.signMessages crypto ps src)) := by
              show interpretViewProofHelper codec pcall c.unseal_
                (interpretPrivate st) d lmsg
                (EnumeratedNetwork.signMessages crypto ps src) = _
              unfold interpretViewProofHelper interpretPrivate
              have hen : EntersView (codecC codec)
                  (HotStuffRoundAPI.checkViewProof c.unseal_) pcall.second.c
                  st.extra.second.c.params st.extra.second.c.priv
                  st.nodes.length st.nodes[d]!.get!.second.c d lmsg
                  (EnumeratedNetwork.signMessages crypto ps src) :=
                ⟨by rw [← hnode, hcn]; rfl,
                     Or.inr ⟨hdec, hdc, hfl, by rw [← hnode]; exact hlv, Or.inr hpf', hcx⟩⟩
              simp [hm, hd]
              rw [← getElem!_pos st.nodes d hd.1]
              exact ⟨hd.2, by rw [← hnode]; exact hpn, hen⟩
            refine ⟨by rw [hvp]; rfl, ?_⟩
            rw [hvp, Option.get!_some, hmp]
            exact hpf'.2
          · show node.second.c.recv.isNone
            rw [h0]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hok), hcommit]

theorem allCommitDelivered_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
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

    let refn := @interpretNode M1 M2 M3 M4 P1 P2 P3 P4
    let refst := @interpretExtraState M1 M2 M3 M4 P1 P2 P3 P4
    let reftr := interpretTransition (Nonce := Nonce) pcall0 cparams
    let ast := ProofBuilder.semiInterpretStateExtra codec refst refn st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := reftr crypto codec st tr qy }

    let avv := interpretPrivateCall pcall0
    let anodes' :=
        AbstractHotStuffRound.nextNodes (avv codec) crypto codec ast atr

    AllCommitDelivered st'.nodes ↔
        AbstractHotStuffRound.AllDelivered anodes' := by
  intro pcall spec1 spec2 spec3 spec4 ctx0 st' refn refst reftr ast
      atr avv anodes'
  obtain ⟨hN, -, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr qy
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr qy := hN
  have hlen' :
      st'.nodes.length = st.nodes.length := by rw [hN, nextNodes_length]
  have hval' : ∀ i : Nat, st'.nodes[i]!.isSome = st.nodes[i]!.isSome := by
    intro i; rw [hN, nextNodes_isSome]
  have hast : ∀ i :
      Nat, ast.nodes[i]! = (st.nodes[i]!).map interpretNodeHelper :=
    getElem!_interpretNodes codec st
  have hastl : ast.nodes.length = st.nodes.length :=
      ProofBuilder.semiInterpretNodes_spec _ _ _
  have hatrb : atr.base = tr.base := rfl
  have hfacts : anodes'.length = st.nodes.length ∧
      (∀ i : Nat, anodes'[i]!.isSome = st.nodes[i]!.isSome) ∧
      (∀ i : Nat, i < st.nodes.length → st.nodes[i]!.isSome →
        anodes'[i]!.get!.ccert = st'.nodes[i]!.get!.second.c.recv) := by
    have hsame : anodes' = ast.nodes →
        (∀ i : Nat, st'.nodes[i]! = st.nodes[i]!) →
        anodes'.length = st.nodes.length ∧
        (∀ i : Nat, anodes'[i]!.isSome = st.nodes[i]!.isSome) ∧
        (∀ i : Nat, i < st.nodes.length → st.nodes[i]!.isSome →
          anodes'[i]!.get!.ccert = st'.nodes[i]!.get!.second.c.recv) := by
      intro ha hs
      refine
          ⟨by rw [ha, hastl],
               fun i => by rw [ha, hast, Option.isSome_map], fun i _ hi => ?_⟩
      rw [ha, hast, hs i]
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hi
      rw [hn]; rfl
    have hAeq : anodes' = (match tr.base with
        | .local_ dest ctx _ =>
          if dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome then
            ast.nodes.set dest (some
              (AbstractHotStuffRound.nextNodeLocal (avv codec) crypto codec
              (AbstractHotStuffRound.proxy ctx.unseal_
                (avv codec) crypto ast ast.nodes[dest]!.get!) atr))
          else ast.nodes
        | .global _ => ast.nodes) :=
      AbstractHotStuffRound.nextNodes_old _ _ _ _ _
    rcases hb : tr.base with g | ⟨d, c, l⟩
    · rw [hb] at hAeq
      exact hsame hAeq (fun i => by
        rw [(next_global pcall crypto codec ctx0 st tr qy g hb).1])
    · rw [hb] at hAeq
      by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
      · have hd' : d < ast.nodes.length ∧ ast.nodes[d]!.isSome := by
          rw [hastl, hast, Option.isSome_map]; exact hd
        simp only [hd', and_self, ↓reduceIte] at hAeq
        rw [hAeq]
        refine ⟨by rw [List.length_set, hastl], fun i => ?_, fun i hi hs => ?_⟩
        · by_cases hid : d = i
          · subst hid; rw [getElem!_set_same _ _ _ hd'.1, hd.2]; rfl
          · rw [getElem!_set_other _ _ _ _ hid, hast, Option.isSome_map]
        · by_cases hid : d = i
          · subst hid
            rw [getElem!_set_same _ _ _ hd'.1, Option.get!_some]
            have hn :
                ast.nodes[d]!.get! = interpretNodeHelper st.nodes[d]!.get! := by
              rw [hast]
              obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
              rw [hn]; rfl
            rw [hn]
            exact (commitCert_dest pcall0 crypto cparams codec st tr qy h1 h2 d
                c l hb hd).symm
          · rw [getElem!_set_other _ _ _ _ hid, hast]
            have := nextNodes_getElem!_ne pcall crypto codec ctx0 st tr qy i
                (by rw [hb]; exact hid)
            rw [hN, this]
            obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
            rw [hn]; rfl
      · have hd' : ¬ (d < ast.nodes.length ∧ ast.nodes[d]!.isSome) := by
          rw [hastl, hast, Option.isSome_map]; exact hd
        simp only [hd', ↓reduceIte] at hAeq
        exact hsame hAeq (fun i => by
          rw [hN, nextNodes_noop pcall crypto codec ctx0 st tr qy
              (by rw [hb]; exact hd)])
  obtain ⟨hAl, hAs, hAc⟩ := hfacts
  unfold AllCommitDelivered
  rw [AbstractHotStuffRound.allDelivered_iff]
  constructor
  · intro h i ⟨hi, hs⟩
    rw [hAl] at hi; rw [hAs] at hs
    rw [hAc i hi hs]
    exact h i ⟨by rw [hlen']; exact hi, by rw [hval']; exact hs⟩
  · intro h i ⟨hi, hs⟩
    rw [hlen'] at hi; rw [hval'] at hs
    rw [← hAc i hi hs]
    exact h i ⟨by rw [hAl]; exact hi, by rw [hAs]; exact hs⟩

theorem noneRetired_facts {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4)
    (h1 : ¬ SomeRetired st.nodes) : (LeaderOkC st ↔
        (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome)) ∧
    (LeaderOkA st ↔
        (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome)) ∧
    (AllPreprepareDeliveredU st.nodes ↔ AllPreprepareDelivered st.nodes) ∧
    (AllPrepareDeliveredU st.nodes ↔ AllPrepareDelivered st.nodes) ∧
    (AllPrecommitDeliveredU st.nodes ↔ AllPrecommitDelivered st.nodes) ∧
    (∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome →
      ¬ RetiredAt st.nodes[id]!.get!) := by
  have hn : ∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome →
      ¬ RetiredAt st.nodes[id]!.get! :=
        fun id hid hr => h1 ⟨id, hid.1, hid.2, hr⟩
  refine ⟨⟨fun h => ⟨h.1, h.2.1⟩, fun h =>
    ⟨h.1, h.2, fun hr => hn _ h (Or.inl (by simpa using hr))⟩⟩,
    ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hn _ h⟩⟩,
    ⟨fun h id hid => h id ⟨hid.1, hid.2, hn id hid⟩, fun h id hid => h id
        ⟨hid.1, hid.2.1⟩⟩,
    ⟨fun h id hid => h id ⟨hid.1, hid.2, hn id hid⟩, fun h id hid => h id
        ⟨hid.1, hid.2.1⟩⟩,
    ⟨fun h id hid => h id ⟨hid.1, hid.2, hn id hid⟩, fun h id hid => h id
        ⟨hid.1, hid.2.1⟩⟩, hn⟩

theorem retired_proposed {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4)
    (h1 : Sane st) (h2 : SomeRetired st.nodes)
    (h3 : InterpretContextOkNode st) :
    st.extra.first.send.isSome ∨ ¬ LeaderOkA st := by
  obtain ⟨x, hx1, hx2, hx3⟩ := h2
  by_cases hA : LeaderOkA st
  · left
    have hC : LeaderOkC st := leaderOkA_to_c st hA
    have hni := h1.1 x ⟨hx1, hx2⟩
    have hq : (computePrepareSend st.nodes).isSome →
        st.extra.first.send.isSome := fun hps => by
      obtain ⟨k, hk, hkn, hks⟩ := computePrepareSend_isSome_node st.nodes hps
      have hkp : st.nodes[k]!.get!.second.pp.send.isSome := by
        rw [hks]; exact hps
      exact (h1.1 k ⟨hk, hkn⟩).2.2.2.2.2.2.2.2.2.2.1 ⟨hkp, hC⟩
    rcases hx3 with h | h | h | h
    ·
      have := hni.2.2.2.2.2.2.2.2.2.2.2.1 h
      subst this
      exact absurd (Or.inl h) hA.2.2
    · exact hni.2.2.2.2.2.2.2.2.2.2.1 ⟨hni.2.2.2.2.2.2.2.2.2.2.2.2.1 h, hC⟩
    · exact hq (hni.2.2.2.2.2.2.2.2.2.1 (hni.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h)).1
    · exact hq ((h3 x ⟨hx1, hx2⟩).2.2.2.2.2.2.1
        (hni.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h)).1
  · exact Or.inr hA

theorem sends_causal {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)

    (h1 : Invar crypto codec st) (h2 : InterpretContextOkNode st) :
    ((computeCommitSend st.nodes).isSome →
        (computePrepareSend st.nodes).isSome) ∧
    ((computePrecommitSend st.nodes).isSome →
        (computePrepareSend st.nodes).isSome) ∧
    ((computePrepareSend st.nodes).isSome → (interpretSend st).isSome) := by
  have hni := h1.1
  refine ⟨fun hc => ?_, fun hc => ?_, fun hp => ?_⟩
  · obtain ⟨k, hk, hkn, hks⟩ := computeCommitSend_isSome_node st.nodes hc
    have hcs : st.nodes[k]!.get!.second.c.send.isSome := by rw [hks]; exact hc
    exact ((h2 k ⟨hk, hkn⟩).2.2.2.2.2.2.1 hcs).1
  · obtain ⟨k, hk, hkn, hks⟩ := computePrecommitSend_isSome_node st.nodes hc
    have hcs : st.nodes[k]!.get!.second.p.send.isSome := by rw [hks]; exact hc
    exact ((hni k ⟨hk, hkn⟩).2.2.2.2.2.2.2.2.2.1 hcs).1
  · obtain ⟨k, hk, hkn, hks⟩ := computePrepareSend_isSome_node st.nodes hp
    have hps : st.nodes[k]!.get!.second.pp.send.isSome := by rw [hks]; exact hp
    unfold interpretSend
    dsimp only
    by_cases hs : st.extra.first.send.isSome
    · simp [hs]
    · have hl : ¬ LeaderOkA st := fun ha =>
        hs ((hni k ⟨hk, hkn⟩).2.2.2.2.2.2.2.2.2.2.1 ⟨hps, leaderOkA_to_c st ha⟩)
      simp only [hs, Bool.false_eq_true, ↓reduceIte, hl,
        not_false_eq_true, hp, and_self, Option.isSome_some]

theorem interpretDeadline_some_cases {P1 P2 P3 P4 : Type} (delay : Time)
    (ex : ExtraState P1 P2 P3 P4) (nodes : List (Option Node)) (w : Time)
    (h : interpretDeadline delay ex nodes = some w) :
    ¬ AllCommitDelivered nodes ∧
    (ProtocolDefinitions.leader ex.first.params.leader0 nodes.length
      ex.first.params.view < nodes.length ∧
      nodes[ProtocolDefinitions.leader ex.first.params.leader0 nodes.length
          ex.first.params.view]!.isSome) ∧ ((ex.second.c.deadline = some w) ∨
     (ex.second.c.deadline = none ∧
       ¬ ReadyCommit ex.second.c.params nodes ∧
       ∃ pc, ex.second.p.deadline = some pc ∧ w = pc + (3 * delay + 3) + 1) ∨
     (ex.second.c.deadline = none ∧
       ¬ ReadyCommit ex.second.c.params nodes ∧ ex.second.p.deadline = none ∧
       ¬ ReadyPrecommit ex.second.p.params nodes ∧
       ∃ p, ex.second.pp.deadline = some p ∧
         w = p + 2 * ((3 * delay + 3) + 1)) ∨ (ex.second.c.deadline = none ∧
       ¬ ReadyCommit ex.second.c.params nodes ∧ ex.second.p.deadline = none ∧
       ¬ ReadyPrecommit ex.second.p.params nodes ∧ ex.second.pp.deadline = none ∧
       ¬ ReadyPrepare ex.second.pp.params nodes ∧
       ∃ pp, ex.first.deadline = some pp ∧
         w = pp + 3 * ((3 * delay + 3) + 1))) := by
  unfold interpretDeadline at h
  dsimp only at h
  split_ifs at h with h1 hr h2 h3 h4 h5 h6 h7 h8 h9
  · exact ⟨h1, ⟨h2.1, h2.2.1⟩, Or.inl h⟩
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h5
    rw [hp, Option.get!_some] at h
    exact ⟨h1, ⟨h2.1, h2.2.1⟩, Or.inr (Or.inl
      ⟨by simpa using h3, h4, p, hp, (Option.some.inj h).symm⟩)⟩
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h7
    rw [hp, Option.get!_some] at h
    exact ⟨h1, ⟨h2.1, h2.2.1⟩, Or.inr (Or.inr (Or.inl
      ⟨by simpa using h3, h4, by simpa using h5, h6, p, hp,
        (Option.some.inj h).symm⟩))⟩
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h9
    rw [hp, Option.get!_some] at h
    exact ⟨h1, ⟨h2.1, h2.2.1⟩, Or.inr (Or.inr (Or.inr
      ⟨by simpa using h3, h4, by simpa using h5, h6, by simpa using h7, h8, p,
        hp, (Option.some.inj h).symm⟩))⟩

theorem interpretDeadline_of_c {P1 P2 P3 P4 : Type} (delay : Time)
    (ex : ExtraState P1 P2 P3 P4) (nodes : List (Option Node)) (w : Time)
    (h1 : ¬ AllCommitDelivered nodes) (hnr : ¬ SomeRetired nodes)
    (h2 : ProtocolDefinitions.leader ex.first.params.leader0 nodes.length
      ex.first.params.view < nodes.length ∧
      nodes[ProtocolDefinitions.leader ex.first.params.leader0 nodes.length
          ex.first.params.view]!.isSome) (h3 : ex.second.c.deadline = some w) :
    interpretDeadline delay ex nodes = some w := by
  unfold interpretDeadline
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _
    (eq_false hnr), ite_eq_right_of_eq_false _ _
    (eq_false (not_not.mpr ⟨h2.1, h2.2, fun h => hnr ⟨_, h2.1, h2.2, h⟩⟩)),
    ite_eq_left_of_eq_true _ _ (eq_true (by rw [h3]; rfl)), h3]

theorem interpretDeadline_of_pc {P1 P2 P3 P4 : Type} (delay : Time)
    (ex : ExtraState P1 P2 P3 P4) (nodes : List (Option Node)) (pc : Time)
    (h1 : ¬ AllCommitDelivered nodes) (hnr : ¬ SomeRetired nodes)
    (h2 : ProtocolDefinitions.leader ex.first.params.leader0 nodes.length
      ex.first.params.view < nodes.length ∧
      nodes[ProtocolDefinitions.leader ex.first.params.leader0 nodes.length
          ex.first.params.view]!.isSome) (h3 : ex.second.c.deadline = none)
    (h4 : ¬ ReadyCommit ex.second.c.params nodes) (h5 : ex.second.p.deadline = some pc) :
    interpretDeadline delay ex nodes = some (pc + (3 * delay + 3) + 1) := by
  unfold interpretDeadline
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _
    (eq_false hnr), ite_eq_right_of_eq_false _ _
    (eq_false (not_not.mpr ⟨h2.1, h2.2, fun h => hnr ⟨_, h2.1, h2.2, h⟩⟩)),
    ite_eq_right_of_eq_false _ _ (eq_false (by rw [h3]; simp)),
      ite_eq_right_of_eq_false _ _ (eq_false h4),
    ite_eq_left_of_eq_true _ _ (eq_true (by rw [h5]; rfl)), h5,
      Option.get!_some]

theorem interpretDeadline_of_p {P1 P2 P3 P4 : Type} (delay : Time)
    (ex : ExtraState P1 P2 P3 P4) (nodes : List (Option Node)) (p : Time)
    (h1 : ¬ AllCommitDelivered nodes) (hnr : ¬ SomeRetired nodes)
    (h2 : ProtocolDefinitions.leader ex.first.params.leader0 nodes.length
      ex.first.params.view < nodes.length ∧
      nodes[ProtocolDefinitions.leader ex.first.params.leader0 nodes.length
          ex.first.params.view]!.isSome) (h3 : ex.second.c.deadline = none)
    (h4 : ¬ ReadyCommit ex.second.c.params nodes) (h5 : ex.second.p.deadline = none)
    (h6 : ¬ ReadyPrecommit ex.second.p.params nodes)
    (h7 : ex.second.pp.deadline = some p) : interpretDeadline delay ex nodes =
      some (p + 2 * ((3 * delay + 3) + 1)) := by
  unfold interpretDeadline
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _
    (eq_false hnr), ite_eq_right_of_eq_false _ _
    (eq_false (not_not.mpr ⟨h2.1, h2.2, fun h => hnr ⟨_, h2.1, h2.2, h⟩⟩)),
    ite_eq_right_of_eq_false _ _ (eq_false (by rw [h3]; simp)),
      ite_eq_right_of_eq_false _ _ (eq_false h4),
    ite_eq_right_of_eq_false _ _ (eq_false (by rw [h5]; simp)),
      ite_eq_right_of_eq_false _ _ (eq_false h6),
    ite_eq_left_of_eq_true _ _ (eq_true (by rw [h7]; rfl)), h7,
      Option.get!_some]

theorem interpretDeadline_of_pp {P1 P2 P3 P4 : Type} (delay : Time)
    (ex : ExtraState P1 P2 P3 P4) (nodes : List (Option Node)) (pp : Time)
    (h1 : ¬ AllCommitDelivered nodes) (hnr : ¬ SomeRetired nodes)
    (h2 : ProtocolDefinitions.leader ex.first.params.leader0 nodes.length
      ex.first.params.view < nodes.length ∧
      nodes[ProtocolDefinitions.leader ex.first.params.leader0 nodes.length
          ex.first.params.view]!.isSome) (h3 : ex.second.c.deadline = none)
    (h4 : ¬ ReadyCommit ex.second.c.params nodes) (h5 : ex.second.p.deadline = none)
    (h6 : ¬ ReadyPrecommit ex.second.p.params nodes) (h7 : ex.second.pp.deadline = none)
    (h8 : ¬ ReadyPrepare ex.second.pp.params nodes)
    (h9 : ex.first.deadline = some pp) : interpretDeadline delay ex nodes =
      some (pp + 3 * ((3 * delay + 3) + 1)) := by
  unfold interpretDeadline
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _
    (eq_false hnr), ite_eq_right_of_eq_false _ _
    (eq_false (not_not.mpr ⟨h2.1, h2.2, fun h => hnr ⟨_, h2.1, h2.2, h⟩⟩)),
    ite_eq_right_of_eq_false _ _ (eq_false (by rw [h3]; simp)),
      ite_eq_right_of_eq_false _ _ (eq_false h4),
    ite_eq_right_of_eq_false _ _ (eq_false (by rw [h5]; simp)),
      ite_eq_right_of_eq_false _ _ (eq_false h6),
    ite_eq_right_of_eq_false _ _ (eq_false (by rw [h7]; simp)),
      ite_eq_right_of_eq_false _ _ (eq_false h8),
    ite_eq_left_of_eq_true _ _ (eq_true (by rw [h9]; rfl)), h9,
      Option.get!_some]

theorem interpretDeadline_none {P1 P2 P3 P4 : Type} (delay : Time)
    (ex : ExtraState P1 P2 P3 P4) (nodes : List (Option Node))
    (h : AllCommitDelivered nodes ∨
      ¬ (ProtocolDefinitions.leader ex.first.params.leader0 nodes.length
      ex.first.params.view < nodes.length ∧
      nodes[ProtocolDefinitions.leader ex.first.params.leader0 nodes.length
          ex.first.params.view]!.isSome) ∨
      (ex.second.c.deadline = none ∧ ex.second.p.deadline = none ∧
        ex.second.pp.deadline = none ∧ ex.first.deadline = none)) :
    interpretDeadline delay ex nodes = none := by
  cases hx : interpretDeadline delay ex nodes with
  | none => rfl
  | some w =>
    obtain ⟨h1, h2, h3⟩ := interpretDeadline_some_cases delay ex nodes w hx
    rcases h with h | h | ⟨hc, hpc, hp, hpp⟩
    · exact absurd h h1
    · exact absurd h2 h
    · rcases h3 with h3 | ⟨-, -, p, hp', -⟩ | ⟨-, -, -, -, p, hp', -⟩ |
          ⟨-, -, -, -, -, -, p, hp', -⟩
      · rw [hc] at h3; cases h3
      · rw [hpc] at hp'; cases hp'
      · rw [hp] at hp'; cases hp'
      · rw [hpp] at hp'; cases hp'

theorem preprepare_nextExtra_send_new {Private : Type}
    (ex : _root_.AbstractPreprepare.ExtraState Private)
    (stable : Bool) (time delay : Time) (delivered' : Bool)
    (deadline : Option Time) (interrupt : PreprepareAPI.InterruptQ)
    (retiring leaderRetiring : Bool) (hlr : leaderRetiring = false)
    (v : ViewValue) (pf : ViewProof) (oc : Option ValueCertificate)
    (hi : interrupt () = .send v pf oc) :
    (_root_.AbstractPreprepare.nextExtra ex stable time delay true
      delivered' deadline
      interrupt retiring leaderRetiring).send = some (v, pf) := by
  unfold _root_.AbstractPreprepare.nextExtra
  dsimp only
  rw [hi]
  split_ifs <;> first | rfl | simp_all

theorem preprepare_nextExtra_send_keep {Private : Type}
    (ex : _root_.AbstractPreprepare.ExtraState Private)
    (stable : Bool) (time delay : Time) (delivered' : Bool)
    (deadline : Option Time) (interrupt : PreprepareAPI.InterruptQ)
    (retiring leaderRetiring : Bool) (hlr : leaderRetiring = false) :
    (_root_.AbstractPreprepare.nextExtra ex stable time delay false
      delivered' deadline
      interrupt retiring leaderRetiring).send = ex.send := by
  unfold _root_.AbstractPreprepare.nextExtra
  dsimp only
  split_ifs <;> first | rfl | simp_all

section SendFacts
variable {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (q : Query) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)

theorem interruptTransitionOk_local_iff (leader : NodeID) (leaderok : Bool)
    (ex : _root_.AbstractPreprepare.ExtraState P1)
    (hb : tr.base = .local_ d c l) :
    _root_.AbstractPreprepare.InterruptTransitionOk leader leaderok ex
      (transition1 crypto codec tr ctx0 (some q)) ↔
    (l = .interrupt ∧ leaderok = true ∧ d = leader ∧ ex.send.isNone ∧
      ∃ v pf oc, c.interrupt () = .send v pf oc) := by
  unfold _root_.AbstractPreprepare.InterruptTransitionOk
  rw [transition1_local crypto codec tr ctx0 q d c l hb]
  have he : EnumeratedNetwork.transitionEvent crypto tr.base =
    EnumeratedNetwork.transitionEvent crypto
    (EnumeratedNetwork.Transition.local_ d c l : EnumeratedNetwork.Transition
        HotStuffRoundAPI.Context Nonce) := by
    rw [hb]
  rw [he]
  cases l with
  | interrupt =>
    simp only [AbstractProtocol2Sum.lockstep1,
      HotStuffRoundImplementation.context,
      HotStuffRoundImplementation.preprepareContext,
          EnumeratedNetwork.transitionEvent,
      HotStuffRoundImplementation.preprepareInterrupt, true_and]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, ?_⟩
      revert h4
      cases hx : c.interrupt () with
      | send v pf oc => intro _; exact ⟨v, pf, oc, rfl⟩
      | _ => intro h; exact h.elim
    · rintro ⟨h1, h2, h3, v, pf, oc, hx⟩
      exact ⟨h1, h2, h3, by rw [hx]; trivial⟩
  | timeout t =>
    simp only [AbstractProtocol2Sum.lockstep1]
    constructor
    · rintro ⟨h, -⟩; exact h.elim
    · rintro ⟨h, -⟩; cases h
  | message cr src msg ps =>
    simp only [AbstractProtocol2Sum.lockstep1,
      HotStuffRoundImplementation.context,
      HotStuffRoundImplementation.preprepareContext,
          EnumeratedNetwork.transitionEvent]
    rcases hdec : codec.dec msg with _ | m | m <;>
      simp [HotStuffRoundImplementation.preprepareInterrupt]

theorem preprepareInterrupt_local (hb : tr.base = .local_ d c .interrupt)
    (v : ViewValue) (pf : ViewProof) (oc : Option ValueCertificate)
    (hi : c.interrupt () = .send v pf oc) :
    HotStuffRoundImplementation.preprepareInterrupt c
      (EnumeratedNetwork.transitionEvent crypto
          (transition1 crypto codec tr ctx0 (some q)).base) () =
      .send v pf oc := by
  rw [transition1_local crypto codec tr ctx0 q d c _ hb]
  simp only [AbstractProtocol2Sum.lockstep1, EnumeratedNetwork.transitionEvent,
    HotStuffRoundImplementation.preprepareInterrupt, hi]

theorem fresh_prepare_send_dest (hb : tr.base = .local_ d c l)
    (v : ViewValue) (h0 : st.nodes[d]!.get!.second.pp.send = none)
    (hk : ¬ AbstractRelayedVote.Broken st.extra.second.pp
      st.nodes[d]!.get!.second.pp (transition2 crypto codec tr ctx0 (some q)))
    (hnr : ¬ AbstractRelayedVote.Retiring st.time
        (transition2 crypto codec tr ctx0 (some q)))
    (h : (AbstractRelayedVote.nextNodeLocal
      (applyCodec pcall0 codec).second.pp crypto
      (codecP codec) (computePrepareSend st.nodes) st.extra.second.pp
        st.nodes.length st.time (transition2 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.second.pp).send = some v) :
    ¬ c.stopped () ∧ (q.first.nowSendableMessage c.unseal_ ()).isSome ∧
    v = (q.first.nowSendableMessage c.unseal_ ()).get!.1 ∧
    c.mayVote (q.first.nowSendableMessage c.unseal_ ()).get!.2.2 = true := by
  obtain ⟨d', ctx2, pf, hb2, hi⟩ :=
      vote_nextNodeLocal_send_fresh _ _ _ _ _ _ _ _ _ hk hnr v h0 h
  rw [transition2_local crypto codec tr ctx0 q d c l hb] at hb2
  obtain ⟨l1, hl1, -⟩ :=
    sumLockstep2_local codec d (HotStuffRoundImplementation.context codec
    (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
  obtain ⟨l2, hl2, -⟩ := lockstep1_local (AbstractProtocol2Sum.codec2 codec) d
      (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c).second l1
  simp only [hl1, hl2, EnumeratedNetwork.Transition.local_.injEq] at hb2
  obtain ⟨-, rfl, -⟩ := hb2
  change HotStuffRoundImplementation.prepareInterruptHelper q c
    (EnumeratedNetwork.transitionEvent crypto tr.base) = _ at hi
  unfold HotStuffRoundImplementation.prepareInterruptHelper at hi
  split at hi
  · exact absurd hi (interruptWake_not_send _ _ _ _)
  · simp only at hi
    split at hi
    · simp at hi
    · split at hi
      · rename_i hst
        split at hi
        · rename_i val ocert pay heq
          split at hi
          · rename_i hmv
            simp only [EphemeralVoteAPI.InterruptR.send.injEq] at hi
            rw [heq]; exact ⟨by simpa using hst, rfl, hi.1.symm, hmv⟩
          · simp at hi
        · simp at hi
      · simp at hi

end SendFacts

private theorem nextDeadline_le_old {Private : Type} (pstable' : Bool)
    (time delay w : Time) (send : Option ViewValue) (delivered' : Bool)
    (tr : AbstractRelayedVote.ExtraTransition Private) (hs : send.isSome = true)
    (h : (AbstractRelayedVote.nextDeadline pstable' time delay (some w) send
      false delivered' tr).isSome = true) :
    (AbstractRelayedVote.nextDeadline pstable' time delay (some w) send
      false delivered' tr).get! ≤ w := by
  unfold AbstractRelayedVote.nextDeadline at h ⊢
  by_cases c1 : delivered' = true
  · simp [c1] at h
  simp only [c1, hs, Option.isSome_some, Bool.and_false, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases c2 : pstable' = true
  · simp only [c2, ↓reduceIte]
    split_ifs with c
    · exact c.2.2
    · exact Nat.le_refl _
  simp only [c2, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases c4 : tr.deadline.isSome = true
  · simp only [c4, ↓reduceIte] at h ⊢
    generalize (if AbstractRelayedVote.ValidAcquireDeadline time delay tr then
      tr.deadline.get! else time) = t0
    split_ifs with c5
    · exact Nat.le_refl _
    · exact Nat.le_of_not_lt (fun hlt => c5 ⟨trivial, hlt⟩)
  · simp [c4] at h

theorem vote_nextExtra_deadline_le {Private : Type}
    (certx : Private → ValueCertificate → Option ViewValue)
    (stable : Bool) (time delay : Time)
    (ex : AbstractRelayedVote.ExtraState Private)
    (validContext ctxstep perturb : Bool) (send send' : Option ViewValue)
    (delivered' retiring latchbreak leaderHonest certok : Bool)
    (tr : AbstractRelayedVote.ExtraTransition Private)
    (hc : ex.ctxok = true) (hr : retiring = false) (hs : send.isSome)
    (hd : ex.deadline.isSome) (h' :
      (AbstractRelayedVote.nextExtra certx stable time delay ex validContext
      ctxstep perturb send send' delivered' retiring latchbreak leaderHonest
        certok tr).deadline.isSome) :
    (AbstractRelayedVote.nextExtra certx stable time delay ex validContext
      ctxstep perturb send
      send' delivered' retiring latchbreak leaderHonest certok tr).deadline.get! ≤
        ex.deadline.get! := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hd
  have hn : (send.isNone && send'.isSome && leaderHonest) = false := by
    cases send <;> simp_all
  revert h'
  unfold AbstractRelayedVote.nextExtra
  dsimp only
  rw [hn, hc, hw, hr]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
  split_ifs
  all_goals first
    | (intro h; simp at h)
    | exact nextDeadline_le_old _ _ _ _ _ _ _ hs

theorem preprepare_nextExtra_deadline_keep {Private : Type}
    (ex : _root_.AbstractPreprepare.ExtraState Private)
    (stable : Bool) (time delay : Time) (delivered' : Bool)
    (deadline : Option Time) (interrupt : PreprepareAPI.InterruptQ)
    (retiring leaderRetiring : Bool) (hr : retiring = false)
    (hlr : leaderRetiring = false)
    (hst : stable = true) (hdl : delivered' = false) (hd : ex.deadline.isSome) :
    (_root_.AbstractPreprepare.nextExtra ex stable time delay false
      delivered' deadline
      interrupt retiring leaderRetiring).deadline = ex.deadline := by
  unfold _root_.AbstractPreprepare.nextExtra
  subst hst hdl
  dsimp only
  simp [hd, hr, hlr]

theorem preprepare_nextExtra_deadline_new {Private : Type}
    (ex : _root_.AbstractPreprepare.ExtraState Private)
    (stable : Bool) (time delay : Time) (delivered' : Bool)
    (deadline : Option Time) (interrupt : PreprepareAPI.InterruptQ)
    (retiring leaderRetiring : Bool) (hlr : leaderRetiring = false)
    (v : ViewValue) (pf : ViewProof) (oc : Option ValueCertificate)
    (hst : stable = true) (hdl : delivered' = false)
    (hi : interrupt () = .send v pf oc) :
    (_root_.AbstractPreprepare.nextExtra ex stable time delay true
      delivered' deadline
      interrupt retiring leaderRetiring).deadline = some (time + delay) := by
  unfold _root_.AbstractPreprepare.nextExtra
  subst hst hdl
  dsimp only
  rw [hi]
  simp [hlr]

theorem unanimousPrecommit_allPrepareDelivered {P1 P2 P3 P4 : Type}
    (st : State P1 P2 P3 P4)
    (hni : NodesInvar st) (h : (computePrecommitSend st.nodes).isSome ∧
      UnanimousPrecommit st.nodes (computePrecommitSend st.nodes).get!) :
    AllPrepareDeliveredU st.nodes := by
  intro i ⟨hi, hs, hr⟩
  exact ((hni i ⟨hi, hs⟩).2.2.2.2.2.2.2.2.1 hr (h.2 i ⟨hi, hs⟩).1).1

theorem unanimousCommit_allPrecommitDelivered {P1 P2 P3 P4 : Type}
    (st : State P1 P2 P3 P4)
    (hni : InterpretContextOkNode st) (h : (computeCommitSend st.nodes).isSome ∧
      UnanimousCommit st.nodes (computeCommitSend st.nodes).get!) :
    AllPrecommitDeliveredU st.nodes := by
  intro i ⟨hi, hs, hr⟩
  exact ((hni i ⟨hi, hs⟩).2.2.2.2.2.1 hr (h.2 i ⟨hi, hs⟩).1).1

theorem unanimousPrepare_allPreprepareDelivered {P1 P2 P3 P4 : Type}
    (st : State P1 P2 P3 P4)
    (hni : NodesInvar st) (h : (computePrepareSend st.nodes).isSome ∧
      UnanimousPrepare st.nodes (computePrepareSend st.nodes).get!) :
    AllPreprepareDeliveredU st.nodes := by
  intro i ⟨hi, hs, hr⟩
  exact ((hni i ⟨hi, hs⟩).2.2.2.2.2.2.2.1 hr (h.2 i ⟨hi, hs⟩).1).1

theorem allPrepareDelivered_nextNodes {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query)
    (hpc : st.extra.second.pp.ctxok) (hS : Sane st) (hl : LatchStep st tr)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome →
      ∃ q, qy = some q ∧ AbstractRelayedVote.ContextStepOk
        st.nodes[d]!.get!.second.pp (transition2 crypto codec tr ctx0 qy))
    (hnrs : ¬ RetiringStep st tr) (h : AllPrepareDelivered st.nodes) :
    AllPrepareDelivered (nextNodes crypto codec ctx0 pcall st tr qy) := by
  intro i ⟨hi, hsi⟩
  rw [nextNodes_length] at hi
  rw [nextNodes_isSome] at hsi
  rcases nextNodes_getElem! pcall crypto codec ctx0 st tr qy
      i with he | ⟨c', l', hb, hd1, hd2, he⟩
  · rw [he]; exact h i ⟨hi, hsi⟩
  · obtain ⟨q, rfl, hcs⟩ := hq i c' l' hb ⟨hd1, hd2⟩
    rw [he]
    exact vote_nextNodeLocal_recv _ _ _ _ _ _ _ _ _
      (not_broken_children crypto codec st tr ctx0 q i c' l' hS hl
          hb ⟨hd1, hd2⟩).1
      (fun h' => hnrs
          ((transition2_retiring crypto codec tr ctx0 q i c' l' st hb).1 h'))
        hpc hcs
      (h i ⟨hi, hsi⟩)

theorem allPrecommitDelivered_nextNodes {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query)
    (hpc : st.extra.second.p.ctxok) (hS : Sane st) (hl : LatchStep st tr)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome →
      ∃ q, qy = some q ∧ AbstractRelayedVote.ContextStepOk
        st.nodes[d]!.get!.second.p (transition3 crypto codec tr ctx0 qy))
    (hnrs : ¬ RetiringStep st tr) (h : AllPrecommitDelivered st.nodes) :
    AllPrecommitDelivered (nextNodes crypto codec ctx0 pcall st tr qy) := by
  intro i ⟨hi, hsi⟩
  rw [nextNodes_length] at hi
  rw [nextNodes_isSome] at hsi
  rcases nextNodes_getElem! pcall crypto codec ctx0 st tr qy
      i with he | ⟨c', l', hb, hd1, hd2, he⟩
  · rw [he]; exact h i ⟨hi, hsi⟩
  · obtain ⟨q, rfl, hcs⟩ := hq i c' l' hb ⟨hd1, hd2⟩
    rw [he]
    exact vote_nextNodeLocal_recv _ _ _ _ _ _ _ _ _
      (not_broken_children crypto codec st tr ctx0 q i c' l' hS hl
          hb ⟨hd1, hd2⟩).2.1
      (fun h' => hnrs
          ((transition3_retiring crypto codec tr ctx0 q i c' l' st hb).1 h'))
        hpc hcs
      (h i ⟨hi, hsi⟩)

theorem honest_send_iff {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall (Private P1 P2 P3 P4))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (n : AbstractHotStuffRound.Node)
    (atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce)
    (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
        (hb : atr.base = .local_ d c l) :
    AbstractHotStuffRound.HonestSendTransitionOk
      (AbstractHotStuffRound.proxy c.unseal_ pcall crypto
        (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st)
        n) atr ↔ (l = .interrupt ∧ d = leader st ∧ LeaderOkA st ∧
        (interpretSend st).isNone ∧ ∃ v pf oc, c.interrupt () =
          .send v pf oc) := by
  unfold AbstractHotStuffRound.HonestSendTransitionOk
  rw [hb, proxy_leaderok]
  have hLa : AbstractHotStuffRound.leader
      (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
          interpretNode st).extra.params
      (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
          interpretNode st).nodes.length =
      leader st := abstract_leader_interpret codec st
  simp only [AbstractHotStuffRound.proxy_old]
  rw [hLa]
  simp only [decide_eq_true_eq]
  have hs : (ProofBuilder.semiInterpretStateExtra codec
    interpretExtraState interpretNode st).extra.send = interpretSend st := rfl
  rw [hs]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨by cases l <;> first | rfl | exact h1.elim, h2, h3, h4, ?_⟩
    revert h5
    cases c.interrupt () with
    | send v pf oc => intro _; exact ⟨v, pf, oc, rfl⟩
    | _ => intro h; exact h.elim
  · rintro ⟨rfl, h2, h3, h4, v, pf, oc, h5⟩
    exact ⟨trivial, h2, h3, h4, by rw [h5]; trivial⟩

theorem interpretSend_proof {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) :
    ((interpretSend st).isSome = true ∧
      (interpretSend st).get!.2.isSome = true) ↔
      st.extra.first.send.isSome = true := by
  unfold interpretSend
  dsimp only
  by_cases h : st.extra.first.send.isSome
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; simp [h]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    split <;> simp [h]

theorem interpretSend_none_pp {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4)
    (h : (interpretSend st).isNone) : st.extra.first.send = none := by
  cases hx : st.extra.first.send with
  | none => rfl
  | some _ =>
    unfold interpretSend at h
    simp [hx] at h

theorem interpretSend_none_of {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4)
    (h1 : st.extra.first.send = none)
    (h2 : LeaderOkA st) : interpretSend st = none := by
  unfold interpretSend
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [h1])),
    ite_eq_right_of_eq_false _ _ (eq_false (fun h => h.1 h2))]

theorem abstract_nextBase_deadline {Private Message Nonce : Type}
    (pcall0 : Codec.Bytes Message → AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHotStuffRound.State Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce) :
    (AbstractHotStuffRound.nextBase (pcall0 codec) crypto codec
      st tr).deadline =
      match tr.base with
      | .global _ => st.extra.deadline
      | .local_ dest ctx _ =>
        if dest < st.nodes.length ∧ st.nodes[dest]!.isSome then
          (AbstractHotStuffRound.nextExtra (pcall0 codec) crypto codec
            (AbstractHotStuffRound.proxy ctx.unseal_
              (pcall0 codec) crypto st st.nodes[dest]!.get!)
            (AbstractHotStuffRound.summarize
              (AbstractHotStuffRound.nextNodes (pcall0 codec) crypto codec
                  st tr) ctx.unseal_)
            tr).deadline
        else st.extra.deadline := by
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · simp only [AbstractHotStuffRound.nextBase_old, hb]
  · simp only [AbstractHotStuffRound.nextBase_old, hb]
    by_cases h1 : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · simp only [h1, not_true_eq_false, ↓reduceIte, and_self]
    · simp only [h1, not_false_eq_true, ↓reduceIte]

private theorem nextDeadline_eq_witness (D W : Option Time)
    (stable : Bool) (time delay : Time) (delivered' pstable ps : Bool)
    (dsend : Option ViewValue) (newsend : Bool) (hdl : delivered' = false)
    (P2 : dsend.isSome = true → D.isSome = true → ps = true →
      ∃ w, W = some w ∧ ((time ≤ w ∧ w ≤ D.get!) ∨ w = D.get!))
    (P3 : stable = true → newsend = true →
      AbstractHotStuffRound.ValidAcquireDeadline W time delay)
    (P4 : dsend.isNone = true → ¬ newsend = true → W = none)
    (P5 : ∀ w, W = some w →
      AbstractHotStuffRound.ValidAcquireDeadline W time delay ∧
      ¬ (D.isSome = true ∧ D.get! < w)) :
    W = AbstractHotStuffRound.nextDeadline D W stable time delay delivered'
      true pstable ps dsend newsend := by
  subst hdl
  unfold AbstractHotStuffRound.nextDeadline
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases W with _ | w
  ·
    have h2 : ¬ (dsend.isSome = true ∧ D.isSome = true ∧ ps = true) :=
        fun h => by
      obtain ⟨w, hw, -⟩ := P2 h.1 h.2.1 h.2.2
      cases hw
    have h3 : ¬ (stable = true ∧ newsend = true) := fun h => by
      have := (P3 h.1 h.2).1
      cases this
    simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte]
    split_ifs with b2 b4
    · exact absurd ⟨b2.1, b2.2.1, b2.2.2.1⟩ h2
    · exact absurd ⟨b4.1, b4.2.2⟩ h3
    all_goals rfl
  · obtain ⟨hv, hlt⟩ := P5 w rfl
    split_ifs with b2 b3 b4 b5 b6 b7
    all_goals first
      | rfl
      | exact absurd b7 hlt
      | (cases P4 b5.1 b5.2)
      | (obtain ⟨_, hw, hor⟩ := P2 b2.1 b2.2.1 b2.2.2.1
         cases hw
         rcases hor with h | h
         · exact absurd ⟨rfl, h⟩ b3
         · rw [h])

theorem interpretDeadline_some_nr {P1 P2 P3 P4 : Type} (delay : Time)
    (ex : ExtraState P1 P2 P3 P4) (nodes : List (Option Node)) (w : Time)
    (h : interpretDeadline delay ex nodes = some w) : ¬ SomeRetired nodes := by
  intro hsr
  have : interpretDeadline delay ex nodes = none := by
    unfold interpretDeadline; simp only [hsr, ↓reduceIte]; split_ifs <;> rfl
  rw [this] at h; cases h

theorem nextExtra_local_pp_retiring_le {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (nodes' : List (Option Node)) (d : Nat)
    (c : HotStuffRoundAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hne : d ≠ leader st) (hrs : RetiringStep st tr) :
    let ex' := (nextExtra crypto codec ctx0 pcall st tr (some q) nodes').first
    ex'.deadline.isSome → st.extra.first.deadline.isSome →
      ex'.deadline.get! ≤ st.extra.first.deadline.get! := by
  intro ex'
  have hex : ex' = _ := congrArg JoinProgram2Sum.X2.first
    (nextExtra_local pcall crypto codec ctx0 st tr q nodes' d c l h hd)
  clear_value ex'
  subst hex
  dsimp only
  have hni : ¬ _root_.AbstractPreprepare.InterruptTransitionOk (leader st)
      (decide (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome))
        st.extra.first
      (transition1 crypto codec tr ctx0 (some q)) := fun hh =>
    hne ((interruptTransitionOk_local_iff crypto codec ctx0 tr q d c l _ _ _
        h).mp hh).2.2.1
  have hnl : ¬ (_root_.AbstractPreprepare.Retiring st.time
      (transition1 crypto codec tr ctx0 (some q)) ∧
      d = leader st) := fun hh => hne hh.2
  have hr1 : _root_.AbstractPreprepare.Retiring st.time
      (transition1 crypto codec tr ctx0 (some q)) :=
    (transition1_retiring crypto codec tr ctx0 q d c l st h).2 hrs
  unfold _root_.AbstractPreprepare.nextExtra
  simp only [decide_eq_false hni, decide_eq_false hnl, decide_eq_true hr1,
    Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
  intro h1 h2
  split_ifs at h1 ⊢ <;> simp_all

theorem reachable_nextExtra_deadline_retiring
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (h1 : Invar crypto codec st) (h2 : LatchStep st tr)
    (h3 : InterpretContextOk st)
    (h4 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => False)
    (h5 : match tr.base with
      | .local_ _ ctx l =>
        ctx.retire () = true ∧
            (match l with | .timeout t => t ≤ st.time | _ => True)
      | .global _ => True)
    (h6 : match tr.base with
      | .local_ _ ctx _ =>
        AbstractHotStuffRound.ValidContextExtra
          (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
              interpretNode st).extra
          ctx.unseal_
      | .global _ => True)
    (h7 : match tr.base with
      | .local_ _ ctx _ =>
        AbstractHotStuffRound.ValidContextNodes
          (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
              interpretNode st).nodes
          ctx.unseal_
      | .global _ => True)
    (h8 :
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

    let refn := @interpretNode M1 M2 M3 M4 P1 P2 P3 P4
    let refst := @interpretExtraState M1 M2 M3 M4 P1 P2 P3 P4
    let reftr := interpretTransition (Nonce := Nonce) pcall0 cparams
    let ast := ProofBuilder.semiInterpretStateExtra codec refst refn st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := reftr crypto codec st tr qy }

    let avv := interpretPrivateCall pcall0

    (interpretExtraState codec st').deadline =
      (AbstractHotStuffRound.nextBase (avv codec) crypto codec ast
          atr).deadline := by
  intro pcall spec1 spec2 spec3 spec4 ctx0 st' refn refst reftr ast atr avv
  show interpretDeadline st'.delay st'.extra st'.nodes = _
  rw [abstract_nextBase_deadline]
  have hatr : atr.base = tr.base := rfl
  have hW :
      atr.abs.deadline = interpretDeadline st'.delay st'.extra st'.nodes := rfl
  rw [hatr]
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h4; exact h4.elim
  rw [hb] at h4 h5 h6 h7
  have hd := h4
  have hvalid := interpretNodes_valid codec st d
  have hd' : d < ast.nodes.length ∧ ast.nodes[d]!.isSome := hvalid.mpr hd
  dsimp only
  simp only [hd', and_self, ↓reduceIte]
  unfold AbstractHotStuffRound.nextExtra
  rw [hatr, hb]
  dsimp only
  set sp := AbstractHotStuffRound.proxy c.unseal_ (avv codec) crypto ast
    ast.nodes[d]!.get!
    with hsp
  have hLsp : AbstractHotStuffRound.leader sp.extra.params sp.size =
      leader st := abstract_leader_interpret codec st
  by_cases hG : (sp.extra.ctxok && decide
      (AbstractHotStuffRound.ValidContextExtra sp.extra
      c.unseal_ ∧ sp.xz.validContext = true ∧
        AbstractHotStuffRound.RetireOk sp.node atr)) = true
  swap
  · simp only [Bool.eq_false_iff.mpr hG, Bool.not_false, ↓reduceIte]
    exact hW.symm
  simp only [hG, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hRet : AbstractHotStuffRound.Retiring sp.time atr := by
    unfold AbstractHotStuffRound.Retiring; rw [hatr, hb]; exact h5
  simp only [hRet, ↓reduceIte]
  have hspD :
      sp.extra.deadline = interpretDeadline st.delay st.extra st.nodes := rfl
  have hspT : sp.time = st.time := rfl
  have hspY : sp.delay = st.delay := rfl
  rw [hspD, hspT, hspY, hW]
  have hs : Sane st := h1
  obtain ⟨q, hq, -, -, -, -⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h8 hb hd
  subst hq
  have hqs := queryValidity_some crypto codec _ st tr.base (some q) h8
  have SD := sends_durable_core pcall crypto codec ctx0 st tr (some q) hs h2 hqs
  have hrs : RetiringStep st tr := by unfold RetiringStep; rw [hb]; exact h5
  have hinv' : Invar crypto codec st' :=
    reachable_invar_next pcall0 crypto cparams codec st tr _ h1 h2 h8
  have hok' : InterpretContextOk st' :=
    reachable_context_ok_next_aux pcall0 crypto cparams codec st
      tr _ h1 h2 h3 h8 (by rw [hb]; exact fun _ => ⟨h6, h7⟩)
  obtain ⟨-, hvp, hvpc⟩ := concrete_validContext pcall0 crypto cparams codec st
    tr q (EnumeratedNetwork.transitionEvent crypto tr.base)
        (by rw [hb]; trivial)
      (by rw [hb]; exact ⟨h6, h7⟩) h1
  simp only [hb] at hvp hvpc
  have hcs := vote_contextStepOk_local pcall0 crypto cparams codec st tr q d c
    l h1.2.2.2.2.1 h2 h8 hb
  obtain ⟨hN, hE, hDy⟩ :=
      next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr (some q) :=
      hN
  replace hDy : st'.delay = st.delay := hDy
  obtain ⟨hTm, -⟩ :=
      next_local_time pcall crypto codec ctx0 st tr (some q) d c l hb
  replace hTm : st'.time = st.time := hTm
  have hVp := (nextExtra_local_vote pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd hs h2
      hcs.1).2.2.2.2 hrs
  have hVpc := (nextExtra_local_vote_pc pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd h3.2.2.1
      (hcs.2.1 hvp)).2 hrs
  have hVc := (nextExtra_local_vote_c pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd h3.2.2.2.1
      (hcs.2.2 h3.2.2.1 hvpc)).2 hrs
  obtain ⟨x1, -⟩ := nextExtra_local_pp_send pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
  have hle := nextExtra_local_pp_retiring_le pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
  rw [← hE] at hVp hVpc hVc x1 hle
  obtain ⟨-, -, -, -, hlen, hL⟩ :=
      leader_next pcall crypto codec ctx0 st tr (some q)
  replace hlen : st'.nodes.length = st.nodes.length := hlen
  replace hL : leader st' = leader st := hL
  have hlv' : (leader st' < st'.nodes.length ∧ st'.nodes[leader st']!.isSome) ↔
      (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome) := by
    rw [hL, hlen, hN, nextNodes_isSome]
  have hpd := h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hppd' := hinv'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpd' := hinv'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcdl := h3.2.2.2.2.2
  have hcdl' : InterpretContextOkDeadline st' := hok'.2.2.2.2.2
  unfold InterpretContextOkDeadline at hcdl hcdl'
  have hUC : ((computeCommitSend st.nodes).isSome ∧
      UnanimousCommit st.nodes (computeCommitSend st.nodes).get!) →
      ((computeCommitSend st'.nodes).isSome ∧
      UnanimousCommit st'.nodes (computeCommitSend st'.nodes).get!) :=
    unanimousCommit_next pcall crypto codec ctx0 st tr (some q) hs h2 hqs
  have hUPC : ((computePrecommitSend st.nodes).isSome ∧
      UnanimousPrecommit st.nodes (computePrecommitSend st.nodes).get!) →
      ((computePrecommitSend st'.nodes).isSome ∧
      UnanimousPrecommit st'.nodes (computePrecommitSend st'.nodes).get!) :=
    unanimousPrecommit_next pcall crypto codec ctx0 st tr (some q) hs h2 hqs
  have hUP : ((computePrepareSend st.nodes).isSome ∧
      UnanimousPrepare st.nodes (computePrepareSend st.nodes).get!) →
      ((computePrepareSend st'.nodes).isSome ∧
      UnanimousPrepare st'.nodes (computePrepareSend st'.nodes).get!) :=
    unanimousPrepare_next pcall crypto codec ctx0 st tr (some q) hs h2 hqs
  cases hLw : interpretDeadline st'.delay st'.extra st'.nodes with
  | none => split_ifs <;> rfl
  | some w =>
  have hnr' : ¬ SomeRetired st'.nodes := interpretDeadline_some_nr _ _ _ _ hLw
  have hnr : ¬ SomeRetired st.nodes := fun h => hnr' (SD.2.2.2.2.2.2.2.1 h)
  obtain ⟨-, hlvw, hcases⟩ := interpretDeadline_some_cases _ _ _ _ hLw
  have hlv : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome :=
      hlv'.mp hlvw
  obtain ⟨-, nA, -, -, -, -⟩ := noneRetired_facts st hnr
  have hla : LeaderOkA st := nA.2 hlv
  have hdl : d ≠ leader st := by
    intro hdl
    obtain ⟨hdr, -⟩ :=
      nextNodes_dest_retired pcall crypto codec ctx0 st tr q d c l hs h2 hb hd
    obtain ⟨-, -, hp', hpc', hc'⟩ := hdr hrs
    have hnRd : ¬ RetiredAt
        (nextNodes crypto codec ctx0 pcall st tr (some q))[d]!.get! := by
      rw [← hN]; exact fun h => hnr' ⟨d, by rw [hlen]; exact hd.1,
        by rw [hN, nextNodes_isSome]; exact hd.2, h⟩
    have hpn : st.nodes[d]!.get!.second.pp.send = none := by
      cases hx : st.nodes[d]!.get!.second.pp.send with
      | none => rfl
      | some _ =>
        exfalso; apply hnRd; unfold RetiredAt; right; left
        rw [hp']; show (_ || st.nodes[d]!.get!.second.pp.send.isSome) =
                   true; rw [hx]; simp
    have hpcn : st.nodes[d]!.get!.second.p.send = none := by
      cases hx : st.nodes[d]!.get!.second.p.send with
      | none => rfl
      | some _ =>
        exfalso; apply hnRd; unfold RetiredAt; right; right; left
        rw [hpc']; show (_ || st.nodes[d]!.get!.second.p.send.isSome) =
                   true; rw [hx]; simp
    have hcn : st.nodes[d]!.get!.second.c.send = none := by
      cases hx : st.nodes[d]!.get!.second.c.send with
      | none => rfl
      | some _ =>
        exfalso; apply hnRd; unfold RetiredAt; right; right; right
        rw [hc']; show (_ || st.nodes[d]!.get!.second.c.send.isSome) =
                   true; rw [hx]; simp
    have hpp0 : st'.extra.first.deadline = none := (x1
          ⟨(transition1_retiring crypto codec tr ctx0 q d c l st hb).2 hrs,
          hdl⟩).2
    have hc0 : st'.extra.second.c.deadline = none := hVc
    have hpc0 : st'.extra.second.p.deadline = none := hVpc
    have hp0 : st'.extra.second.pp.deadline = none := hVp
    rw [interpretDeadline_none _ _ _
      (Or.inr (Or.inr ⟨hc0, hpc0, hp0, hpp0⟩))] at hLw
    cases hLw
  refine (ite_eq_left ⟨fun h => by
    rw [hLsp] at h; simp only [Bool.and_eq_true, decide_eq_true_eq]
                  at h; exact hdl h.2, rfl, ?_⟩).symm
  rw [hTm, hDy] at hppd' hpd' hcdl'
  right
  unfold AbstractHotStuffRound.ValidAcquireDeadline
  simp only [Option.isSome_some, Option.get!_some, true_and]
  rw [hDy] at hcases
  unfold Time at *
  rcases hcases with hc | ⟨-, -, pc, hpc, rfl⟩ | ⟨-, -, -, -, p, hp, rfl⟩ |
      ⟨-, -, -, -, -, -, pp, hpp, rfl⟩
  · obtain ⟨t1, t2, -⟩ := hcdl'.2 (by rw [hc]; rfl)
    rw [hc, Option.get!_some] at t1 t2
    constructor <;> omega
  · obtain ⟨t1, t2, -⟩ := hcdl'.1 (by rw [hpc]; rfl)
    rw [hpc, Option.get!_some] at t1 t2
    constructor <;> omega
  · obtain ⟨t1, t2, -⟩ := hpd' (by rw [hp]; rfl)
    rw [hp, Option.get!_some] at t1 t2
    constructor <;> omega
  · obtain ⟨t1, t2, -⟩ := hppd' (by rw [hpp]; rfl)
    rw [hpp, Option.get!_some] at t1 t2
    constructor <;> omega

theorem leaderHonest_state1 {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4)
    (hs : Sane st)
    (hL : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome) :
    AbstractRelayedVote.LeaderHonest
      (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)) := by
  obtain ⟨-, -, -, -, -, hv, -, -, hl, -⟩ := hs
  have hlen : (AbstractProtocol3.nodes1
      (AbstractProtocol2Sum.nodes2 st.nodes)).length = st.nodes.length := by
    rw [← AbstractProtocol3.nodes1_spec, ← AbstractProtocol2Sum.nodes2_spec]
  have hld : AbstractRelayedVote.leaderOf st.extra.second.pp.params
      (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 st.nodes)).length
      = leader st := by
    unfold AbstractRelayedVote.leaderOf leader
    rw [hlen, ← hv, ← hl]
  refine ⟨(AbstractProtocol3.nodes1
    (AbstractProtocol2Sum.nodes2 st.nodes))[leader st]!.get!, ?_⟩
  show HonestNode
    (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 st.nodes))
    (AbstractRelayedVote.leaderOf st.extra.second.pp.params
      (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 st.nodes)).length)
        _
  rw [hld, honestNode_iff_get!]
  refine ⟨by rw [hlen]; exact hL.1, ?_, rfl⟩
  rw [getElem!_nodes1, getElem!_sumNodes2]
  cases hx : st.nodes[leader st]! with
  | none => rw [hx] at hL; exact absurd hL.2 (by simp)
  | some _ => rfl

theorem reachable_nextExtra_deadline {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (h1 : Invar crypto codec st) (hlatch : LatchStep st tr) (h2 :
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
    (hsd : RoundStepHyps pcall0 crypto codec st tr qy) :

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

    let refn := @interpretNode M1 M2 M3 M4 P1 P2 P3 P4
    let refst := @interpretExtraState M1 M2 M3 M4 P1 P2 P3 P4
    let reftr := interpretTransition (Nonce := Nonce) pcall0 cparams
    let ast := ProofBuilder.semiInterpretStateExtra codec refst refn st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := reftr crypto codec st tr qy }

    let avv := interpretPrivateCall pcall0

    (interpretExtraState codec st').pstable =
      (AbstractHotStuffRound.nextBase (avv codec) crypto codec ast atr).pstable
    →
    (interpretExtraState codec st').deadline =
      (AbstractHotStuffRound.nextBase (avv codec) crypto codec ast
          atr).deadline := by
  intro pcall spec1 spec2 spec3 spec4 ctx0 st' refn refst reftr ast atr avv hps
  by_cases hRS : ∃ d c l, tr.base = .local_ d c l ∧
      (d < st.nodes.length ∧ st.nodes[d]!.isSome) ∧
      RetiringStep st tr ∧ InterpretContextOk st ∧
      AbstractHotStuffRound.ValidContextExtra ast.extra c.unseal_ ∧
      AbstractHotStuffRound.ValidContextNodes ast.nodes c.unseal_
  · obtain ⟨d, c, l, hb, hd, hrs, hok, hve, hvn⟩ := hRS
    exact reachable_nextExtra_deadline_retiring pcall0 crypto cparams codec st
      tr qy h1 hlatch hok (by rw [hb]; exact hd)
      (by rw [hb]; unfold RetiringStep at hrs; rw [hb] at hrs; exact hrs)
      (by rw [hb]; exact hve) (by rw [hb]; exact hvn) h2
  show interpretDeadline st'.delay st'.extra st'.nodes = _
  rw [abstract_nextBase_deadline]
  have hatr : atr.base = tr.base := rfl
  have hW :
      atr.abs.deadline = interpretDeadline st'.delay st'.extra st'.nodes := rfl
  have hA : ast.extra.deadline = interpretDeadline st.delay st.extra st.nodes :=
      rfl
  rw [hatr]
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · obtain ⟨hn, he⟩ := next_global pcall crypto codec ctx0 st tr qy g hb
    dsimp only
    rw [hA, show st'.nodes = st.nodes from hn, show st'.extra =
                                                st.extra from he,
      show st'.delay = st.delay from (next_nodes_extra pcall crypto
                                                codec ctx0 st tr qy).2.2]
  · have hvalid := interpretNodes_valid codec st d
    by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
    swap
    · have hd' : ¬ (d < ast.nodes.length ∧ ast.nodes[d]!.isSome) :=
          fun h => hd (hvalid.mp h)
      dsimp only
      simp only [hd', ↓reduceIte]
      rw [hA]
      have hq :=
          (queryValidity_local crypto codec _ st tr.base qy d c l hb h2).2 hd
      subst hq
      have hst : st' = st :=
          next_noop_local pcall crypto codec ctx0 st tr d c l hb hd
      rw [hst]
    have hd' : d < ast.nodes.length ∧ ast.nodes[d]!.isSome := hvalid.mpr hd
    dsimp only
    simp only [hd', and_self, ↓reduceIte]
    unfold AbstractHotStuffRound.nextExtra
    rw [hatr, hb]
    dsimp only
    set sp := AbstractHotStuffRound.proxy c.unseal_ (avv codec) crypto ast
      ast.nodes[d]!.get!
      with hsp
    have hlokA : sp.leaderok = decide (LeaderOkA st) :=
      proxy_leaderok c.unseal_ (avv codec) crypto codec st _
    have hhon :=
      honest_send_iff (avv codec) crypto codec st ast.nodes[d]!.get! atr d c l
      (by rw [hatr, hb])
    have hpst : decide (AbstractHotStuffRound.NextProtocolStable (avv codec) crypto codec sp atr
        (sp.extra.ctxok && decide
          (AbstractHotStuffRound.ValidContextExtra sp.extra c.unseal_ ∧
          sp.xz.validContext = true ∧
            AbstractHotStuffRound.RetireOk sp.node atr))) =
        decide (InterpretProtocolStable st') := by
      have := hps
      rw [abstract_nextBase_pstable, hatr, hb] at this
      dsimp only at this
      simp only [hd', and_self, ↓reduceIte] at this
      exact this.symm
    have hdel : (AbstractHotStuffRound.summarize
        (AbstractHotStuffRound.nextNodes (avv codec) crypto codec ast atr)
          c.unseal_).delivered =
        decide (AllCommitDelivered st'.nodes) := by
      show decide (AbstractHotStuffRound.AllDelivered _) = _
      exact decide_congr_iff
        (allCommitDelivered_next pcall0 crypto cparams codec st tr qy h1 hlatch
        h2).symm
    rw [hpst, hdel]
    by_cases hG : (sp.extra.ctxok && decide
        (AbstractHotStuffRound.ValidContextExtra sp.extra
        c.unseal_ ∧ sp.xz.validContext = true ∧
          AbstractHotStuffRound.RetireOk sp.node atr)) = true
    swap
    · simp only [Bool.eq_false_iff.mpr hG, Bool.not_false, ↓reduceIte]
      exact hW.symm
    simp only [hG, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hG
    obtain ⟨hG1, hctx, hvn, -⟩ := hG
    have hICO : InterpretContextOk st := of_decide_eq_true hG1
    have h8 : AbstractHotStuffRound.ValidContextExtra ast.extra c.unseal_ ∧
        AbstractHotStuffRound.ValidContextNodes ast.nodes c.unseal_ :=
          ⟨hctx, of_decide_eq_true hvn⟩
    have hnrs : ¬ RetiringStep st tr :=
        fun hr => hRS ⟨d, c, l, hb, hd, hr, hICO, h8.1, h8.2⟩
    have hnret : ¬ AbstractHotStuffRound.Retiring sp.time atr := by
      intro h; apply hnrs
      unfold RetiringStep; rw [hb]
      unfold AbstractHotStuffRound.Retiring at h; rw [hatr, hb] at h; exact h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnret)]
    have hs : Sane st := h1
    obtain ⟨q, hq, hq1, hq2, hq3, hq4⟩ :=
        queryOk_dest pcall0 crypto cparams codec st tr qy d c l h2 hb hd
    subst hq
    have hqs := queryValidity_some crypto codec _ st tr.base (some q) h2
    have hRK0 := hsd.2.2.2.2 h1 hICO hlatch hqs (fun _ _ _ _ _ => hnrs) h2
      (fun _ _ _ hb' _ => by rw [hb] at hb'; cases hb'; exact h8)
    have SD :=
        sends_durable_core pcall crypto codec ctx0 st tr (some q) hs hlatch hqs
    have hnr1 : ¬ _root_.AbstractPreprepare.Retiring st.time
        (transition1 crypto codec tr ctx0 (some q)) := fun h =>
        hnrs ((transition1_retiring crypto codec tr ctx0 q d c l st hb).1 h)
    have hnr2 : ¬ AbstractRelayedVote.Retiring st.time
        (transition2 crypto codec tr ctx0 (some q)) := fun h =>
        hnrs ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h)
    have hnr3 : ¬ AbstractRelayedVote.Retiring st.time
        (transition3 crypto codec tr ctx0 (some q)) := fun h =>
        hnrs ((transition3_retiring crypto codec tr ctx0 q d c l st hb).1 h)
    have hnr4 : ¬ AbstractRelayedVote.Retiring st.time
        (transition4 crypto codec tr ctx0 (some q)) := fun h =>
        hnrs ((transition4_retiring crypto codec tr ctx0 q d c l st hb).1 h)
    obtain ⟨hk2, hk3, hk4⟩ :=
        not_broken_children crypto codec st tr ctx0 q d c l hs hlatch hb hd
    obtain ⟨hl1, -, -⟩ :=
        latchStep_children crypto codec st tr ctx0 q d c l hlatch hb hd
    generalize hDS : (if sp.leaderok = true then
        if sp.extra.send.isSome = true ∧ sp.extra.send.get!.2.isSome = true then
          some sp.extra.send.get!.1 else none
      else none) = dsend
    have hsps : sp.extra.send = interpretSend st := rfl
    have hISp := interpretSend_proof st
    have hDS1 : dsend.isSome → LeaderOkA st ∧ st.extra.first.send.isSome := by
      intro h
      rw [← hDS, hlokA, hsps] at h
      by_cases hl : LeaderOkA st
      · refine ⟨hl, ?_⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hl))] at h
        by_cases hc : (interpretSend st).isSome = true ∧
            (interpretSend st).get!.2.isSome = true
        · exact hISp.mp hc
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h; cases h
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hl))]
            at h; cases h
    have hDS2 : LeaderOkA st → st.extra.first.send.isSome → dsend.isSome := by
      intro hl hpp
      rw [← hDS, hlokA, hsps, ite_eq_left_of_eq_true _ _
        (eq_true (decide_eq_true hl)),
        ite_eq_left_of_eq_true _ _ (eq_true (hISp.mpr hpp))]
      rfl
    generalize hNS :
        (if AbstractHotStuffRound.HonestSendTransitionOk sp atr then
        match c.interrupt () with
        | .send val proof _ => some (val, proof)
        | _ => none
      else none).isSome = newsend
    have hNS' : newsend = true ↔
        AbstractHotStuffRound.HonestSendTransitionOk sp atr := by
      rw [← hNS]
      by_cases hh : AbstractHotStuffRound.HonestSendTransitionOk sp atr
      · obtain ⟨-, -, -, -, v, pf, oc, hci⟩ := hhon.mp hh
        simp [hh, hci]
      · simp [hh]
    have hspD :
        sp.extra.deadline = interpretDeadline st.delay st.extra st.nodes := rfl
    have hspS : sp.stable = st.stable := rfl
    have hspT : sp.time = st.time := rfl
    have hspY : sp.delay = st.delay := rfl
    rw [hspD, hspS, hspT, hspY]
    try rw [hW]
    have hinv' : Invar crypto codec st' :=
      reachable_invar_next pcall0 crypto cparams codec st tr _ h1 hlatch h2
    have hok' : InterpretContextOk st' :=
      reachable_context_ok_next_aux pcall0 crypto cparams codec st tr _
        h1 hlatch hICO h2 (by rw [hb]; exact fun _ => h8)
    obtain ⟨hvpp, hvp, hvpc⟩ :=
      concrete_validContext pcall0 crypto cparams codec st tr q
      (EnumeratedNetwork.transitionEvent crypto tr.base) (by rw [hb]; trivial)
        (by rw [hb]; exact h8) h1
    simp only [hb] at hvpp hvp hvpc
    have hcs :=
      vote_contextStepOk_local pcall0 crypto cparams codec st tr q d c l
      h1.2.2.2.2.1 hlatch h2 hb
    have hcs2 := hcs.1
    have hcs3 := hcs.2.1 hvp
    have hcs4 := hcs.2.2 hICO.2.2.1 hvpc
    obtain ⟨hN, hE, hDy⟩ :=
        next_nodes_extra pcall crypto codec ctx0 st tr (some q)
    replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr (some q) :=
        hN
    replace hDy : st'.delay = st.delay := hDy
    obtain ⟨hTm, hSt⟩ :=
        next_local_time pcall crypto codec ctx0 st tr (some q) d c l hb
    replace hTm : st'.time = st.time := hTm
    replace hSt : st'.stable = st.stable := hSt
    have hEx := nextExtra_local pcall crypto codec ctx0 st tr q
      (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
    rw [← hE] at hEx
    replace hEx : st'.extra = _ := hEx
    have hEp := nextExtra_local_p pcall crypto codec ctx0 st tr q
      (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
        h1.2.2.2.2.1 hcs2 hnr2
    have hEpc := nextExtra_local_pc pcall crypto codec ctx0 st tr q
      (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
        hICO.2.2.1 hcs3 hnr3
    have hEc := nextExtra_local_c pcall crypto codec ctx0 st tr q
      (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
        hICO.2.2.2.1 hcs4 hnr4
    have hEpp := nextExtra_local_pp pcall crypto codec ctx0 st tr q
      (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
        (fun h => hnr1 h.1)
    rw [← hE, ← hN] at hEp hEpc hEc hEpp
    obtain ⟨-, -, -, -, hlen, hL⟩ :=
        leader_next pcall crypto codec ctx0 st tr (some q)
    replace hlen : st'.nodes.length = st.nodes.length := hlen
    replace hL : leader st' = leader st := hL
    have hlv' :
        (leader st' < st'.nodes.length ∧ st'.nodes[leader st']!.isSome) ↔
        (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome) := by
      rw [hL, hlen, hN, nextNodes_isSome]
    have hcv := congrArg (fun e => e.second.c) hEx
    have hpcv := congrArg (fun e => e.second.p) hEx
    have hpv := congrArg (fun e => e.second.pp) hEx
    have hppD := congrArg (fun e => e.first.deadline) hEx
    have hppS := congrArg (fun e => e.first.send) hEx
    dsimp only at hcv hpcv hpv hppD hppS
    rw [← hN] at hcv hpcv hpv hppD
    have hni := hs.1
    have hpctx := hs.2.2.2.2.1
    have hps6 := hs.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hppd := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hpd := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hni' := hinv'.1
    have hps6' := hinv'.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hppd' := hinv'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hpd' := hinv'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨-, -, hpcc, hcc, hcnode, hcdl⟩ := id hICO
    obtain ⟨-, -, -, -, hcnode', hcdl'⟩ := id hok'
    by_cases hsr' : SomeRetired st'.nodes
    · have hsr : SomeRetired st.nodes := ((SD.2.2.2.2.2.2.2.2 hnrs).1 hsr')
      have hD0 : interpretDeadline st.delay st.extra st.nodes = none := by
        unfold interpretDeadline; simp only [hsr, ↓reduceIte]; split_ifs <;> rfl
      have hW0 : interpretDeadline st'.delay st'.extra st'.nodes = none := by
        unfold interpretDeadline; simp only [hsr', ↓reduceIte]; split_ifs <;>
            rfl
      rw [hW0, hD0]
      have hnh : ¬ AbstractHotStuffRound.HonestSendTransitionOk sp atr := by
        intro hh
        obtain ⟨-, -, hla, hISn, -⟩ := hhon.mp hh
        rcases retired_proposed st hs hsr hcnode with h | h
        · have : (interpretSend st).isSome := by unfold interpretSend; simp [h]
          rw [Option.isNone_iff_eq_none] at hISn; rw [hISn] at this; cases this
        · exact h hla
      by_cases b1 : decide (AllCommitDelivered st'.nodes) = true
      · unfold AbstractHotStuffRound.nextDeadline
        rw [ite_eq_left_of_eq_true _ _ (eq_true b1)]
      exact nextDeadline_eq_witness _ _ _ _ _ _ _ _ _ _
        (Bool.eq_false_iff.mpr b1)
        (fun _ hD _ => by simp at hD) (fun _ hn => absurd (hNS'.mp hn) hnh)
          (fun _ _ => rfl)
        (fun w hw => by cases hw)
    have hsr : ¬ SomeRetired st.nodes := fun h => hsr' (SD.2.2.2.2.2.2.2.1 h)
    obtain ⟨nC, nA, nPP, nP, nPC, nR⟩ := noneRetired_facts st hsr
    obtain ⟨nC', nA', nPP', nP', nPC', nR'⟩ := noneRetired_facts st' hsr'
    have hlok : sp.leaderok =
        decide (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome) := by
      rw [hlokA, Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; exact nA
    have hIPSl : InterpretProtocolStable st' → LeaderOkA st' →
        InterpretProtocolStableLive st' := fun h ha =>
      (h.resolve_left hsr').resolve_left (not_not.2 ha)
    have hcle : st'.extra.second.c.deadline.isSome →
        st.extra.second.c.deadline.isSome →
        ReadyCommit st.extra.second.c.params st.nodes →
        st'.extra.second.c.deadline.get! ≤ st.extra.second.c.deadline.get! := by
      intro h1 h2 hU
      rw [hcv] at h1 ⊢
      exact vote_nextExtra_deadline_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcc
        (decide_eq_false hnr4)
        (by rw [if_pos hU]; exact hU.1) h2 h1
    have hpcle : st'.extra.second.p.deadline.isSome →
        st.extra.second.p.deadline.isSome →
        ReadyPrecommit st.extra.second.p.params st.nodes →
        st'.extra.second.p.deadline.get! ≤ st.extra.second.p.deadline.get! := by
      intro h1 h2 hU
      rw [hpcv] at h1 ⊢
      exact vote_nextExtra_deadline_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpcc
        (decide_eq_false hnr3)
        (by rw [if_pos hU]; exact hU.1) h2 h1
    have hple : st'.extra.second.pp.deadline.isSome →
        st.extra.second.pp.deadline.isSome →
        ReadyPrepare st.extra.second.pp.params st.nodes →
        st'.extra.second.pp.deadline.get! ≤
          st.extra.second.pp.deadline.get! := by
      intro h1 h2 hU
      rw [hpv] at h1 ⊢
      exact vote_nextExtra_deadline_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpctx
        (decide_eq_false hnr2)
        (by rw [if_pos hU]; exact hU.1) h2 h1
    have hpsome : (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome) →
        st'.extra.second.pp.pstable = true →
        ReadyPrepare st.extra.second.pp.params st'.nodes →
        ¬ AllPrepareDelivered st'.nodes →
        ((ReadyPrepare st.extra.second.pp.params st.nodes ∧
          st.extra.second.pp.deadline.isSome) ∨
         ¬ ReadyPrepare st.extra.second.pp.params st.nodes) →
        st'.extra.second.pp.deadline.isSome := by
      intro hlv hps hU' hnd hor
      have hc' := hEp.1
      rw [hpv] at hps hc' ⊢
      refine vote_nextExtra_deadline_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (decide_eq_false hnr2) hpctx hc' hps
        (by rw [if_pos hU']; exact hU'.1)
          (decide_eq_false hnd) ?_
      rcases hor with ⟨a, e⟩ | h
      · left
        rw [if_pos a]
        exact ⟨a.1, e⟩
      · right
        rw [if_neg h]
        exact ⟨rfl, decide_eq_true (leaderHonest_state1 st hs hlv)⟩
    have hlvd : ProtocolDefinitions.leader st'.extra.first.params.leader0
          st'.nodes.length st'.extra.first.params.view < st'.nodes.length ∧
        st'.nodes[ProtocolDefinitions.leader st'.extra.first.params.leader0
          st'.nodes.length st'.extra.first.params.view]!.isSome ↔
        (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome) := hlv'
    have hcU'APCD : ((computeCommitSend st'.nodes).isSome ∧
        UnanimousCommit st'.nodes (computeCommitSend st'.nodes).get!) →
        AllPrecommitDelivered st'.nodes := fun hU =>
        nPC'.1 (unanimousCommit_allPrecommitDelivered st' hcnode' hU)
    have hpcU'APD : ((computePrecommitSend st'.nodes).isSome ∧
        UnanimousPrecommit st'.nodes (computePrecommitSend st'.nodes).get!) →
        AllPrepareDelivered st'.nodes := fun hU =>
        nP'.1 (unanimousPrecommit_allPrepareDelivered st' hni' hU)
    have hpU'APPD : ((computePrepareSend st'.nodes).isSome ∧
        UnanimousPrepare st'.nodes (computePrepareSend st'.nodes).get!) →
        AllPreprepareDelivered st'.nodes := fun hU =>
        nPP'.1 (unanimousPrepare_allPreprepareDelivered st' hni' hU)
    have hUC := unanimousCommit_next pcall crypto codec ctx0 st tr (some q) hs
      hlatch hqs
    have hUPC := unanimousPrecommit_next pcall crypto codec ctx0 st tr (some q)
      hs hlatch hqs
    have hUP := unanimousPrepare_next pcall crypto codec ctx0 st tr (some q) hs
      hlatch hqs
    have hcin : ∀ X, st.time + (3 * st.delay + 3) ≤ X →
        st'.extra.second.c.deadline.isSome →
        st.extra.second.c.deadline = none →
        st.time ≤ st'.extra.second.c.deadline.get! ∧
          st'.extra.second.c.deadline.get! ≤ X := by
      intro X hX hc's hc0
      rcases (hEc.2.2.1 hc's).2.2 with ⟨h, -⟩ | ⟨ht, hb' | ⟨h, -⟩⟩
      · rw [hc0] at h; cases h
      · have e : (next pcall crypto codec ctx0 st tr
            (some q)).extra.second.c.deadline =
            st'.extra.second.c.deadline := rfl
        rw [e] at ht hb'
        exact ⟨ht, by unfold Time at *; omega⟩
      · rw [hc0] at h; cases h
    have hpcin : ∀ X, st.time + (3 * st.delay + 3) ≤ X →
        st'.extra.second.p.deadline.isSome →
        st.extra.second.p.deadline = none →
        st.time ≤ st'.extra.second.p.deadline.get! ∧
          st'.extra.second.p.deadline.get! ≤ X := by
      intro X hX hc's hc0
      rcases (hEpc.2.2.1 hc's).2.2 with ⟨h, -⟩ | ⟨ht, hb' | ⟨h, -⟩⟩
      · rw [hc0] at h; cases h
      · have e : (next pcall crypto codec ctx0 st tr
            (some q)).extra.second.p.deadline =
            st'.extra.second.p.deadline := rfl
        rw [e] at ht hb'
        exact ⟨ht, by unfold Time at *; omega⟩
      · rw [hc0] at h; cases h
    have hpin : ∀ X, st.time + (3 * st.delay + 3) ≤ X →
        st'.extra.second.pp.deadline.isSome →
        st.extra.second.pp.deadline = none →
        st.time ≤ st'.extra.second.pp.deadline.get! ∧
          st'.extra.second.pp.deadline.get! ≤ X := by
      intro X hX hc's hc0
      rcases (hEp.2.2.1 hc's).2.2 with ⟨h, -⟩ | ⟨ht, hb' | ⟨h, -⟩⟩
      · rw [hc0] at h; cases h
      · have e : (next pcall crypto codec ctx0 st tr
            (some q)).extra.second.pp.deadline =
            st'.extra.second.pp.deadline := rfl
        rw [e] at ht hb'
        exact ⟨ht, by unfold Time at *; omega⟩
      · rw [hc0] at h; cases h
    have KB2 : st.extra.first.send.isSome →
        (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome) →
        (interpretDeadline st.delay st.extra st.nodes).isSome →
          InterpretProtocolStable st' →
        ¬ AllCommitDelivered st'.nodes →
        ∃ w, interpretDeadline st.delay st'.extra st'.nodes = some w ∧
          ((st.time ≤ w ∧
            w ≤ (interpretDeadline st.delay st.extra st.nodes).get!) ∨
            w = (interpretDeadline st.delay st.extra st.nodes).get!) := by
      intro hpps hlv hDs hIPS' hnacd'
      have hlA' : LeaderOkA st' := nA'.2 (hlv'.mpr hlv)
      replace hIPS' := hIPSl hIPS' hlA'
      obtain ⟨Dv, hDv⟩ := Option.isSome_iff_exists.mp hDs
      rw [hDv, Option.get!_some]
      have hlvd' := hlvd.mpr hlv
      have hrv' : RecvVproof st' := recvVproofNext_holds pcall0 crypto codec st tr _
        (recvVproof_of_ok st hICO) hICO.2.2.1 hICO.2.2.2.1 hqs
      have hRN := hsd.2.1 h1 hlatch hqs (fun _ _ _ _ _ => hnrs) hRK0 hsr'
      have hL1' := hIPS'.2.2.2.2.2.1
      have hL2' := hIPS'.2.2.2.2.2.2.1
      have hL3' := hIPS'.2.2.2.2.2.2.2.1
      have hncU' : st'.extra.second.c.deadline = none →
          ¬ ReadyCommit st'.extra.second.c.params st'.nodes := by
        intro hc0 hR
        have := hL3' ⟨hR, hnacd'⟩
        rw [hc0] at this; exact absurd this (by simp)
      have hnapcd' : st'.extra.second.c.deadline = none →
          ¬ AllPrecommitDelivered st'.nodes := fun hc0 hA =>
        hncU' hc0 (readyCommit_of_all crypto codec st' hinv' hok' hIPS' hsr'
          hrv' hA)
      have hnpcU' : st'.extra.second.c.deadline = none →
          st'.extra.second.p.deadline = none →
          ¬ ReadyPrecommit st'.extra.second.p.params st'.nodes := by
        intro hc0 hp0 hR
        have := hL2' ⟨hR, hnapcd' hc0⟩
        rw [hp0] at this; exact absurd this (by simp)
      have hnapd' : st'.extra.second.c.deadline = none →
          st'.extra.second.p.deadline = none →
          ¬ AllPrepareDelivered st'.nodes := fun hc0 hp0 hA =>
        hnpcU' hc0 hp0 (readyPrecommit_of_all crypto codec st' hinv' hok' hIPS'
          hsr' hrv' hA)
      rcases (interpretDeadline_some_cases _ _ _ Dv hDv).2.2 with
        hc | ⟨hc0, hncU, pv, hp, hDp⟩ |
          ⟨hc0, hncU, hp0, hnpcU, ppv, hpp, hDpp⟩ |
          ⟨hc0, hncU, hp0, hnpcU, hpp0, hnpU, fv, hf, hDf⟩
      ·
        obtain ⟨-, -, hR⟩ := hcdl.2 (by rw [hc]; rfl)
        replace hR := hR.resolve_right hsr
        have hc's := hL3' ⟨hRN.2.2 hR, hnacd'⟩
        obtain ⟨cv', hc'⟩ := Option.isSome_iff_exists.mp hc's
        refine ⟨cv', interpretDeadline_of_c _ _ _ _ hnacd' hsr' hlvd' hc', ?_⟩
        have hle := hcle hc's (by rw [hc]; rfl) hR
        rw [hc', hc] at hle
        simp only [Option.get!_some] at hle
        rcases (hEc.2.2.1 hc's).2.2 with ⟨-, he⟩ | ⟨ht, -⟩
        · right; rw [hc', hc] at he; simpa using he
        · left; rw [hc'] at ht; exact ⟨by simpa using ht, hle⟩
      ·
        obtain ⟨htp, -, hR⟩ := hcdl.1 (by rw [hp]; rfl)
        replace hR := hR.resolve_right hsr
        rw [hp] at htp
        simp only [Option.get!_some] at htp
        by_cases hc's : st'.extra.second.c.deadline.isSome
        · obtain ⟨cv', hc'⟩ := Option.isSome_iff_exists.mp hc's
          refine ⟨cv', interpretDeadline_of_c _ _ _ _ hnacd' hsr' hlvd'
              hc', Or.inl ?_⟩
          have := hcin Dv (by rw [hDp]; unfold Time at *; omega) hc's hc0
          rw [hc'] at this; simpa using this
        have hc0' : st'.extra.second.c.deadline = none :=
            Option.not_isSome_iff_eq_none.mp hc's
        have hp's := hL2' ⟨hRN.2.1 hR, hnapcd' hc0'⟩
        obtain ⟨pv', hp'⟩ := Option.isSome_iff_exists.mp hp's
        refine ⟨pv' + (3 * st.delay + 3) + 1,
          interpretDeadline_of_pc _ _ _ _ hnacd' hsr' hlvd' hc0'
            (hncU' hc0') hp', ?_⟩
        have hle := hpcle hp's (by rw [hp]; rfl) hR
        rw [hp', hp] at hle
        simp only [Option.get!_some] at hle
        rcases (hEpc.2.2.1 hp's).2.2 with ⟨-, he⟩ | ⟨ht, -⟩
        · right; rw [hp', hp]
              at he; simp only [Option.get!_some] at he; rw [he, hDp]
        · left; rw [hp'] at ht; simp only [Option.get!_some] at ht
          rw [hDp]; unfold Time at *; omega
      ·
        obtain ⟨htp, -, hR⟩ := hpd (by rw [hpp]; rfl)
        replace hR := hR.resolve_right hsr
        rw [hpp] at htp
        simp only [Option.get!_some] at htp
        by_cases hc's : st'.extra.second.c.deadline.isSome
        · obtain ⟨cv', hc'⟩ := Option.isSome_iff_exists.mp hc's
          refine ⟨cv', interpretDeadline_of_c _ _ _ _ hnacd' hsr' hlvd'
              hc', Or.inl ?_⟩
          have := hcin Dv (by rw [hDpp]; unfold Time at *; omega) hc's hc0
          rw [hc'] at this; simpa using this
        have hc0' : st'.extra.second.c.deadline = none :=
            Option.not_isSome_iff_eq_none.mp hc's
        by_cases hp's : st'.extra.second.p.deadline.isSome
        · obtain ⟨pv', hp'⟩ := Option.isSome_iff_exists.mp hp's
          refine ⟨pv' + (3 * st.delay + 3) + 1,
            interpretDeadline_of_pc _ _ _ _ hnacd' hsr' hlvd' hc0'
              (hncU' hc0') hp', Or.inl ?_⟩
          have := hpcin (st.time + (3 * st.delay + 3)) (Nat.le_refl _) hp's hp0
          rw [hp'] at this; simp only [Option.get!_some] at this
          rw [hDpp]; unfold Time at *; omega
        have hp0' : st'.extra.second.p.deadline = none :=
            Option.not_isSome_iff_eq_none.mp hp's
        have hpp's := hL1' ⟨hRN.1 hR, hnapd' hc0' hp0'⟩
        obtain ⟨ppv', hpp'⟩ := Option.isSome_iff_exists.mp hpp's
        refine ⟨ppv' + 2 * ((3 * st.delay + 3) + 1),
          interpretDeadline_of_p _ _ _ _ hnacd' hsr' hlvd' hc0'
            (hncU' hc0') hp0' (hnpcU' hc0' hp0') hpp', ?_⟩
        have hle := hple hpp's (by rw [hpp]; rfl) hR
        rw [hpp', hpp] at hle
        simp only [Option.get!_some] at hle
        rcases (hEp.2.2.1 hpp's).2.2 with ⟨-, he⟩ | ⟨ht, -⟩
        · right; rw [hpp', hpp]
              at he; simp only [Option.get!_some] at he; rw [he, hDpp]
        · left; rw [hpp'] at ht; simp only [Option.get!_some] at ht
          rw [hDpp]; unfold Time at *; omega
      ·
        obtain ⟨htf, -, hstab, -⟩ := hppd (by rw [hf]; rfl)
        rw [hf] at htf
        simp only [Option.get!_some] at htf
        by_cases hc's : st'.extra.second.c.deadline.isSome
        · obtain ⟨cv', hc'⟩ := Option.isSome_iff_exists.mp hc's
          refine ⟨cv', interpretDeadline_of_c _ _ _ _ hnacd' hsr' hlvd'
              hc', Or.inl ?_⟩
          have := hcin Dv (by rw [hDf]; unfold Time at *; omega) hc's hc0
          rw [hc'] at this; simpa using this
        have hc0' : st'.extra.second.c.deadline = none :=
            Option.not_isSome_iff_eq_none.mp hc's
        by_cases hp's : st'.extra.second.p.deadline.isSome
        · obtain ⟨pv', hp'⟩ := Option.isSome_iff_exists.mp hp's
          refine ⟨pv' + (3 * st.delay + 3) + 1,
            interpretDeadline_of_pc _ _ _ _ hnacd' hsr' hlvd' hc0'
              (hncU' hc0') hp', Or.inl ?_⟩
          have := hpcin (st.time + (3 * st.delay + 3)) (Nat.le_refl _) hp's hp0
          rw [hp'] at this; simp only [Option.get!_some] at this
          rw [hDf]; unfold Time at *; omega
        have hp0' : st'.extra.second.p.deadline = none :=
            Option.not_isSome_iff_eq_none.mp hp's
        by_cases hpp's : st'.extra.second.pp.deadline.isSome
        · obtain ⟨ppv', hpp'⟩ := Option.isSome_iff_exists.mp hpp's
          refine ⟨ppv' + 2 * ((3 * st.delay + 3) + 1),
            interpretDeadline_of_p _ _ _ _ hnacd' hsr' hlvd' hc0'
              (hncU' hc0') hp0' (hnpcU' hc0' hp0') hpp', Or.inl ?_⟩
          have := hpin (st.time + (3 * st.delay + 3)) (Nat.le_refl _) hpp's hpp0
          rw [hpp'] at this; simp only [Option.get!_some] at this
          rw [hDf]; unfold Time at *; omega
        have hpp0' : st'.extra.second.pp.deadline = none :=
            Option.not_isSome_iff_eq_none.mp hpp's
        have hnpU' : ¬ ReadyPrepare st'.extra.second.pp.params st'.nodes :=
            fun hR' => by
          have := hL1' ⟨hR', hnapd' hc0' hp0'⟩
          rw [hpp0'] at this; exact absurd this (by simp)
        have hnito : ¬ _root_.AbstractPreprepare.InterruptTransitionOk
            (leader st)
            (decide (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome))
              st.extra.first
            (transition1 crypto codec tr ctx0 (some q)) := fun h => by
          have :=
              ((interruptTransitionOk_local_iff crypto codec ctx0 tr q d c l _ _
              _ hb).mp h).2.2.2.1
          rw [Option.isNone_iff_eq_none] at this
          rw [this] at hpps; cases hpps
        have hnappd' : ¬ AllPreprepareDelivered st'.nodes := fun hA =>
          hnpU' (readyPrepare_of_all_nodes crypto codec st' hinv' hok'
            hIPS'.2.2.2.2.1 hIPS'.2.2.2.2.2.2.2.2.1 hsr' hlA' hrv' hA)
        have hf' : st'.extra.first.deadline = some fv := by
          rw [hppD, decide_eq_false hnito, decide_eq_false hnappd']
          rw [preprepare_nextExtra_deadline_keep _ _ _ _ _ _ _ _ _
            (decide_eq_false hnr1) (decide_eq_false (fun h => hnr1 h.1)) hstab
              rfl (by rw [hf]; rfl), hf]
        refine ⟨fv + 3 * ((3 * st.delay + 3) + 1),
          interpretDeadline_of_pp _ _ _ _ hnacd' hsr' hlvd' hc0' (hncU' hc0')
            hp0' (hnpcU' hc0' hp0') hpp0' hnpU' hf',
          Or.inr hDf.symm⟩
    have KB3 : st.stable = true →
        AbstractHotStuffRound.HonestSendTransitionOk sp atr →
        ¬ AllCommitDelivered st'.nodes →
        AbstractHotStuffRound.ValidAcquireDeadline
          (interpretDeadline st.delay st'.extra st'.nodes)
            st.time st.delay := by
      intro hst hh hnacd'
      obtain ⟨hl, hdl, hlv, hISn, v, pf, oc, hci⟩ := hhon.mp hh
      subst hl
      have hpp0 : st.extra.first.send = none := interpretSend_none_pp st hISn
      have hps0 : ¬ (computePrepareSend st.nodes).isSome := fun h => by
        have := prepare_send_pp_send crypto codec st h1
            (leaderOkA_to_c st hlv) h
        rw [hpp0] at this; cases this
      have hpcs0 : ¬ (computePrecommitSend st.nodes).isSome := fun h =>
        hps0 ((sends_causal crypto codec st h1 hcnode).2.1 h)
      have o4 := (hni d hd).2.2.2.2.1
      have o6 := (hni d hd).2.2.2.2.2.2.1
      have hppr : st.nodes[d]!.get!.first.recv = none := by
        cases hx : st.nodes[d]!.get!.first.recv with
        | none => rfl
        | some _ =>
          have := o4 ⟨by rw [hx]; rfl, leaderOkA_to_c st hlv⟩
          rw [hpp0] at this; cases this
      have hpr : st.nodes[d]!.get!.second.pp.recv = none := by
        cases hx : st.nodes[d]!.get!.second.pp.recv with
        | none => rfl
        | some _ => exact absurd (o6 (by rw [hx]; rfl)).1 hps0
      have hpcr : st.nodes[d]!.get!.second.p.recv = none := by
        cases hx : st.nodes[d]!.get!.second.p.recv with
        | none => rfl
        | some _ => exact absurd ((hcnode d hd).2.1 (by rw [hx]; rfl)).1 hpcs0
      have hnode' : st'.nodes[d]!.get!.first.recv = none ∧
          st'.nodes[d]!.get!.second.pp.recv = none ∧
          st'.nodes[d]!.get!.second.p.recv = none := by
        rw [hN, nextNodes_local pcall crypto codec ctx0 st tr
            (some q) d c _ hb hd]
        simp only [getElem!_set_same _ _ _ hd.1, Option.get!_some]
        refine ⟨?_, ?_, ?_⟩
        · rcases preprepare_nextNodeLocal_cases crypto (codecPP codec)
              pcall.first st.extra.first (decide (LeaderOkC st)) (leader st)
              st.time (transition1 crypto codec tr ctx0 (some q))
                st.nodes[d]!.get!.first hnr1 hl1 with
            hk | ⟨-, d1, ctx1, l1, msg, sigs, hb1, he1, -, -⟩
          · rw [hk, hppr]
          · exfalso
            rw [transition1_local crypto codec tr ctx0 q d c _ hb] at he1
            simp [AbstractProtocol2Sum.lockstep1,
                EnumeratedNetwork.transitionEvent]
              at he1
        · rcases vote_nextNodeLocal_recv_cases_ok pcall.second.pp crypto
              (codecP codec)
              (computePrepareSend st.nodes) st.extra.second.pp st.nodes.length
              st.time (transition2 crypto codec tr ctx0 (some q))
                st.nodes[d]!.get!.second.pp hk2 hnr2
              (by rw [hpctx]; simp
                   only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
                  exact Or.inl
                    (by rw [← pNodeAt_local st tr _ c _ hb hd]; exact
                         hcs2)) with h
                                      | ⟨-, d', ctx', cr, src, lmsg, ps, hb2, -⟩
          · rw [h, hpr]
          · exfalso
            rw [transition2_local crypto codec tr ctx0 q d c _ hb] at hb2
            simp [AbstractProtocol3.lockstep1, AbstractProtocol2Sum.lockstep2]
              at hb2
        · rcases vote_nextNodeLocal_recv_cases_ok pcall.second.p crypto
              (codecPC codec)
              (computePrecommitSend st.nodes) st.extra.second.p
              st.nodes.length st.time
              (transition3 crypto codec tr ctx0 (some q))
                st.nodes[d]!.get!.second.p hk3 hnr3
              (by rw [hpcc]; simp
                   only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
                  exact Or.inl
                    (by rw [← pcNodeAt_local st tr _ c _ hb hd]; exact
                         hcs3)) with h
                                      | ⟨-, d', ctx', cr, src, lmsg, ps, hb2, -⟩
          · rw [h, hpcr]
          · exfalso
            rw [transition3_local crypto codec tr ctx0 q d c _ hb] at hb2
            simp [AbstractProtocol3.lockstep2, AbstractProtocol2Sum.lockstep2]
              at hb2
      have hd' : d < st'.nodes.length ∧ st'.nodes[d]!.isSome := by
        rw [hlen, hN, nextNodes_isSome]; exact hd
      have hnapcd' : ¬ AllPrecommitDelivered st'.nodes := fun h => by
        have := h d hd'; rw [hnode'.2.2] at this; cases this
      have hnapd' : ¬ AllPrepareDelivered st'.nodes := fun h => by
        have := h d hd'; rw [hnode'.2.1] at this; cases this
      have hnappd' : ¬ AllPreprepareDelivered st'.nodes := fun h => by
        have := h d hd'; rw [hnode'.1] at this; cases this
      have hFS := hsd.2.2.2.1 h1 hlatch h2 hok'.2.2.2.2.1 hpp0 hlv
      have hc0' : st'.extra.second.c.deadline = none := by
        cases hx : st'.extra.second.c.deadline with
        | none => rfl
        | some _ =>
          exact absurd (((hcdl'.2 (by rw [hx]; rfl)).2.2).resolve_right hsr')
            hFS.2.2
      have hp0' : st'.extra.second.p.deadline = none := by
        cases hx : st'.extra.second.p.deadline with
        | none => rfl
        | some _ =>
          exact absurd (((hcdl'.1 (by rw [hx]; rfl)).2.2).resolve_right hsr')
            hFS.2.1
      have hpp0' : st'.extra.second.pp.deadline = none := by
        cases hx : st'.extra.second.pp.deadline with
        | none => rfl
        | some _ =>
          exact absurd (((hpd' (by rw [hx]; rfl)).2.2).resolve_right hsr') hFS.1
      have hito : _root_.AbstractPreprepare.InterruptTransitionOk (leader st)
          (decide (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome))
            st.extra.first
          (transition1 crypto codec tr ctx0 (some q)) :=
        (interruptTransitionOk_local_iff crypto codec ctx0 tr q d c
          _ _ _ _ hb).mpr ⟨rfl, decide_eq_true (nA.1 hlv),
              hdl, by rw [hpp0]; rfl, v, pf, oc, hci⟩
      have hf' : st'.extra.first.deadline = some (st.time + st.delay) := by
        rw [hppD, decide_eq_true hito, decide_eq_false hnappd']
        exact preprepare_nextExtra_deadline_new _ _ _ _ _ _ _ _ _
          (decide_eq_false (fun h => hnr1 h.1)) v pf oc hst rfl
          (preprepareInterrupt_local crypto codec ctx0 tr q d c hb v pf oc hci)
      rw [interpretDeadline_of_pp _ _ _ _ hnacd' hsr' (hlvd.mpr (nA.1 hlv))
        hc0' hFS.2.2 hp0' hFS.2.1 hpp0' hFS.1 hf']
      unfold AbstractHotStuffRound.ValidAcquireDeadline
      simp only [Option.isSome_some, Option.get!_some, true_and]
      unfold Time at *
      constructor <;> omega
    have KB4 : dsend.isNone →
        ¬ AbstractHotStuffRound.HonestSendTransitionOk sp atr →
        interpretDeadline st.delay st'.extra st'.nodes = none := by
      intro hdn hnh
      by_cases hlv : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome
      swap
      · exact interpretDeadline_none _ _ _
            (Or.inr (Or.inl (fun h => hlv (hlvd.mp h))))
      have hpp0 : st.extra.first.send = none := by
        cases hx : st.extra.first.send with
        | none => rfl
        | some _ =>
          have := hDS2 (nA.2 hlv) (by rw [hx]; rfl)
          rw [Option.isNone_iff_eq_none] at hdn
          rw [hdn] at this; cases this
      have hnito : ¬ _root_.AbstractPreprepare.InterruptTransitionOk (leader st)
          (decide (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome))
            st.extra.first
          (transition1 crypto codec tr ctx0 (some q)) := fun h => by
        obtain ⟨hl, -, hdl, -, v, pf, oc, hci⟩ :=
          (interruptTransitionOk_local_iff crypto codec ctx0 tr q d c
              l _ _ _ hb).mp h
        exact hnh (hhon.mpr ⟨hl, hdl, nA.2 hlv, by
          rw [interpretSend_none_of st hpp0 (nA.2 hlv)]; rfl, v, pf, oc, hci⟩)
      have hpp0' : st'.extra.first.send = none := by
        rw [hppS, decide_eq_false hnito, preprepare_nextExtra_send_keep _
          _ _ _ _ _ _ _ _ (decide_eq_false (fun h => hnr1 h.1)), hpp0]
      have hIS' : interpretSend st' = none :=
          interpretSend_none_of st' hpp0' (nA'.2 (hlv'.mpr hlv))
      obtain ⟨hcp, hpcp, hpi⟩ := sends_causal crypto codec st' hinv' hcnode'
      have hps' : ¬ (computePrepareSend st'.nodes).isSome := fun h => by
        have := hpi h; rw [hIS'] at this; cases this
      have hcs' : ¬ (computeCommitSend st'.nodes).isSome :=
          fun h => hps' (hcp h)
      have hpcs' : ¬ (computePrecommitSend st'.nodes).isSome :=
          fun h => hps' (hpcp h)
      refine interpretDeadline_none _ _ _ (Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩))
      · cases hx : st'.extra.second.c.deadline with
        | none => rfl
        | some _ =>
          exact absurd (((hcdl'.2 (by rw [hx]; rfl)).2.2).resolve_right hsr').1
            hcs'
      · cases hx : st'.extra.second.p.deadline with
        | none => rfl
        | some _ =>
          exact absurd (((hcdl'.1 (by rw [hx]; rfl)).2.2).resolve_right hsr').1
            hpcs'
      · cases hx : st'.extra.second.pp.deadline with
        | none => rfl
        | some _ =>
          exact absurd (((hpd' (by rw [hx]; rfl)).2.2).resolve_right hsr').1 hps'
      · exact Option.isNone_iff_eq_none.mp
          (hps6'
              ⟨by rw [hpp0']; rfl, by
                   rw [hL]; rw [hlen, hN, nextNodes_isSome]; exact hlv⟩)
    have KB5 : ∀ w, interpretDeadline st.delay st'.extra st'.nodes = some w →
        AbstractHotStuffRound.ValidAcquireDeadline
          (interpretDeadline st.delay st'.extra st'.nodes) st.time st.delay ∧
        ¬ ((interpretDeadline st.delay st.extra st.nodes).isSome ∧
          (interpretDeadline st.delay st.extra st.nodes).get! < w) := by
      intro w hw
      obtain ⟨-, hlvw, hcases⟩ := interpretDeadline_some_cases _ _ _ w hw
      have hlv : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome :=
          hlvd.mp hlvw
      rw [hw]
      unfold AbstractHotStuffRound.ValidAcquireDeadline
      simp only [Option.isSome_some, Option.get!_some, true_and]
      have hold : ∀ Dv, interpretDeadline st.delay st.extra st.nodes = some Dv →
          (st.extra.second.c.deadline = some Dv ∧
            ReadyCommit st.extra.second.c.params st.nodes) ∨
          (st.extra.second.c.deadline = none ∧ ∃ pv,
            st.extra.second.p.deadline = some pv ∧
            Dv = pv + (3 * st.delay + 3) + 1 ∧ st.time ≤ pv + 1 ∧
            ReadyPrecommit st.extra.second.p.params st.nodes) ∨
          (st.extra.second.c.deadline = none ∧
            st.extra.second.p.deadline = none ∧ ∃ ppv,
            st.extra.second.pp.deadline = some ppv ∧
            Dv = ppv + 2 * ((3 * st.delay + 3) + 1) ∧ st.time ≤ ppv + 1 ∧
            ReadyPrepare st.extra.second.pp.params st.nodes) ∨
          (st.extra.second.c.deadline = none ∧
            st.extra.second.p.deadline = none ∧
            st.extra.second.pp.deadline = none ∧ ∃ fv,
            st.extra.first.deadline = some fv ∧
            Dv = fv + 3 * ((3 * st.delay + 3) + 1) ∧ st.time ≤ fv + 1) := by
        intro Dv hDv
        rcases (interpretDeadline_some_cases _ _ _ Dv hDv).2.2 with
          hc | ⟨hc0, -, pv, hp, hDp⟩ |
            ⟨hc0, -, hp0, -, ppv, hpp, hDpp⟩ |
            ⟨hc0, -, hp0, -, hpp0, -, fv, hf, hDf⟩
        · exact Or.inl ⟨hc,
            ((hcdl.2 (by rw [hc]; rfl)).2.2).resolve_right hsr⟩
        · obtain ⟨ht, -, hU⟩ := hcdl.1 (by rw [hp]; rfl)
          rw [hp] at ht
          exact Or.inr (Or.inl ⟨hc0, pv, hp, hDp, by simpa using ht,
            hU.resolve_right hsr⟩)
        · obtain ⟨ht, -, hU⟩ := hpd (by rw [hpp]; rfl)
          rw [hpp] at ht
          exact Or.inr (Or.inr (Or.inl
            ⟨hc0, hp0, ppv, hpp, hDpp, by simpa using ht,
              hU.resolve_right hsr⟩))
        · obtain ⟨ht, -, -, -⟩ := hppd (by rw [hf]; rfl)
          rw [hf] at ht
          exact Or.inr (Or.inr (Or.inr
            ⟨hc0, hp0, hpp0, fv, hf, hDf, by simpa using ht⟩))
      rcases hcases with hc' | ⟨hc0', hncU', pv', hp', hw'⟩ |
          ⟨hc0', hncU', hp0', hnpcU', ppv', hpp', hw'⟩ |
          ⟨hc0', hncU', hp0', hnpcU', hpp0', hnpU', fv', hf', hw'⟩
      ·
        obtain ⟨ht, hu, -⟩ := hcdl'.2 (by rw [hc']; rfl)
        simp only [hc', hTm, hDy, Option.get!_some] at ht hu
        refine ⟨by unfold Time at *; constructor <;> omega, ?_⟩
        rintro ⟨hDs, hlt⟩
        obtain ⟨Dv, hDv⟩ := Option.isSome_iff_exists.mp hDs
        rw [hDv, Option.get!_some] at hlt
        have hc's : st'.extra.second.c.deadline.isSome := by rw [hc']; rfl
        rcases hold Dv hDv with ⟨hc, hcU⟩ | ⟨hc0, pv, -, hDp, htp, -⟩ |
            ⟨hc0, -, ppv, -, hDpp, htpp, -⟩ | ⟨hc0, -, -, fv, -, hDf, htf⟩
        · have := hcle hc's (by rw [hc]; rfl) hcU
          rw [hc', hc] at this; simp only [Option.get!_some] at this
          unfold Time at *; omega
        · have := (hcin (st.time + (3 * st.delay + 3)) (Nat.le_refl _)
            hc's hc0).2
          rw [hc'] at this; simp only [Option.get!_some] at this
          unfold Time at *; omega
        · have := (hcin (st.time + (3 * st.delay + 3)) (Nat.le_refl _)
            hc's hc0).2
          rw [hc'] at this; simp only [Option.get!_some] at this
          unfold Time at *; omega
        · have := (hcin (st.time + (3 * st.delay + 3)) (Nat.le_refl _)
            hc's hc0).2
          rw [hc'] at this; simp only [Option.get!_some] at this
          unfold Time at *; omega
      ·
        obtain ⟨ht, hu, -⟩ := hcdl'.1 (by rw [hp']; rfl)
        simp only [hp', hTm, hDy, Option.get!_some] at ht hu
        refine ⟨by rw [hw']; unfold Time at *; constructor <;> omega, ?_⟩
        rintro ⟨hDs, hlt⟩
        obtain ⟨Dv, hDv⟩ := Option.isSome_iff_exists.mp hDs
        rw [hDv, Option.get!_some] at hlt
        have hp's : st'.extra.second.p.deadline.isSome := by rw [hp']; rfl
        rcases hold Dv hDv with ⟨-, hcU⟩ | ⟨-, pv, hp, hDp, -, hpcU⟩ |
            ⟨-, hp0, ppv, -, hDpp, htpp, -⟩ | ⟨-, hp0, -, fv, -, hDf, htf⟩
        · exact hncU' ((hsd.2.1 h1 hlatch hqs (fun _ _ _ _ _ => hnrs) hRK0 hsr').2.2 hcU)
        · have := hpcle hp's (by rw [hp]; rfl) hpcU
          rw [hp', hp] at this; simp only [Option.get!_some] at this
          unfold Time at *; omega
        · have := (hpcin (st.time + (3 * st.delay + 3)) (Nat.le_refl _)
            hp's hp0).2
          rw [hp'] at this; simp only [Option.get!_some] at this
          unfold Time at *; omega
        · have := (hpcin (st.time + (3 * st.delay + 3)) (Nat.le_refl _)
            hp's hp0).2
          rw [hp'] at this; simp only [Option.get!_some] at this
          unfold Time at *; omega
      ·
        obtain ⟨ht, hu, -⟩ := hpd' (by rw [hpp']; rfl)
        simp only [hpp', hTm, hDy, Option.get!_some] at ht hu
        refine ⟨by rw [hw']; unfold Time at *; constructor <;> omega, ?_⟩
        rintro ⟨hDs, hlt⟩
        obtain ⟨Dv, hDv⟩ := Option.isSome_iff_exists.mp hDs
        rw [hDv, Option.get!_some] at hlt
        have hpp's : st'.extra.second.pp.deadline.isSome := by rw [hpp']; rfl
        rcases hold Dv hDv with ⟨-, hcU⟩ | ⟨-, pv, -, -, -, hpcU⟩ |
            ⟨-, -, ppv, hpp, hDpp, -, hpU⟩ | ⟨-, -, hpp0, fv, -, hDf, htf⟩
        · exact hncU' ((hsd.2.1 h1 hlatch hqs (fun _ _ _ _ _ => hnrs) hRK0 hsr').2.2 hcU)
        · exact hnpcU' ((hsd.2.1 h1 hlatch hqs (fun _ _ _ _ _ => hnrs) hRK0 hsr').2.1 hpcU)
        · have := hple hpp's (by rw [hpp]; rfl) hpU
          rw [hpp', hpp] at this; simp only [Option.get!_some] at this
          unfold Time at *; omega
        · have := (hpin (st.time + (3 * st.delay + 3)) (Nat.le_refl _)
            hpp's hpp0).2
          rw [hpp'] at this; simp only [Option.get!_some] at this
          unfold Time at *; omega
      ·
        obtain ⟨ht, hu, -, -⟩ := hppd' (by rw [hf']; rfl)
        simp only [hf', hTm, hDy, Option.get!_some] at ht hu
        refine ⟨by rw [hw']; unfold Time at *; constructor <;> omega, ?_⟩
        rintro ⟨hDs, hlt⟩
        obtain ⟨Dv, hDv⟩ := Option.isSome_iff_exists.mp hDs
        rw [hDv, Option.get!_some] at hlt
        rcases hold Dv hDv with ⟨-, hcU⟩ | ⟨-, pv, -, -, -, hpcU⟩ |
            ⟨-, -, ppv, -, -, -, hpU⟩ | ⟨-, -, -, fv, hf, hDf, -⟩
        · exact hncU' ((hsd.2.1 h1 hlatch hqs (fun _ _ _ _ _ => hnrs) hRK0 hsr').2.2 hcU)
        · exact hnpcU' ((hsd.2.1 h1 hlatch hqs (fun _ _ _ _ _ => hnrs) hRK0 hsr').2.1 hpcU)
        · exact hnpU' ((hsd.2.1 h1 hlatch hqs (fun _ _ _ _ _ => hnrs) hRK0 hsr').1 hpU)
        ·
          obtain ⟨-, -, hstab, -⟩ := hppd (by rw [hf]; rfl)
          have hpps : st.extra.first.send.isSome := by
            by_contra hn
            have := hps6 ⟨by simpa using hn, hlv⟩
            rw [hf] at this; cases this
          have hnito : ¬ _root_.AbstractPreprepare.InterruptTransitionOk
              (leader st)
              (decide
                  (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome))
                st.extra.first
              (transition1 crypto codec tr ctx0 (some q)) := fun h => by
            have := ((interruptTransitionOk_local_iff crypto codec ctx0 tr q d
              c l _ _ _ hb).mp h).2.2.2.1
            rw [Option.isNone_iff_eq_none] at this
            rw [this] at hpps; cases hpps
          have hnappd' : ¬ AllPreprepareDelivered st'.nodes :=
            (hEpp.2.2.1 (by rw [hf']; rfl)).2.1
          have hkeep : st'.extra.first.deadline = st.extra.first.deadline := by
            rw [hppD, decide_eq_false hnito, decide_eq_false hnappd']
            exact preprepare_nextExtra_deadline_keep _ _ _ _ _ _ _ _ _
              (decide_eq_false hnr1) (decide_eq_false (fun h => hnr1 h.1)) hstab
                rfl (by rw [hf]; rfl)
          rw [hf', hf] at hkeep
          cases hkeep
          rw [hDf, hw'] at hlt
          exact lt_irrefl _ hlt
    rw [hDy]
    by_cases b1 : decide (AllCommitDelivered st'.nodes) = true
    · unfold AbstractHotStuffRound.nextDeadline
      rw [ite_eq_left_of_eq_true _ _ (eq_true b1)]
      exact interpretDeadline_none _ _ _ (Or.inl (of_decide_eq_true b1))
    have hnacd' : ¬ AllCommitDelivered st'.nodes :=
        fun h => b1 (decide_eq_true h)
    exact nextDeadline_eq_witness _ _ _ _ _ _ _ _ _ _ (Bool.eq_false_iff.mpr b1)
      (fun hds hDs hps =>
        (fun ⟨hlv, hpps⟩ => KB2 hpps (nA.1 hlv) hDs
        (of_decide_eq_true hps) hnacd') (hDS1 hds))
      (fun hst hn => KB3 hst (hNS'.mp hn) hnacd')
      (fun hdn hnn => KB4 hdn (fun h => hnn (hNS'.mpr h)))
      KB5

theorem reachable_context_ok_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)

    (h1 : Invar crypto codec st)
    (hlatch : LatchStep st tr)
    (h2 : InterpretContextOk st)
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
    (h4 :
      let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
      match tr.base with
      | .local_ dest ctx _ =>
        dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome
        →
        AbstractHotStuffRound.ValidContextExtra ast.extra ctx.unseal_ ∧
        AbstractHotStuffRound.ValidContextNodes ast.nodes ctx.unseal_
      | .global _ => True) :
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
    InterpretContextOk st' := by
  exact reachable_context_ok_next_aux pcall0 crypto cparams codec st tr qy h1
    hlatch h2 h3 h4

theorem computeSendBy_congr (f : Node → Option ViewValue)
    (nodes nodes' : List (Option Node)) (h1 : nodes'.length = nodes.length)
    (h2 : ∀ i : Nat, i < nodes.length → nodes'[i]!.isSome = nodes[i]!.isSome)
    (h3 : ∀ i : Nat, i < nodes.length → nodes[i]!.isSome → f nodes'[i]!.get! =
        f nodes[i]!.get!) : computeSendBy f nodes' = computeSendBy f nodes := by
  have hhon : AbstractHotStuffRound.seqHonest nodes' =
      AbstractHotStuffRound.seqHonest nodes := by
    apply List.ext_getElem
    · simp [AbstractHotStuffRound.seqHonest, EnumeratedNetwork.honestNodes, h1]
    · intro i hi hi'
      have hil : i < nodes.length := by
        simpa [AbstractHotStuffRound.seqHonest,
            EnumeratedNetwork.honestNodes] using hi'
      have := h2 i hil
      rw [getElem!_pos nodes' i (by omega), getElem!_pos nodes i hil] at this
      simpa [AbstractHotStuffRound.seqHonest,
          EnumeratedNetwork.honestNodes] using this
  have hsends : nodesSendsBy f nodes' = nodesSendsBy f nodes := by
    apply List.ext_getElem
    · rw [nodesSendsBy_length, nodesSendsBy_length, h1]
    · intro i hi hi'
      have hil :
          i < nodes.length := by rw [nodesSendsBy_length] at hi'; exact hi'
      rw [← getElem!_pos _ i hi, ← getElem!_pos _ i hi',
        nodesSendsBy_at f nodes i hil,
        nodesSendsBy_at f nodes' i (by omega), h2 i hil]
      by_cases hn : nodes[i]!.isSome
      · simp only [hn, ↓reduceIte]; exact h3 i hil hn
      · simp only [hn, Bool.false_eq_true, ↓reduceIte]
  unfold computeSendBy
  rw [hhon, hsends, h1]
  dsimp only
  split_ifs with ha hb hb
  · exact h3 _ ha.1 (by rw [← h2 _ ha.1]; exact ha.2)
  · exact absurd ⟨ha.1, by rw [← h2 _ ha.1]; exact ha.2⟩ hb
  · exact absurd ⟨hb.1, by rw [h2 _ hb.1]; exact hb.2⟩ ha
  · rfl

theorem abstract_nextBase_send {Private Message Nonce : Type}
    (pcall0 : Codec.Bytes Message → AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHotStuffRound.State Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce) :
    (AbstractHotStuffRound.nextBase (pcall0 codec) crypto codec st tr).send =
      match tr.base with
      | .global _ => st.extra.send
      | .local_ dest ctx _ =>
        if dest < st.nodes.length ∧ st.nodes[dest]!.isSome then
          (AbstractHotStuffRound.nextExtra (pcall0 codec) crypto codec
            (AbstractHotStuffRound.proxy ctx.unseal_
              (pcall0 codec) crypto st st.nodes[dest]!.get!)
            (AbstractHotStuffRound.summarize
              (AbstractHotStuffRound.nextNodes (pcall0 codec) crypto codec
                  st tr) ctx.unseal_)
            tr).send
        else st.extra.send := by
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · simp only [AbstractHotStuffRound.nextBase_old, hb]
  · simp only [AbstractHotStuffRound.nextBase_old, hb]
    by_cases h1 : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · simp only [h1, not_true_eq_false, ↓reduceIte, and_self]
    · simp only [h1, not_false_eq_true, ↓reduceIte]

theorem interpretPreprepareProof_some {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4)
    (u : PreprepareAPI.UnsealQ) (st : State P1 P2 P3 P4) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature) (m : M1)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hdec : codec.dec msg = some (.first m))
    (hacc : _root_.AbstractPreprepare.AcceptMessage (codecPP codec) u
      pcall.first st.extra.first
      (decide (LeaderOkC st)) st.nodes[d]!.get!.first d (.message msg sigs)) :
    interpretPreprepareProofHelper codec pcall u
      (interpretPrivate st) d msg sigs =
        some (pcall.first.decode msg).get! := by
  unfold interpretPreprepareProofHelper interpretPrivate
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by simp [hdec], by simp [hdec], hd⟩),
    ite_eq_left_of_eq_true _ _
      (eq_true (show _root_.AbstractPreprepare.AcceptMessage _ _ _ _
      (decide (LeaderOkNodes (leader st) st.nodes)) _ _ _ from hacc))]

theorem reachable_nextExtra_send {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (h1 : Invar crypto codec st) (hlatch : LatchStep st tr) (h2 :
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

    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }
    let avv := interpretPrivateCall pcall0

    (interpretExtraState codec st').send =
      (AbstractHotStuffRound.nextBase (avv codec) crypto codec ast
          atr).send := by
  intro pcall spec1 spec2 spec3 spec4 ctx0 st' ast atr avv
  rw [abstract_nextBase_send]
  have hatr : atr.base = tr.base := rfl
  rw [hatr]
  show interpretSend st' = _
  have hA : ast.extra.send = interpretSend st := rfl
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · obtain ⟨hn, he⟩ := next_global pcall crypto codec ctx0 st tr qy g hb
    dsimp only
    rw [hA]
    unfold interpretSend LeaderOkA RetiredAt HotStuffRoundRestriction.leader
    rw [show st'.nodes = st.nodes from hn, show st'.extra = st.extra from he]
  have hvalid := interpretNodes_valid codec st d
  by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
  swap
  · have hd' : ¬ (d < ast.nodes.length ∧ ast.nodes[d]!.isSome) :=
        fun h => hd (hvalid.mp h)
    dsimp only
    simp only [hd', ↓reduceIte]
    rw [hA]
    have hq :=
        (queryValidity_local crypto codec _ st tr.base qy d c l hb h2).2 hd
    subst hq
    have hst : st' = st :=
        next_noop_local pcall crypto codec ctx0 st tr d c l hb hd
    rw [hst]
  have hd' : d < ast.nodes.length ∧ ast.nodes[d]!.isSome := hvalid.mpr hd
  dsimp only
  simp only [hd', and_self, ↓reduceIte]
  unfold AbstractHotStuffRound.nextExtra
  rw [hatr, hb]
  dsimp only
  obtain ⟨q, hq, hq1, hq2, hq3, hq4⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h2 hb hd
  subst hq
  have hs : Sane st := h1
  have hqs := queryValidity_some crypto codec _ st tr.base (some q) h2
  have F :=
      nextNodes_node_facts pcall crypto codec ctx0 st tr (some q) hs hlatch hqs
  have hS' : Sane st' := reachable_invar_next pcall0 crypto cparams codec st tr
      (some q) h1 hlatch h2
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr (some q) :=
      hN
  have hEx := nextExtra_local pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
  rw [← hE] at hEx
  replace hEx : st'.extra = _ := hEx
  have hpp' := congrArg (fun e => e.first.send) hEx
  dsimp only at hpp'
  obtain ⟨x1, x2⟩ := nextExtra_local_pp_send pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
  rw [← hE] at x1 x2
  obtain ⟨-, -, -, -, hlen, hL⟩ :=
      leader_next pcall crypto codec ctx0 st tr (some q)
  replace hlen : st'.nodes.length = st.nodes.length := hlen
  replace hL : HotStuffRoundRestriction.leader st' =
      HotStuffRoundRestriction.leader st := hL
  have hnode : ast.nodes[d]!.get! = interpretNodeHelper st.nodes[d]!.get! := by
    show (ProofBuilder.semiInterpretNodes interpretNode codec st)[d]!.get! = _
    rw [getElem!_interpretNodes]
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hd.2
    rw [hn]; rfl
  set sp := AbstractHotStuffRound.proxy c.unseal_ (avv codec) crypto ast
    ast.nodes[d]!.get!
    with hsp
  have hsps : sp.extra.send = interpretSend st := rfl
  have hlok : sp.leaderok = decide (LeaderOkA st) :=
      proxy_leaderok c.unseal_ _ crypto codec st _
  have hLsp : AbstractHotStuffRound.leader sp.extra.params sp.size =
      HotStuffRoundRestriction.leader st :=
    abstract_leader_interpret codec st
  have hstime : sp.time = st.time := rfl
  have hnb : ¬ AbstractHotStuffRound.Broken sp.extra sp.node atr := by
    rintro (h | ⟨-, h⟩)
    · have : sp.extra.broken = decide (¬ Sane st) := rfl
      rw [this] at h; exact absurd (of_decide_eq_true h) (not_not.mpr hs)
    · apply h
      show AbstractHotStuffRound.RetireOk ast.nodes[d]!.get! atr
      rw [hnode]
      unfold AbstractHotStuffRound.RetireOk
      rw [hatr, hb]
      intro hr
      exact latchStep_local st tr d c l hlatch hb hd
          (by simpa [interpretNodeHelper] using hr)
  simp only [hnb, ↓reduceIte]
  have hRet : AbstractHotStuffRound.Retiring st.time atr ↔
      RetiringStep st tr := by
    unfold AbstractHotStuffRound.Retiring RetiringStep; rw
        [hatr, hb]; exact Iff.rfl
  by_cases hLR : RetiringStep st tr ∧ LeaderOkA st ∧
      d = HotStuffRoundRestriction.leader st
  ·
    obtain ⟨hrs, hla, hdl⟩ := hLR
    have hlrt : (decide (AbstractHotStuffRound.Retiring sp.time atr) &&
        sp.leaderok && decide
          (d = AbstractHotStuffRound.leader sp.extra.params sp.size)) =
          true := by
      rw [hlok, hLsp, hstime]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hRet.2 hrs, hla⟩, hdl⟩
    simp only [hlrt, ↓reduceIte]
    have hs'0 : st'.extra.first.send = none := (x1
          ⟨(transition1_retiring crypto codec tr ctx0 q d c l st hb).2 hrs,
          hdl⟩).1
    obtain ⟨hdr, -, -, -⟩ :=
      nextNodes_dest_retired pcall crypto codec ctx0 st tr q d c l hs hlatch
      hb hd
    obtain ⟨-, hpp2, hp', -, -⟩ := hdr hrs
    have hcpsEq : computePrepareSend st'.nodes =
        computePrepareSend st.nodes := by
      rw [computePrepareSend_by, computePrepareSend_by]
      apply computeSendBy_congr _ _ _ hlen
          (fun i _ => by rw [hN, nextNodes_isSome])
      intro i hi hsi
      by_cases hid : i = d
      · subst hid
        show st'.nodes[i]!.get!.second.pp.send =
            st.nodes[i]!.get!.second.pp.send
        rw [hN, hp']
      · show st'.nodes[i]!.get!.second.pp.send =
            st.nodes[i]!.get!.second.pp.send
        rw [hN, nextNodes_getElem!_ne pcall crypto codec ctx0 st tr (some q) i
          (by rw [hb]; exact Ne.symm hid)]
    have hIS'n : ¬ (computePrepareSend st.nodes).isSome →
        interpretSend st' = none := by
      intro hc
      unfold interpretSend; dsimp only
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hs'0])),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h => hc (hcpsEq ▸ h.2)))]
    have hatrs : atr.abs.send = interpretSend st' := rfl
    by_cases hgood :
        (sp.extra.ctxok && decide (AbstractHotStuffRound.ValidContextExtra
        sp.extra c.unseal_ ∧ sp.xz.validContext = true ∧
          AbstractHotStuffRound.RetireOk sp.node atr)) = true
    · simp only [hgood, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hok : InterpretContextOk st := by
        simp only [Bool.and_eq_true] at hgood; exact of_decide_eq_true hgood.1
      by_cases hs0 : st.extra.first.send.isSome
      · have hIS : interpretSend st = some
              (st.extra.first.send.get!.1,
                some st.extra.first.send.get!.2) := by
          unfold interpretSend; simp [hs0]
        rw [hsps, hIS]
        simp only [Option.isSome_some, true_and, Option.get!_some]
        by_cases hc : (computePrepareSend st.nodes).isSome
        ·
          obtain ⟨k, hk, hkn, hks⟩ := computePrepareSend_isSome_node st.nodes hc
          have hkp :
              st.nodes[k]!.get!.second.pp.send.isSome := by rw [hks]; exact hc
          have hval := hok.2.2.2.2.1 k ⟨hk, hkn⟩
          have hv := hval.2.2.2.2.2.2.2.2.1 ⟨leaderOkA_to_c st hla, hs0, hkp⟩
          have hnla' : ¬ LeaderOkA st' := by
            rintro ⟨-, -, hr⟩
            apply hr
            unfold RetiredAt
            left
            rw [hL, ← hdl, hN, hpp2]
            show (_ || _) = true
            rw [hs0]
            simp only [Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
            exact Or.inr hdl
          have hIS' : interpretSend st' =
              some ((computePrepareSend st.nodes).get!, none) := by
            unfold interpretSend; dsimp only
            rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hs'0])),
              ite_eq_left_of_eq_true _ _
                (eq_true ⟨hnla', by rw [hcpsEq]; exact hc⟩), hcpsEq]
          have hcv : (computePrepareSend st.nodes).get! =
              st.extra.first.send.get!.1 := by rw [← hks]; exact hv
          rw [hIS', hcv]
          rw [ite_eq_left_of_eq_true _ _
              (eq_true (Or.inr (by rw [hatrs, hIS', hcv])))]
        · rw [hIS'n hc]
          have hnv : ¬ (sp.xz.voted = true) := by
            show ¬ decide (AbstractHotStuffRound.SomeVoted ast.nodes) = true
            rw [decide_eq_true_eq, AbstractHotStuffRound.someVoted_iff]
            rintro ⟨i, hi, hin, hv⟩
            have hi' := (interpretNodes_valid codec st i).mp ⟨hi, hin⟩
            have hn :
                ast.nodes[i]!.get! = interpretNodeHelper st.nodes[i]!.get! := by
              show (ProofBuilder.semiInterpretNodes interpretNode codec
                  st)[i]!.get! = _
              rw [getElem!_interpretNodes]
              obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hi'.2
              rw [hn]; rfl
            rw [hn] at hv
            have hni := hs.1 i hi'
            have hci := hok.2.2.2.2.1 i hi'
            rcases hv with hv | hv | hv | hv
            ·
              exact hc (hci.2.2.2.2.2.2.1
                  (by simpa [interpretNodeHelper] using hv)).1
            ·
              exact hc (hni.2.2.2.2.2.2.2.2.2.1
                  (by simpa [interpretNodeHelper] using hv)).1
            · have hpr : st.nodes[i]!.get!.second.pp.recv.isSome := by
                simp only [interpretNodeHelper] at hv
                split at hv
                · assumption
                · simp at hv
              exact hc (hni.2.2.2.2.2.2.1 hpr).1
            ·
              have hpr : st.nodes[i]!.get!.second.p.recv.isSome := by
                simp only [interpretNodeHelper] at hv
                split at hv
                · assumption
                · simp at hv
              obtain ⟨k, hk, hkn, hks⟩ := computePrecommitSend_isSome_node
                st.nodes (hci.2.1 hpr).1
              exact hc ((hs.1 k ⟨hk, hkn⟩).2.2.2.2.2.2.2.2.2.1
                (by rw [hks]; exact (hci.2.1 hpr).1)).1
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by
            rintro (h | h)
            · exact hnv h
            · rw [hatrs, hIS'n hc] at h; simp at h))]
      ·
        have hc : ¬ (computePrepareSend st.nodes).isSome := by
          intro hc
          obtain ⟨k, hk, hkn, hks⟩ := computePrepareSend_isSome_node st.nodes hc
          have hkp :
              st.nodes[k]!.get!.second.pp.send.isSome := by rw [hks]; exact hc
          exact hs0 ((hs.1 k ⟨hk, hkn⟩).2.2.2.2.2.2.2.2.2.2.1
              ⟨hkp, leaderOkA_to_c st hla⟩)
        have hIS : interpretSend st = none := by
          unfold interpretSend; dsimp only
          rw [ite_eq_right_of_eq_false _ _ (eq_false hs0),
            ite_eq_right_of_eq_false _ _ (eq_false (fun h => h.1 hla))]
        rw [hIS'n hc, hsps, hIS]
        simp only [Option.isSome_none, Bool.false_eq_true,
            false_and, ↓reduceIte]
    · rw [Bool.not_eq_true] at hgood
      simp only [hgood, Bool.not_false, ↓reduceIte]
      exact hatrs.symm
  · have hlrf : (decide (AbstractHotStuffRound.Retiring sp.time atr) &&
        sp.leaderok && decide
          (d = AbstractHotStuffRound.leader sp.extra.params sp.size)) =
          false := by
      rw [hlok, hLsp, hstime, Bool.eq_false_iff]
      intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact hLR ⟨hRet.1 h.1.1, h.1.2, h.2⟩
    simp only [hlrf, Bool.false_eq_true, ↓reduceIte]
    have hhon := honest_send_iff (avv codec) crypto codec st
        ast.nodes[d]!.get! atr d c l hb
    have hlr1 : LeaderOkA st → ¬ (_root_.AbstractPreprepare.Retiring st.time
        (transition1 crypto codec tr ctx0 (some q)) ∧
          d = HotStuffRoundRestriction.leader st) := fun ha h =>
      hLR ⟨(transition1_retiring crypto codec tr ctx0 q d c l st hb).1 h.1, ha,
          h.2⟩
    have hlv' : LeaderOkA st' → LeaderOkA st := by
      rintro ⟨h1', h2', h3'⟩
      rw [hL] at h1' h2' h3'
      have h1'' : HotStuffRoundRestriction.leader st <
          st.nodes.length := by rw [hlen] at h1'; exact h1'
      have h2'' : st.nodes[HotStuffRoundRestriction.leader st]!.isSome := by
        rw [hN, nextNodes_isSome] at h2'; exact h2'
      refine ⟨h1'', h2'', fun hr => h3' ?_⟩
      rw [hN]; exact (F _ ⟨h1'', h2''⟩).2.2.2.1 hr
    by_cases hs0 : st.extra.first.send.isSome
    ·
      have hla : LeaderOkA st := hs.2.2.2.2.2.2.2.2.2.2.2.1 hs0
      have hsame := (pp_send_next pcall crypto codec ctx0 st tr (some q)
        (by rw [hb]; exact fun h => hlr1 hla
             ⟨(transition1_retiring crypto codec tr ctx0 q d c l st
          hb).2 h.1, h.2⟩)).1 hs0
      replace hsame : st'.extra.first.send = st.extra.first.send := hsame
      have hIS : interpretSend st = some
            (st.extra.first.send.get!.1, some st.extra.first.send.get!.2) := by
        unfold interpretSend; simp [hs0]
      have hIS' : interpretSend st' = interpretSend st := by
        rw [hIS]; unfold interpretSend; simp [hsame, hs0]
      rw [hIS', AbstractHotStuffRound.nextSend, hsps, hIS]
      simp
    by_cases hlv : LeaderOkA st
    ·
      have hIS : interpretSend st = none := by
        unfold interpretSend; dsimp only
        rw [ite_eq_right_of_eq_false _ _ (eq_false hs0),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => h.1 hlv))]
      have hnm : ¬ AbstractHotStuffRound.MaliciousSendTransitionOk
          (avv codec) crypto sp atr := by
        unfold AbstractHotStuffRound.MaliciousSendTransitionOk
        rw [hatr, hb, hlok]
        rintro ⟨-, h, -⟩
        exact h (decide_eq_true hlv)
      simp only [hnm, ↓reduceIte, AbstractHotStuffRound.nextSend, hsps, hIS,
                 Option.isSome_none,
        Bool.false_eq_true]
      have hlvh : HotStuffRoundRestriction.leader st < st.nodes.length ∧
          st.nodes[HotStuffRoundRestriction.leader st]!.isSome :=
          ⟨hlv.1, hlv.2.1⟩
      by_cases hito : _root_.AbstractPreprepare.InterruptTransitionOk
          (HotStuffRoundRestriction.leader st)
          (decide (HotStuffRoundRestriction.leader st < st.nodes.length ∧
              st.nodes[HotStuffRoundRestriction.leader st]!.isSome))
            st.extra.first
          (transition1 crypto codec tr ctx0 (some q))
      · obtain ⟨hl, -, hdl, -, v, pf, oc, hci⟩ :=
          (interruptTransitionOk_local_iff crypto codec ctx0 tr q d c l _
              _ _ hb).mp hito
        subst hl
        have hs' : st'.extra.first.send = some (v, pf) := by
          rw [hpp', decide_eq_true hito, decide_eq_false (hlr1 hlv)]
          exact preprepare_nextExtra_send_new _ _ _ _ _ _ _ _ _ rfl v pf oc
            (preprepareInterrupt_local crypto codec ctx0 tr q d c
                hb v pf oc hci)
        have hh : AbstractHotStuffRound.HonestSendTransitionOk sp atr :=
          hhon.mpr ⟨rfl, hdl, hlv, by rw [hIS]; rfl, v, pf, oc, hci⟩
        simp only [hh, ↓reduceIte, hci, Option.isSome_some]
        unfold interpretSend
        simp [hs']
      · have hs' : st'.extra.first.send = none := by
          rw [hpp', decide_eq_false hito, decide_eq_false (hlr1 hlv),
            preprepare_nextExtra_send_keep _ _ _ _ _ _ _ _ _ rfl]
          simpa using hs0
        have hh : ¬ AbstractHotStuffRound.HonestSendTransitionOk sp atr := by
          intro hh
          obtain ⟨hl, hdl, -, -, v, pf, oc, hci⟩ := hhon.mp hh
          exact hito
            ((interruptTransitionOk_local_iff crypto codec ctx0 tr q d c
            l _ _ _ hb).mpr
            ⟨hl, decide_eq_true hlvh, hdl, by simpa using hs0, v, pf, oc, hci⟩)
        simp only [hh, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
        have hla' : LeaderOkA st' := by
          refine
              ⟨by rw [hL, hlen]; exact hlv.1, by
                   rw [hL, hN, nextNodes_isSome]; exact hlv.2.1, ?_⟩
          intro hr
          rw [hL] at hr
          by_cases hdl : d = HotStuffRoundRestriction.leader st
          · subst hdl
            have hrs : ¬ RetiringStep st tr := fun h => hLR ⟨h, hlv, rfl⟩
            have := (F _ hd).2.2.2.2 hrs
            rw [← hN] at this
            exact hlv.2.2 (this.1 hr)
          · have hsame : st'.nodes[HotStuffRoundRestriction.leader st]! =
                st.nodes[HotStuffRoundRestriction.leader st]! := by
              rw [hN]; exact nextNodes_getElem!_ne pcall crypto codec ctx0
                st tr (some q) _ (by rw [hb]; exact hdl)
            rw [hsame] at hr; exact hlv.2.2 hr
        unfold interpretSend; dsimp only
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hs'])),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => h.1 hla'))]
    ·
      have hs' : st'.extra.first.send = none := by
        by_cases hlrt : _root_.AbstractPreprepare.Retiring st.time
            (transition1 crypto codec tr ctx0 (some q)) ∧
            d = HotStuffRoundRestriction.leader st
        · exact (x1 hlrt).1
        have hito : ¬ _root_.AbstractPreprepare.InterruptTransitionOk
            (HotStuffRoundRestriction.leader st)
            (decide (HotStuffRoundRestriction.leader st < st.nodes.length ∧
                st.nodes[HotStuffRoundRestriction.leader st]!.isSome))
              st.extra.first
            (transition1 crypto codec tr ctx0 (some q)) := by
          intro h
          obtain ⟨hl, hlo, hdl, -⟩ :=
            (interruptTransitionOk_local_iff crypto codec ctx0 tr q d c
                l _ _ _ hb).mp h
          have hlo' := of_decide_eq_true hlo
          have hr : RetiredAt st.nodes[d]!.get! := by
            rw [hdl]; by_contra hr; exact hlv ⟨hlo'.1, hlo'.2, hr⟩
          have hc := latchStep_local st tr d c l hlatch hb hd hr
          subst hl
          exact hlrt
            ⟨(transition1_retiring crypto codec tr ctx0 q d c _ st hb).2
            (by unfold RetiringStep; rw [hb]; exact ⟨hc, trivial⟩), hdl⟩
        rw [hpp', decide_eq_false hito, decide_eq_false hlrt,
          preprepare_nextExtra_send_keep _ _ _ _ _ _ _ _ _ rfl]
        simpa using hs0
      have hh : ¬ AbstractHotStuffRound.HonestSendTransitionOk sp atr :=
          fun h => hlv (hhon.mp h).2.2.1
      have hIS : interpretSend st = if (computePrepareSend st.nodes).isSome then
          some ((computePrepareSend st.nodes).get!, none) else none := by
        unfold interpretSend; dsimp only
        rw [ite_eq_right_of_eq_false _ _ (eq_false hs0)]
        by_cases hp : (computePrepareSend st.nodes).isSome
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hlv, hp⟩),
              ite_eq_left_of_eq_true _ _ (eq_true hp)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hp h.2)),
            ite_eq_right_of_eq_false _ _ (eq_false hp)]
      have hlv'' : ¬ LeaderOkA st' := fun h => hlv (hlv' h)
      have hIS' :
          interpretSend st' = if (computePrepareSend st'.nodes).isSome then
          some ((computePrepareSend st'.nodes).get!, none) else none := by
        unfold interpretSend; dsimp only
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hs']))]
        by_cases hp : (computePrepareSend st'.nodes).isSome
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hlv'', hp⟩),
              ite_eq_left_of_eq_true _ _ (eq_true hp)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hp h.2)),
            ite_eq_right_of_eq_false _ _ (eq_false hp)]
      simp only [hh, ↓reduceIte, AbstractHotStuffRound.nextSend, hsps]
      by_cases hps : (computePrepareSend st.nodes).isSome
      · rw [hIS', computePrepareSend_next pcall crypto codec ctx0 st tr (some q)
          (fun i hi hn hs'' => (F i ⟨hi, hn⟩).1 hs'') hps, hIS]
        simp [hps]
      · rw [hIS]
        simp only [hps, Bool.false_eq_true, ↓reduceIte, Option.isSome_none]
        rw [hIS']
        have hmsend : atr.abs.msend = (computePrepareSend st'.nodes).isSome :=
            rfl
        by_cases hps' : (computePrepareSend st'.nodes).isSome
        ·
          have hfresh : st.nodes[d]!.get!.second.pp.send = none ∧
              (st'.nodes[d]!.get!.second.pp.send).isSome := by
            by_contra hnf
            apply hps
            have heq : computePrepareSend st'.nodes =
                computePrepareSend st.nodes := by
              rw [computePrepareSend_by, computePrepareSend_by]
              apply computeSendBy_congr _ _ _ hlen
                  (fun i _ => by rw [hN, nextNodes_isSome])
              intro i hi hsi
              by_cases hid : i = d
              · subst hid
                by_cases h0 : st.nodes[i]!.get!.second.pp.send.isSome
                · rw [hN]; exact (F i ⟨hi, hsi⟩).1 h0
                · have h0' : st.nodes[i]!.get!.second.pp.send = none :=
                      Option.not_isSome_iff_eq_none.mp h0
                  have : ¬ (st'.nodes[i]!.get!.second.pp.send).isSome :=
                      fun h => hnf ⟨h0', h⟩
                  show (st'.nodes[i]!.get!).second.pp.send =
                      (st.nodes[i]!.get!).second.pp.send
                  rw [h0', Option.not_isSome_iff_eq_none.mp this]
              · rw [hN, nextNodes_getElem!_ne pcall crypto codec ctx0
                  st tr (some q) i (by rw [hb]; exact Ne.symm hid)]
            rw [← heq]; exact hps'
          obtain ⟨h0, hs1⟩ := hfresh
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs1
          have hrs : ¬ RetiringStep st tr := by
            intro hr
            obtain ⟨-, -, hp', -, -⟩ :=
              (nextNodes_dest_retired pcall crypto codec ctx0 st tr q d c l hs
              hlatch hb hd).1 hr
            have : st'.nodes[d]!.get!.second.pp.send =
                st.nodes[d]!.get!.second.pp.send := by rw [hN, hp']
            rw [this, h0] at hv; cases hv
          have hRp : st'.nodes[d]!.get!.second.pp =
              AbstractRelayedVote.nextNodeLocal pcall.second.pp crypto
              (codecP codec) (computePrepareSend st.nodes) st.extra.second.pp
              st.nodes.length st.time
                (transition2 crypto codec tr ctx0 (some q))
              st.nodes[d]!.get!.second.pp := by
            rw [hN, nextNodes_local pcall crypto codec ctx0 st tr
                (some q) d c l hb hd]
            simp [hd.1]
          have hpsd : computePrepareSend st'.nodes = some v := by
            have :=
              set_prepare_send pcall0 crypto cparams codec st tr (some q) d
              (by simpa using hps) hd.1 hd.2 (by rw [h0]; rfl) ⟨hs1, hps'⟩
            rw [this, hv]
          rw [hRp] at hv
          obtain ⟨hto, hns, hvv, hmay⟩ :=
            fresh_prepare_send_dest pcall0 crypto codec ctx0 st tr q d c l hb
            v h0 (not_broken_children crypto codec st tr ctx0 q d c l hs
                hlatch hb hd).1
            (fun h => hrs
                ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h))
              hv
          obtain ⟨msg, sigs, m, he, hm, hu, hget⟩ :=
              pp_send_spec pcall0 crypto codec st tr q d c hq1 hns
          have hacc :=
              ((AbstractPreprepare.nowSendable_old (hq1.1 c.unseal_)).1.mp
              hns).2.2
          rw [leaderok_state1, he] at hacc
          simp only [AbstractProtocol2Sum.state1, nodes1_get] at hacc
          have hpp : interpretPreprepareProofHelper codec pcall c.unseal_
              (interpretPrivate st) d msg
              sigs = some (pcall.first.decode msg).get! :=
            interpretPreprepareProof_some codec pcall c.unseal_ st d msg
              sigs m hd hm hacc
          have hpp2 : (avv codec).pproof c.unseal_ sp.extra.priv d msg sigs =
              some (pcall.first.decode msg).get! := hpp
          have he' :
              EnumeratedNetwork.transitionEvent crypto
                  (EnumeratedNetwork.Transition.local_ d c l :
              EnumeratedNetwork.Transition HotStuffRoundAPI.Context Nonce) =
                .message msg sigs := by
            rw [← hb]; exact he
          have hmal :
              AbstractHotStuffRound.MaliciousSendTransitionOk (avv codec)
              crypto sp atr := by
            unfold AbstractHotStuffRound.MaliciousSendTransitionOk
            rw [hatr, hb]
            dsimp only
            rw [he']
            refine ⟨?_, by rw [hlok]; exact fun h => hlv (of_decide_eq_true h),
              by rw [hsps, hIS]; simp [hps], by rw [hmsend]; exact hps', ?_⟩
            · cases l with
              | message => trivial
              | _ => simp [EnumeratedNetwork.transitionEvent] at he'
            ·
              show _ ∧ _ ∧ _
              rw [hpp2]
              refine ⟨rfl, hu, ?_, by simpa using hto⟩
              rw [hget] at hmay
              exact hmay
          rw [ite_eq_left_of_eq_true _ _ (eq_true hmal), he']
          dsimp only
          rw [hpp2]
          simp only [Option.isSome_some, ↓reduceIte, Option.get!_some, hpsd]
          rw [hvv, hget]
          rfl
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hps')]
          have hnmal : ¬ AbstractHotStuffRound.MaliciousSendTransitionOk
              (avv codec) crypto sp atr := by
            unfold AbstractHotStuffRound.MaliciousSendTransitionOk
            rw [hatr, hb]
            rintro ⟨-, -, -, h, -⟩
            rw [hmsend] at h
            exact hps' h
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnmal)]
          rfl

theorem abstract_nextBase_ctxok {Private Message Nonce : Type}
    (pcall0 : Codec.Bytes Message → AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHotStuffRound.State Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce) :
    (AbstractHotStuffRound.nextBase (pcall0 codec) crypto codec st tr).ctxok =
      match tr.base with
      | .global _ => st.extra.ctxok || tr.abs.ctxok
      | .local_ dest ctx _ =>
        if dest < st.nodes.length ∧ st.nodes[dest]!.isSome then
          (st.extra.ctxok && decide
            (AbstractHotStuffRound.ValidContextExtra st.extra ctx.unseal_ ∧
            decide (AbstractHotStuffRound.ValidContextNodes st.nodes
                ctx.unseal_) = true ∧
            AbstractHotStuffRound.RetireOk st.nodes[dest]!.get! tr)) ||
            tr.abs.ctxok
        else st.extra.ctxok := by
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · simp only [AbstractHotStuffRound.nextBase_old, hb]
  · simp only [AbstractHotStuffRound.nextBase_old, hb]
    by_cases h1 : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · simp only [h1, not_true_eq_false, ↓reduceIte, and_self]
      unfold AbstractHotStuffRound.nextExtra
      rw [hb]
      rfl
    · simp only [h1, not_false_eq_true, ↓reduceIte]

theorem reachable_nextExtra_context_flag {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (h1 : Invar crypto codec st) (hlatch : LatchStep st tr) (h2 :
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

    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }
    let avv := interpretPrivateCall pcall0

    (interpretExtraState codec st').ctxok =
      (AbstractHotStuffRound.nextBase (avv codec) crypto codec ast
          atr).ctxok := by
  intro pcall spec1 spec2 spec3 spec4 ctx0 st' ast atr avv
  rw [abstract_nextBase_ctxok]
  have hA : ast.extra.ctxok = decide (InterpretContextOk st) := rfl
  have hW : atr.abs.ctxok = decide (InterpretContextOk st') := rfl
  show decide (InterpretContextOk st') = _
  rw [hA, hW]
  show _ = match tr.base with
    | .global _ => _
    | .local_ dest ctx _ => _
  rcases hb : tr.base with g | ⟨d, c, l⟩
  ·
    have hfr : InterpretContextOk st → InterpretContextOk st' := fun h =>
      interpretContextOk_frame st st' h
        (next_global pcall crypto codec ctx0 st tr qy g hb).1
        (next_global pcall crypto codec ctx0 st tr qy g hb).2
        (next_nodes_extra pcall crypto codec ctx0 st tr qy).2.2
        (next_global_time pcall crypto codec ctx0 st tr qy g hb).1
        (next_global_time pcall crypto codec ctx0 st tr qy g hb).2
    by_cases h : InterpretContextOk st
    · simp [h, hfr h]
    · simp [h]
  · have hvalid := interpretNodes_valid codec st d
    by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · have hd' : d < ast.nodes.length ∧ ast.nodes[d]!.isSome := hvalid.mpr hd
      simp only [hd', and_self, ↓reduceIte]
      by_cases hcs : InterpretContextOk st ∧
          (AbstractHotStuffRound.ValidContextExtra ast.extra c.unseal_ ∧
            AbstractHotStuffRound.ValidContextNodes ast.nodes c.unseal_)
      · have h' : InterpretContextOk st' :=
          reachable_context_ok_next_aux pcall0 crypto cparams codec st tr qy h1
            hlatch hcs.1 h2
          (by rw [hb]; exact fun _ => hcs.2)
        simp [h', hcs.1, hcs.2.1, hcs.2.2]
      · by_cases h' : InterpretContextOk st'
        · simp [h']
        · simp only [h', decide_false, Bool.or_false]
          symm
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases hh : InterpretContextOk st
          · right; simp only [decide_eq_true_eq]; tauto
          · left; exact hh
    · have hd' : ¬ (d < ast.nodes.length ∧ ast.nodes[d]!.isSome) :=
          fun h => hd (hvalid.mp h)
      simp only [hd', ↓reduceIte]
      have hq :=
          (queryValidity_local crypto codec _ st tr.base qy d c l hb h2).2 hd
      subst hq
      have hst : st' = st := by
        show next pcall crypto codec ctx0 st tr none = st
        rw [next_local pcall crypto codec ctx0 st tr none d c l hb,
          nextNodes_noop pcall crypto codec ctx0 st tr none
            (by rw [hb]; exact hd),
          nextExtra_noop pcall crypto codec ctx0 st tr none _ (by simp)]
      rw [hst]

theorem abstract_extraState_ext {Private : Type}
    (a b : AbstractHotStuffRound.ExtraState Private)
    (h1 : a.params = b.params) (h2 : a.priv = b.priv) (h3 : a.send = b.send)
    (h4 : a.ctxok = b.ctxok) (h5 : a.pstable = b.pstable)
    (h6 : a.deadline = b.deadline) (h7 : a.broken = b.broken) : a = b := by
  cases a; cases b
  simp only at h1 h2 h3 h4 h5 h6 h7
  subst h1 h2 h3 h4 h5 h6 h7
  rfl

theorem abstract_nextBase_params {Private Message Nonce : Type}
    (pcall0 : Codec.Bytes Message → AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHotStuffRound.State Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce) :
    (AbstractHotStuffRound.nextBase (pcall0 codec) crypto codec st
        tr).params = st.extra.params := by
  rw [AbstractHotStuffRound.nextBase_old]
  split
  · rfl
  · split
    · rfl
    · unfold AbstractHotStuffRound.nextExtra
      split <;> rfl

theorem abstract_nextBase_priv {Private Message Nonce : Type}
    (pcall0 : Codec.Bytes Message → AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHotStuffRound.State Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (h : AbstractHotStuffRound.CheckCertificateMonotonic
        (pcall0 codec).certx st.extra.priv tr.abs.priv ∧
      AbstractHotStuffRound.CheckCertificateMonotonic
        (pcall0 codec).pccertx st.extra.priv tr.abs.priv ∧
      AbstractHotStuffRound.CheckCertificateMonotonic
        (pcall0 codec).ccertx st.extra.priv tr.abs.priv) :
    (AbstractHotStuffRound.nextBase (pcall0 codec) crypto codec st tr).priv =
      match tr.base with
      | .global _ => st.extra.priv
      | .local_ dest _ _ =>
        if dest < st.nodes.length ∧
            st.nodes[dest]!.isSome then tr.abs.priv else st.extra.priv := by
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · simp only [AbstractHotStuffRound.nextBase_old, hb]
  · simp only [AbstractHotStuffRound.nextBase_old, hb]
    by_cases h1 : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · simp only [h1, not_true_eq_false, ↓reduceIte, and_self]
      unfold AbstractHotStuffRound.nextExtra
      rw [hb]
      dsimp only
      exact ite_eq_left_of_eq_true _ _ (eq_true h)
    · simp only [h1, not_false_eq_true, ↓reduceIte]

theorem vote_nextExtra_priv_mono {Private : Type}
    (certx : Private → ValueCertificate → Option ViewValue)
    (stable : Bool) (time delay : Time)
    (ex : AbstractRelayedVote.ExtraState Private)
    (validContext ctxstep perturb : Bool) (send send' : Option ViewValue)
    (delivered' retiring latchbreak leaderHonest certok : Bool)
    (tr : AbstractRelayedVote.ExtraTransition Private) (cert) :
    AbstractRelayedVote.CheckCertificateMonotonicAt certx ex.priv
      (AbstractRelayedVote.nextExtra certx stable time delay ex validContext
        ctxstep perturb send
        send' delivered' retiring latchbreak leaderHonest certok tr).priv
          cert := by
  unfold AbstractRelayedVote.nextExtra
  dsimp only
  split_ifs with h
  · exact h cert
  · intro _; rfl

theorem abstract_nextBase_broken {Private Message Nonce : Type}
    (pcall0 : Codec.Bytes Message → AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHotStuffRound.State Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (hb0 : st.extra.broken = false)
    (hro : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome →
        AbstractHotStuffRound.RetireOk st.nodes[dest]!.get! tr
      | .global _ => True) :
    (AbstractHotStuffRound.nextBase (pcall0 codec) crypto codec st
        tr).broken = false := by
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · simp only [AbstractHotStuffRound.nextBase_old, hb, hb0, Bool.false_and]
  · rw [hb] at hro
    simp only [AbstractHotStuffRound.nextBase_old, hb]
    by_cases h1 : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · simp only [h1, not_true_eq_false, ↓reduceIte, and_self]
      unfold AbstractHotStuffRound.nextExtra
      rw [hb]
      have : ¬ AbstractHotStuffRound.Broken st.extra st.nodes[d]!.get! tr := by
        rintro (h | ⟨-, h⟩)
        · simp [hb0] at h
        · exact h (hro h1)
      simp only [AbstractHotStuffRound.proxy_old, this, decide_false,
          Bool.false_and]
    · simp only [h1, not_false_eq_true, ↓reduceIte, hb0]

theorem reachable_nextExtra {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (h1 : Invar crypto codec st) (hlatch : LatchStep st tr) (h2 :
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
    (hsd : RoundStepHyps pcall0 crypto codec st tr qy)
    (hbg : NodeBridge pcall0 crypto cparams codec st tr qy) :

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

    let refn := @interpretNode M1 M2 M3 M4 P1 P2 P3 P4
    let refst := @interpretExtraState M1 M2 M3 M4 P1 P2 P3 P4
    let reftr := interpretTransition (Nonce := Nonce) pcall0 cparams
    let ast := ProofBuilder.semiInterpretStateExtra codec refst refn st
    let atr : AbstractHotStuffRound.Transition (Private P1 P2 P3 P4) Nonce :=
      { base := tr.base, abs := reftr crypto codec st tr qy }

    let avv := interpretPrivateCall pcall0

    interpretExtraState codec st' =
      AbstractHotStuffRound.nextBase (avv codec) crypto codec ast atr := by
  intro pcall spec1 spec2 spec3 spec4 ctx0 st' refn refst reftr ast atr avv
  have hps :=
      reachable_nextExtra_protocolStable pcall0 crypto cparams codec st tr
      qy h1 hlatch h2 hsd hbg
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr qy
  have hmono :
        (∀ cert, AbstractRelayedVote.CheckCertificateMonotonicAt
          pcall.second.pp.certx st.extra.second.pp.priv
          st'.extra.second.pp.priv cert) ∧
      (∀ cert, AbstractRelayedVote.CheckCertificateMonotonicAt
          pcall.second.p.certx st.extra.second.p.priv
          st'.extra.second.p.priv cert) ∧
      (∀ cert, AbstractRelayedVote.CheckCertificateMonotonicAt
          pcall.second.c.certx st.extra.second.c.priv
          st'.extra.second.c.priv cert) := by
    replace hE : st'.extra = nextExtra crypto codec ctx0 pcall st tr qy
      (nextNodes crypto codec ctx0 pcall st tr qy) := hE
    by_cases hv : (match tr.base with
        | .local_ d _ _ => d < st.nodes.length ∧ st.nodes[d]!.isSome
        | .global _ => False) ∧ qy.isSome
    · obtain ⟨hv, hq⟩ := hv
      obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
      rcases hb : tr.base with g | ⟨d, c, l⟩
      · rw [hb] at hv; exact hv.elim
      · rw [hb] at hv
        rw [nextExtra_local pcall crypto codec ctx0 st tr q _ d c l hb hv] at hE
        rw [hE]
        exact ⟨fun cert => vote_nextExtra_priv_mono _ _ _ _ _ _ _ _ _
          _ _ _ _ _ _ _ cert,
          fun cert => vote_nextExtra_priv_mono _ _ _ _ _ _ _ _ _
            _ _ _ _ _ _ _ cert,
          fun cert => vote_nextExtra_priv_mono _ _ _ _ _ _ _ _ _
            _ _ _ _ _ _ _ cert⟩
    · rw [nextExtra_noop pcall crypto codec ctx0 st tr qy _ hv] at hE
      rw [hE]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  apply abstract_extraState_ext
  · rw [abstract_nextBase_params]
    obtain ⟨hp, -⟩ := leader_next pcall crypto codec ctx0 st tr qy
    show
      ({ leader0 := st'.extra.first.params.leader0, view :=
          st'.extra.first.params.view } :
      AbstractHotStuffRound.Parameters) =
      { leader0 := st.extra.first.params.leader0, view :=
          st.extra.first.params.view }
    rw [show st'.extra.first.params = st.extra.first.params from hp]
  · rw [abstract_nextBase_priv avv crypto codec ast atr
      ⟨fun cert => hmono.1 cert, fun cert => hmono.2.1 cert,
        fun cert => hmono.2.2 cert⟩]
    have hatr : atr.base = tr.base := rfl
    rw [hatr]
    rcases hb : tr.base with g | ⟨d, c, l⟩
    · obtain ⟨hn, he⟩ := next_global pcall crypto codec ctx0 st tr qy g hb
      show interpretPrivate st' = interpretPrivate st
      unfold interpretPrivate leader
      rw [show st'.nodes = st.nodes from hn, show st'.extra = st.extra from he]
    · dsimp only
      by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
      · have hd' : d < ast.nodes.length ∧ ast.nodes[d]!.isSome :=
          (interpretNodes_valid codec st d).mpr hd
        rw [ite_eq_left_of_eq_true _ _ (eq_true hd')]
        rfl
      · have hd' : ¬ (d < ast.nodes.length ∧ ast.nodes[d]!.isSome) :=
          fun h => hd ((interpretNodes_valid codec st d).mp h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hd')]
        have hq :=
            (queryValidity_local crypto codec _ st tr.base qy d c l hb h2).2 hd
        subst hq
        have hst : st' = st :=
            next_noop_local pcall crypto codec ctx0 st tr d c l hb hd
        show interpretPrivate st' = interpretPrivate st
        rw [hst]
  · exact reachable_nextExtra_send pcall0 crypto cparams codec st tr
        qy h1 hlatch h2
  · exact reachable_nextExtra_context_flag pcall0 crypto cparams codec st tr
        qy h1 hlatch h2
  · exact hps
  · exact reachable_nextExtra_deadline pcall0 crypto cparams codec st tr qy
        h1 hlatch h2 hsd hps
  ·
    have hS' : Sane st' :=
        reachable_invar_next pcall0 crypto cparams codec st tr qy h1 hlatch h2
    show decide (¬ Sane st') = _
    rw [decide_eq_false (not_not.mpr hS')]
    symm
    apply abstract_nextBase_broken
    · show decide (¬ Sane st) = false
      exact decide_eq_false (not_not.mpr h1)
    · show match tr.base with
        | .local_ dest _ _ => dest < ast.nodes.length ∧
                               ast.nodes[dest]!.isSome →
          AbstractHotStuffRound.RetireOk ast.nodes[dest]!.get! atr
        | .global _ => True
      rcases hb : tr.base with g | ⟨d, c, l⟩
      · trivial
      · intro hd'
        have hd := (interpretNodes_valid codec st d).mp hd'
        have hn :
            ast.nodes[d]!.get! = interpretNodeHelper st.nodes[d]!.get! := by
          show (ProofBuilder.semiInterpretNodes interpretNode codec
              st)[d]!.get! = _
          rw [getElem!_interpretNodes]
          obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hd.2
          rw [hn]; rfl
        rw [hn]
        unfold AbstractHotStuffRound.RetireOk
        show match atr.base with | .local_ _ ctx _ => _ | .global _ => True
        rw [show atr.base = tr.base from rfl, hb]
        intro hr
        exact latchStep_local st tr d c l hlatch hb hd (by
          simpa [interpretNodeHelper] using hr)

end HotStuffRoundRestriction
