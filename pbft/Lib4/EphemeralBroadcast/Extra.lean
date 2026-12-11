import Lib4.EphemeralBroadcast.Invar

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace EphemeralBroadcastRestriction

theorem prepare_send_on_preprepare_dest {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (q : Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hq1 : AbstractPreprepare.QueryValidHelper (AbstractProtocol3.codec1 codec)
        (pcall0.pp (AbstractProtocol3.codec1 codec))
        (AbstractProtocol3.state1 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.pp)
    (hq3 : AbstractEphemeralVote.QueryValidHelper
        (pcall0.c (AbstractProtocol3.codec3 codec))
        (AbstractProtocol3.codec3 codec) (AbstractProtocol3.state3 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.c)
    (hto : ¬ c.checkTimedOut ()) (h0 : st.nodes[d]!.get!.p.send = none)
    (hr0 : st.nodes[d]!.get!.pp.recv = none)
    (hnr1 : ¬ AbstractPreprepare.Retiring st.time
        (transition1 crypto codec tr ctx0 (some q)))
    (hl1 : AbstractPreprepare.RetireOk st.nodes[d]!.get!.pp
        (transition1 crypto codec tr ctx0 (some q)))
    (hnr2 : ¬ AbstractEphemeralVote.Retiring st.time
        (transition2 crypto codec tr ctx0 (some q)))
    (hr : (AbstractPreprepare.nextNodeLocal crypto codec
      (applyCodec pcall0 codec).pp st.extra.pp
      (decide (LeaderOkC st)) (leader st) st.time
      (transition1 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.pp).recv.isSome) :
    (AbstractEphemeralVote.nextNodeLocal (applyCodec pcall0 codec).p crypto
      (AbstractProtocol3.codec2 codec) (computePrepareSend st.nodes) st.extra.p
        st.nodes.length st.time (transition2 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.p).send.isSome := by
  rcases preprepare_nextNodeLocal_cases crypto codec
      (applyCodec pcall0 codec).pp st.extra.pp _ _ _
      (transition1 crypto codec tr ctx0 (some q)) st.nodes[d]!.get!.pp hnr1 with
    hk | ⟨-, d1, ctx1, l1, msg, sigs, hb1, he1, hacc, -⟩
  · rw [hk, hr0] at hr; simp at hr
  · rw [transition1_local crypto codec tr ctx0 q d c l hb] at hb1 he1
    generalize hC : EphemeralBroadcastImplementation.context codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q c = C at hb1 he1
    cases l with
    | message cr src lmsg ps =>
      have hl1 : AbstractProtocol3.lockstep1 codec
          (.local_ d C (.message cr src lmsg ps)) =
          if
            (match codec.dec
              lmsg with | some (.preprepare _) => true | _ => false) then
            .local_ d C.pp (.message cr src lmsg ps) else
              .local_ d C.pp .interrupt := rfl
      rw [hl1] at hb1 he1
      rcases hdec : codec.dec lmsg with _ | (m | m | m) <;>
        simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hb1 he1
      all_goals try (simp [EnumeratedNetwork.transitionEvent] at he1; done)
      simp only [EnumeratedNetwork.Transition.local_.injEq] at hb1
      obtain ⟨rfl, rfl, -⟩ := hb1
      simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq] at he1
      obtain ⟨rfl, rfl⟩ := he1
      have he : EnumeratedNetwork.transitionEvent crypto tr.base =
          .message lmsg (EnumeratedNetwork.signMessages crypto ps src) := by
        rw [hb]; rfl
      have htr2 := transition2_local crypto codec tr ctx0 q d c _ hb
      rw [(lockstep_preprepare codec d _ cr src lmsg ps m hdec).2.1] at htr2
      have hcv : (q.c.nowEnterView c.unseal_).isSome = false := by
        cases hx : (q.c.nowEnterView c.unseal_).isSome
        · rfl
        exfalso
        have := ((c_view_spec pcall0 crypto codec st tr q d c hq3).mp hx).2.2.2
        rw [he] at this
        obtain ⟨m3, hm3⟩ := decode3_commit codec lmsg this.1
        rw [hdec] at hm3; cases hm3
      have hacc1 : AbstractPreprepare.AcceptMessage
          (AbstractProtocol3.codec1 codec) c.unseal_
          (pcall0.pp (AbstractProtocol3.codec1 codec))
            (AbstractProtocol3.state1 st).extra
          (decide (∃ n, HonestNode (AbstractProtocol3.state1 st).nodes
            (AbstractPreprepare.leader (AbstractProtocol3.state1 st)) n ∧
              n.retired = false))
          (AbstractProtocol3.state1 st).nodes[d]!.get! d
            (EnumeratedNetwork.transitionEvent crypto tr.base) := by
        rw [leaderok_state1, he]
        simp only [AbstractProtocol3.state1, nodes1_get]
        subst hC
        refine ⟨?_, hacc.2⟩
        show (AbstractProtocol3.decode1 codec.dec lmsg).isSome
        simp [AbstractProtocol3.decode1, hdec]
      have hns :=
          (AbstractPreprepare.nowSendable_old (hq1.1 c.unseal_)).1.mpr ⟨by
        simp only [AbstractProtocol3.state1, ← AbstractProtocol3.nodes1_spec];
            exact hd.1, by
        simp only [AbstractProtocol3.state1, getElem!_nodes1,
            Option.isSome_map]; exact hd.2,
        hacc1⟩
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hns
      apply Option.isSome_iff_exists.mpr
      refine ⟨s.1, vote_nextNodeLocal_send_interrupt _ _ _ _ _ _ _ _ _ hnr2
          d _ s.1 s.2.2 (by rw [htr2]) ?_ h0⟩
      show EphemeralBroadcastImplementation.prepareInterruptHelper q c
        (EnumeratedNetwork.transitionEvent crypto tr.base) = _
      rw [he]
      unfold EphemeralBroadcastImplementation.prepareInterruptHelper
      simp [hcv, hto, hs]
    | interrupt =>
      have hl1 : AbstractProtocol3.lockstep1 codec
          (.local_ d C (.interrupt : EnumeratedNetwork.LocalTransition Nonce)) =
          .local_ d C.pp .interrupt := rfl
      rw [hl1] at he1; simp [EnumeratedNetwork.transitionEvent] at he1
    | timeout t =>
      have hl1 : AbstractProtocol3.lockstep1 codec
          (.local_ d C (.timeout t : EnumeratedNetwork.LocalTransition Nonce)) =
          .local_ d C.pp (.timeout t) := rfl
      rw [hl1] at he1; simp [EnumeratedNetwork.transitionEvent] at he1

theorem protocolStable_node_for_congr (nodes nodes' : List (Option Node))
    (id : Nat)
    (hl : nodes'.length = nodes.length) (he : nodes'[id]! = nodes[id]!)
    (h : InterpretProtocolStableNodeFor nodes id) :
      InterpretProtocolStableNodeFor nodes' id := by
  unfold InterpretProtocolStableNodeFor at h ⊢
  rw [hl, he]; exact h

theorem protocolStable_nodes_next {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
    (h1 : Invar crypto codec st) (h2 :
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
    (h3 : match tr.base with | .local_ _ ctx _ => ¬ ctx.checkTimedOut
                              () | .global _ => True)
    (h4 : InterpretProtocolStableNodes st.nodes)
    (hbcs : BroadcastContextStep codec st tr) (hnr : ¬ SomeRetired st.nodes)
      (hnrs : ¬ RetiringStep st tr) :
    let pcall := applyCodec pcall0 codec
    let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
    let st' := next pcall crypto codec ctx0 st tr qy
    InterpretProtocolStableNodes st'.nodes := by
  intro pcall spec1 spec2 spec3 ctx0 st'
  have hlatch : LatchStep st tr := hbcs.1
  have hI' : Invar crypto codec st' :=
      reachable_invar_next pcall0 crypto cparams codec st tr qy h1 hbcs h2
  obtain ⟨hN, -, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr qy
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr qy := hN
  have hlen : st'.nodes.length = st.nodes.length := by rw [hN, nextNodes_length]
  intro id
  rcases nextNodes_getElem! pcall crypto codec ctx0 st tr qy
      id with he | ⟨c, l, hb, hd, hs, he⟩
  · exact protocolStable_node_for_congr _ _ id hlen (by rw [hN, he]) (h4 id)
  · obtain ⟨q, hq, hq1, hq2, hq3⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy id c l h2 hb ⟨hd, hs⟩
    subst hq
    have hto : ¬ c.checkTimedOut () := by rw [hb] at h3; exact h3
    have hcs2 :=
      (vote_contextStepOk_local pcall0 crypto cparams codec st tr q id
      c l hlatch h2 hb).1
    rw [pNodeAt_local st tr id c l hb ⟨hd, hs⟩] at hcs2
    have ho := h4 id ⟨hd, hs⟩
    obtain ⟨hl1, -, -⟩ :=
        latchStep_children crypto codec st tr ctx0 q id c l hlatch hb ⟨hd, hs⟩
    have hnr1 : ¬ AbstractPreprepare.Retiring st.time
        (transition1 crypto codec tr ctx0 (some q)) := fun h =>
        hnrs ((transition1_retiring crypto codec tr ctx0 q id c l st hb).1 h)
    have hnr2 : ¬ AbstractEphemeralVote.Retiring st.time
        (transition2 crypto codec tr ctx0 (some q)) := fun h =>
        hnrs ((transition2_retiring crypto codec tr ctx0 q id c l st hb).1 h)
    have hnr3 : ¬ AbstractEphemeralVote.Retiring st.time
        (transition3 crypto codec tr ctx0 (some q)) := fun h =>
        hnrs ((transition3_retiring crypto codec tr ctx0 q id c l st hb).1 h)
    have hret0 : ¬ RetiredAt st.nodes[id]!.get! := fun h => hnr ⟨id, hd, hs, h⟩
    have hqs := queryValidity_some crypto codec _ st tr.base (some q) h2
    have hretiff :=
        (nextNodes_node_facts pcall crypto codec ctx0 st tr (some q) hqs
        id ⟨hd, hs⟩).2.2.2 hnrs
    intro hid'
    have hret' : ¬ RetiredAt st'.nodes[id]!.get! := by
      rw [hN]; exact fun h => hret0 (hretiff.1 h)
    have o7' := (hI'.nodes id hid').pSendRecv hret'
    have o8' := (hI'.nodes id hid').cSendRecv hret'
    rw [hN, he] at o7' o8'
    simp only [Option.get!_some] at o7' o8'
    rw [hN, he]
    simp only [Option.get!_some]
    set node := st.nodes[id]!.get! with hnode
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · suffices hps : (AbstractEphemeralVote.nextNodeLocal pcall.p crypto
          (AbstractProtocol3.codec2 codec) (computePrepareSend st.nodes)
            st.extra.p st.nodes.length
          st.time (transition2 crypto codec tr ctx0 (some q))
            node.p).send.isSome by
        obtain ⟨-, heq⟩ := o7' hps
        rw [← heq]; exact (Option.some_get! _ hps).symm
      by_cases h0 : node.p.send.isSome
      · rw [vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ h0]; exact h0
      · by_cases hr0 : node.pp.recv.isSome
        · exact absurd (by rw [(ho.1 hr0)]; rfl) h0
        · exact prepare_send_on_preprepare_dest pcall0 crypto codec ctx0 st tr q
            id c l hb ⟨hd, hs⟩ hq1 hq3 hto (Option.not_isSome_iff_eq_none.mp h0)
            (Option.not_isSome_iff_eq_none.mp hr0) hnr1 hl1 hnr2 hr
    · suffices hcs : (AbstractEphemeralVote.nextNodeLocal pcall.c crypto
          (AbstractProtocol3.codec3 codec) (computeCommitSend st.nodes)
            st.extra.c st.nodes.length
          st.time (transition3 crypto codec tr ctx0 (some q))
            node.c).send.isSome by
        obtain ⟨-, heq⟩ := o8' hcs
        rw [← heq]; exact (Option.some_get! _ hcs).symm
      by_cases h0 : node.c.send.isSome
      · rw [vote_nextNodeLocal_send _ _ _ _ _ _ _ _ _ h0]; exact h0
      · by_cases hr0 : node.p.recv.isSome
        · exact absurd (by rw [(ho.2 hr0)]; rfl) h0
        · obtain ⟨msg, sigs, he', hacc⟩ :=
            prepare_receive_fresh_dest pcall0 crypto codec ctx0 st tr q
            id c l hb hnr2 hcs2 (Option.not_isSome_iff_eq_none.mp hr0) hr
          rw [commit_send_dest pcall0 crypto codec ctx0 st tr q id c l hb hnr3
            (fun h => hret0 (Or.inr (Or.inl h))) ⟨hd, hs⟩ hq1 hq2
            msg sigs he' hacc hto (Option.not_isSome_iff_eq_none.mp h0)]
          rfl

theorem vote_nextExtra_pstable_true {Private : Type}
    (certx : Private → ValueCertificate → Option ViewValue)
    (stable : Bool) (time delay : Time)
    (ex : AbstractEphemeralVote.ExtraState Private)
    (perturb : Bool) (send send' : Option ViewValue)
    (delivered' retiring : Bool)
    (tr : AbstractEphemeralVote.ExtraTransition Private)
    (hp : ex.pstable = true) (hr : retiring = false)
    (hor : stable = true ∨ perturb = false) :
    (AbstractEphemeralVote.nextExtra certx stable time delay ex
      perturb send send' delivered' retiring tr).pstable = true := by
  unfold AbstractEphemeralVote.nextExtra
  rcases hor with h1 | h1 <;> simp [hp, hr, h1]

theorem preprepare_nextExtra_deadline_some {Private : Type}
    (ex : AbstractPreprepare.ExtraState Private)
    (stable : Bool) (time delay : Time) (newsend delivered' : Bool)
    (deadline : Option Time) (interrupt : PreprepareAPI.InterruptQ)
    (retiring leaderRetiring : Bool) (hr : retiring = false)
    (hlr : leaderRetiring = false)
    (hst : stable = true) (hdl : delivered' = false)
    (hex : ex.send.isSome → ex.deadline.isSome)
    (hs : (AbstractPreprepare.nextExtra ex stable time delay newsend delivered'
      deadline interrupt retiring leaderRetiring).send.isSome) :
    (AbstractPreprepare.nextExtra ex stable time delay newsend
      delivered' deadline
      interrupt retiring leaderRetiring).deadline.isSome := by
  unfold AbstractPreprepare.nextExtra at hs ⊢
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

theorem unanimousPrepare_next {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
    (hs : Sane st)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome →
      ∃ q, qy = some q) (h : (computePrepareSend st.nodes).isSome ∧
      UnanimousPrepare st.nodes (computePrepareSend st.nodes).get!) :
    (computePrepareSend (next pcall crypto codec ctx0 st tr qy).nodes).isSome ∧
      UnanimousPrepare (next pcall crypto codec ctx0 st tr qy).nodes
        (computePrepareSend
            (next pcall crypto codec ctx0 st tr qy).nodes).get! := by
  have F := nextNodes_node_facts pcall crypto codec ctx0 st tr qy hq
  rw [computePrepareSend_next pcall crypto codec ctx0 st tr qy
    (fun i hi hn hs' => (F i ⟨hi, hn⟩).1 hs') h.1]
  refine ⟨h.1, fun i ⟨hi, hs⟩ => ?_⟩
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1] at hi hs ⊢
  rw [nextNodes_length] at hi
  rw [nextNodes_isSome] at hs
  have := h.2 i ⟨hi, hs⟩
  rw [(F i ⟨hi, hs⟩).1 this.1]
  exact this

theorem unanimousCommit_next {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
    (hs : Sane st)
    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome →
      ∃ q, qy = some q) (h : (computeCommitSend st.nodes).isSome ∧
      UnanimousCommit st.nodes (computeCommitSend st.nodes).get!) :
    (computeCommitSend (next pcall crypto codec ctx0 st tr qy).nodes).isSome ∧
      UnanimousCommit (next pcall crypto codec ctx0 st tr qy).nodes
        (computeCommitSend
            (next pcall crypto codec ctx0 st tr qy).nodes).get! := by
  have F := nextNodes_node_facts pcall crypto codec ctx0 st tr qy hq
  rw [computeCommitSend_next pcall crypto codec ctx0 st tr qy
    (fun i hi hn hs' => (F i ⟨hi, hn⟩).2.1 hs') h.1]
  refine ⟨h.1, fun i ⟨hi, hs⟩ => ?_⟩
  rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1] at hi hs ⊢
  rw [nextNodes_length] at hi
  rw [nextNodes_isSome] at hs
  have := h.2 i ⟨hi, hs⟩
  rw [(F i ⟨hi, hs⟩).2.1 this.1]
  exact this

theorem next_noop_local {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (d : Nat)
    (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l)
    (hd : ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome)) :
    next pcall crypto codec ctx0 st tr none = st := by
  rw [next_local pcall crypto codec ctx0 st tr none d c l hb,
    nextNodes_noop pcall crypto codec ctx0 st tr none (by rw [hb]; exact hd),
    nextExtra_noop pcall crypto codec ctx0 st tr none _ (by simp)]

theorem protocolStable_monotonic {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
 (hbcs : BroadcastContextStep codec st tr) (h2 :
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

    (h3 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h4 : match tr.base with | .local_ _ ctx _ => ¬ ctx.checkTimedOut
                              () | .global _ => True)
    (h5 : st.stable)
    (h6 : Sane st)
    (h7 : InterpretProtocolStable st)
    (hret : match tr.base with
      | .local_ dest ctx l =>
        ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome ∧
          ctx.retire () = true ∧
          (match l with | .timeout t => t ≤ st.time | _ => True))
      | .global _ => True) :

    let pcall := applyCodec pcall0 codec
    let spec1 :=
        AbstractPreprepare.spec (Private := P1) (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
    let st' := next pcall crypto codec ctx0 st tr qy
    InterpretProtocolStable st' := by
  intro pcall spec1 spec2 spec3 ctx0 st'
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h3; exact h3.elim
  have hto : ¬ c.checkTimedOut () := by have := h4; rw [hb] at this; exact this
  by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
  swap
  · have hq :=
        (queryValidity_local crypto codec _ st tr.base qy d c l hb h2).2 hd
    subst hq
    have hst : st' = st :=
        next_noop_local pcall crypto codec ctx0 st tr d c l hb hd
    rw [hst]; exact h7
  have h8' : AbstractEphemeralBroadcast.ValidContextExtra
      (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st).extra c.unseal_ ∧
      AbstractEphemeralBroadcast.ValidContextNodes
        (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
            interpretNode st).nodes
        c.unseal_ := by
    exact broadcastContextStep_local hbcs hb hd
  obtain ⟨q, hq, hq1, hq2, hq3⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h2 hb hd
  subst hq
  have hqs := queryValidity_some crypto codec _ st tr.base (some q) h2
  have hnrs : ¬ RetiringStep st tr := by
    intro h; unfold RetiringStep
        at h; rw [hb] at h hret; exact hret ⟨hd.1, hd.2, h⟩
  have SD := sends_durable_core pcall crypto codec ctx0 st tr (some q) hqs
  by_cases hsr : SomeRetired st.nodes
  · exact Or.inl (SD.2.2.2.2.2.2.1 hsr)
  have hnr' : ¬ SomeRetired st'.nodes :=
      fun h => hsr ((SD.2.2.2.2.2.2.2 hnrs).1 h)
  have h7l : InterpretProtocolStableLive st := h7.resolve_left hsr
  refine Or.inr ?_
  have hnr1 : ¬ AbstractPreprepare.Retiring st.time
      (transition1 crypto codec tr ctx0 (some q)) := fun h =>
      hnrs ((transition1_retiring crypto codec tr ctx0 q d c l st hb).1 h)
  have hnr2 : ¬ AbstractEphemeralVote.Retiring st.time
      (transition2 crypto codec tr ctx0 (some q)) := fun h =>
      hnrs ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h)
  have hnr3 : ¬ AbstractEphemeralVote.Retiring st.time
      (transition3 crypto codec tr ctx0 (some q)) := fun h =>
      hnrs ((transition3_retiring crypto codec tr ctx0 q d c l st hb).1 h)
  have hinv' : Invar crypto codec st' :=
    reachable_invar_next pcall0 crypto cparams codec st tr _ h6 hbcs h2
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr (some q) :=
      hN
  have hEx := nextExtra_local pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
  rw [← hE] at hEx
  replace hEx : st'.extra = _ := hEx
  have hnodes' : InterpretProtocolStableNodes st'.nodes :=
    protocolStable_nodes_next pcall0 crypto cparams codec st tr _ h6 h2
      (by rw [hb]; exact hto) h7l.2.2.2.1
      hbcs hsr hnrs
  have hpP : st'.extra.p.pstable = true := by
    rw [hEx]
    exact vote_nextExtra_pstable_true _ _ _ _ _ _ _ _ _ _ _ h7l.2.1
      (decide_eq_false hnr2) (Or.inl h5)
  have hcP : st'.extra.c.pstable = true := by
    rw [hEx]
    exact vote_nextExtra_pstable_true _ _ _ _ _ _ _ _ _ _ _ h7l.2.2.1
      (decide_eq_false hnr3) (Or.inl h5)
  refine ⟨?_, hpP, hcP, hnodes', fun ⟨ha, hb'⟩ =>
    nextCommitDeadline_some pcall0 crypto cparams codec st tr _ hbcs h2
      (by rw [hb]; trivial) (by rw [hb]; exact hto) h6 h7 (by rw [hb]; exact hd)
      ⟨hcP, hnodes', ha, hb'⟩⟩
  rintro ⟨hs', hnu'⟩
  have hnu : ¬ ((computePrepareSend st.nodes).isSome ∧
      UnanimousPrepare st.nodes (computePrepareSend st.nodes).get!) := fun h =>
    hnu' (unanimousPrepare_next pcall crypto codec ctx0 st tr (some q) h6 hqs h)
  have hlead' := (hinv'.ppSendLeader hs')
  replace hlead' := And.intro hlead'.1 hlead'.2.1
  have hdl : decide (AllPreprepareDelivered
      (nextNodes crypto codec ctx0 pcall st tr (some q))) = false := by
    apply decide_eq_false
    intro hall
    rw [← hN] at hall
    exact hnu' (allPreprepareDelivered_unanimous crypto codec st' hinv' hnodes'
      hall hlead')
  rw [hEx] at hs' ⊢
  exact preprepare_nextExtra_deadline_some _ _ _ _ _ _ _ _ _ _
    (decide_eq_false hnr1) (decide_eq_false (fun h => hnr1 h.1)) h5 hdl
    (fun hs0 => h7l.1 ⟨hs0, hnu⟩) hs'

theorem interpretNodes_valid {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (st : State P1 P2 P3) (i : Nat) :
    (i < (ProofBuilder.semiInterpretNodes interpretNode codec st).length ∧
      (ProofBuilder.semiInterpretNodes interpretNode codec st)[i]!.isSome) ↔
    (i < st.nodes.length ∧ st.nodes[i]!.isSome) := by
  rw [ProofBuilder.semiInterpretNodes_spec, getElem!_interpretNodes,
      Option.isSome_map]

section NoPerturb
variable {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (q : Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)

theorem prepare_send_pp_send {Message : Type} (codec : Codec.Bytes Message)
    (st : State P1 P2 P3) (h1 : Invar crypto codec st) (hlok : LeaderOkC st)
    (h : (computePrepareSend st.nodes).isSome) : st.extra.pp.send.isSome := by
  obtain ⟨k, hk, hkn, hks⟩ := computePrepareSend_isSome_node st.nodes h
  have hps : st.nodes[k]!.get!.p.send.isSome := by rw [hks]; exact h
  have o := h1.nodes k ⟨hk, hkn⟩
  exact o.pSendProposed ⟨hps, hlok⟩

theorem pp_now_sendable_none
    (hq1 : AbstractPreprepare.QueryValidHelper (AbstractProtocol3.codec1 codec)
        (pcall0.pp (AbstractProtocol3.codec1 codec))
        (AbstractProtocol3.state1 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.pp) (hlok : LeaderOkC st)
    (hcase :
      (∀ msg sigs, EnumeratedNetwork.transitionEvent crypto tr.base ≠ .message msg sigs) ∨
      st.extra.pp.send = none) :
    q.pp.nowSendableMessage c.unseal_ () = none := by
  cases hx : q.pp.nowSendableMessage c.unseal_ () with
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
      · simp only [AbstractProtocol3.state1, h] at this; simp at this
    | _ => exact hacc

theorem p_now_sendable_none (hpr : ¬ st.nodes[d]!.get!.p.retired = true)
    (hq2 : AbstractEphemeralVote.QueryValidHelper
        (pcall0.p (AbstractProtocol3.codec2 codec))
        (AbstractProtocol3.codec2 codec) (AbstractProtocol3.state2 st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.p) (hcase :
      (∀ msg sigs, EnumeratedNetwork.transitionEvent crypto tr.base ≠ .message msg sigs) ∨
      computePrepareSend st.nodes = none) :
    q.p.nowSendableMessage (EphemeralBroadcastAPI.checkViewProof c.unseal_) =
      none := by
  cases hx : q.p.nowSendableMessage
      (EphemeralBroadcastAPI.checkViewProof c.unseal_) with
  | none => rfl
  | some _ =>
    exfalso
    have hacc := (((AbstractEphemeralVote.nowSendableMessageOkAt_old.1
      (qv2_send pcall0 codec st d _ q hq2 hpr
      (EphemeralBroadcastAPI.checkViewProof c.unseal_)))).1.mp
      (by simp [hx])).2.2
    revert hacc hcase
    generalize EnumeratedNetwork.transitionEvent crypto tr.base = evt
    intro hcase hacc
    cases evt with
    | message msg sigs =>
      have := hacc.1
      simp only [AbstractProtocol3.state2, computeSend_nodes2] at this
      rcases hcase with h | h
      · exact h msg sigs rfl
      · rw [h] at this; simp at this
    | _ => exact hacc

theorem prepareInterruptHelper_not_send (evt : Event)
    (hpp : q.pp.nowSendableMessage c.unseal_ () = none)
    (v : ViewValue) (pf : ViewProof) :
    EphemeralBroadcastImplementation.prepareInterruptHelper q c evt ≠
      .send v pf := by
  unfold EphemeralBroadcastImplementation.prepareInterruptHelper
  dsimp only
  split_ifs <;>
      first | exact interruptWake_not_send _ _ _ _ | (simp; done) | simp_all

theorem commitInterruptHelper_not_send (evt : Event)
    (hp : q.p.nowSendableMessage
        (EphemeralBroadcastAPI.checkViewProof c.unseal_) = none)
    (v : ViewValue) (pf : ViewProof) :
    EphemeralBroadcastImplementation.commitInterruptHelper q c evt ≠
      .send v pf := by
  unfold EphemeralBroadcastImplementation.commitInterruptHelper
  dsimp only
  split_ifs <;>
      first | exact interruptWake_not_send _ _ _ _ | (simp; done) | simp_all

theorem not_perturb_prepare_dest (hb : tr.base = .local_ d c l)
    (hpp : q.pp.nowSendableMessage c.unseal_ () = none)
    (hsrc : ∀ cr src msg ps, l = .message cr src msg ps →
      src < st.nodes.length →
      st.nodes[src]!.isSome → st.nodes[src]!.get!.p.send = none) :
    ¬ PerturbPrepareProtocolStable st
      (transition2 crypto codec tr ctx0 (some q)) := by
  have hne := prepareInterruptHelper_not_send q c
      (EnumeratedNetwork.transitionEvent crypto tr.base) hpp
  unfold PerturbPrepareProtocolStable
  rw [transition2_local crypto codec tr ctx0 q d c l hb]
  generalize EnumeratedNetwork.transitionEvent crypto tr.base = evt at hne ⊢
  have hint : ¬ (match
      (EphemeralBroadcastImplementation.context codec evt q c).p.interrupt
      () with
      | .send .. => True | _ => False) := by
    show ¬ (match EphemeralBroadcastImplementation.prepareInterruptHelper q c
        evt with
      | .send .. => True | _ => False)
    split
    · exact fun _ => hne _ _ (by assumption)
    · exact id
  cases l with
  | interrupt =>
    simp only [AbstractProtocol3.lockstep2]
    rintro ⟨-, -, h | ⟨-, h⟩⟩
    · exact h
    · exact hint h
  | timeout t =>
    simp only [AbstractProtocol3.lockstep2]
    rintro ⟨-, -, h | ⟨h, -⟩⟩ <;> exact h
  | message cr src msg ps =>
    simp only [AbstractProtocol3.lockstep2]
    split_ifs
    · rintro ⟨-, -, ⟨hs, hn, hp⟩ | ⟨h, -⟩⟩
      · rw [hsrc cr src msg ps rfl hs hn] at hp; simp at hp
      · exact h
    · rintro ⟨-, -, h | ⟨-, h⟩⟩
      · exact h
      · exact hint h

theorem not_perturb_commit_dest (hb : tr.base = .local_ d c l)
    (hp : q.p.nowSendableMessage
        (EphemeralBroadcastAPI.checkViewProof c.unseal_) = none)
    (hsrc : ∀ cr src msg ps, l = .message cr src msg ps →
      src < st.nodes.length →
      st.nodes[src]!.isSome → st.nodes[src]!.get!.c.send = none) :
    ¬ PerturbCommitProtocolStable st
      (transition3 crypto codec tr ctx0 (some q)) := by
  have hne := commitInterruptHelper_not_send q c
      (EnumeratedNetwork.transitionEvent crypto tr.base) hp
  unfold PerturbCommitProtocolStable
  rw [transition3_local crypto codec tr ctx0 q d c l hb]
  generalize EnumeratedNetwork.transitionEvent crypto tr.base = evt at hne ⊢
  have hint : ¬ (match
      (EphemeralBroadcastImplementation.context codec evt q c).c.interrupt
      () with
      | .send .. => True | _ => False) := by
    show ¬ (match EphemeralBroadcastImplementation.commitInterruptHelper q c
        evt with
      | .send .. => True | _ => False)
    split
    · exact fun _ => hne _ _ (by assumption)
    · exact id
  cases l with
  | interrupt =>
    simp only [AbstractProtocol3.lockstep3]
    rintro ⟨-, -, h | ⟨-, h⟩⟩
    · exact h
    · exact hint h
  | timeout t =>
    simp only [AbstractProtocol3.lockstep3]
    rintro ⟨-, -, h | ⟨h, -⟩⟩ <;> exact h
  | message cr src msg ps =>
    simp only [AbstractProtocol3.lockstep3]
    split_ifs
    · rintro ⟨-, -, ⟨hs, hn, hc⟩ | ⟨h, -⟩⟩
      · rw [hsrc cr src msg ps rfl hs hn] at hc; simp at hc
      · exact h
    · rintro ⟨-, -, h | ⟨-, h⟩⟩
      · exact h
      · exact hint h

theorem not_interruptTransitionOk_dest (leader : NodeID) (leaderok : Bool)
    (ex : AbstractPreprepare.ExtraState P1) (hb : tr.base = .local_ d c l)
    (hni : l = .interrupt → ∀ v pf oc, c.interrupt () ≠ .send v pf oc) :
    ¬ AbstractPreprepare.InterruptTransitionOk leader leaderok ex
      (transition1 crypto codec tr ctx0 (some q)) := by
  unfold AbstractPreprepare.InterruptTransitionOk
  rw [transition1_local crypto codec tr ctx0 q d c l hb]
  have he : EnumeratedNetwork.transitionEvent crypto tr.base =
    EnumeratedNetwork.transitionEvent crypto
    (EnumeratedNetwork.Transition.local_ d c l : EnumeratedNetwork.Transition
        EphemeralBroadcastAPI.Context Nonce) := by
    rw [hb]
  rw [he]
  cases l with
  | interrupt =>
    simp only [AbstractProtocol3.lockstep1,
      EphemeralBroadcastImplementation.context,
      EphemeralBroadcastImplementation.preprepareContext,
      EphemeralBroadcastImplementation.preprepareInterrupt,
        EnumeratedNetwork.transitionEvent]
    rintro ⟨-, -, -, -, h⟩
    split at h
    next v pf oc hx =>
      revert hx; split
      · rename_i v' pf' oc' hc; intro _; exact hni rfl v' pf' oc' hc
      · simp
    · exact h
  | timeout t =>
    simp only [AbstractProtocol3.lockstep1]
    rintro ⟨h, -⟩; exact h
  | message cr src msg ps =>
    simp only [AbstractProtocol3.lockstep1,
      EphemeralBroadcastImplementation.context,
      EphemeralBroadcastImplementation.preprepareContext,
        EnumeratedNetwork.transitionEvent]
    split_ifs
    · rintro ⟨h, -⟩; exact h
    · rintro ⟨-, -, -, -, h⟩; exact h

end NoPerturb

theorem protocolStable_unperturbed {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
 (hbcs : BroadcastContextStep codec st tr) (h2 :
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
    (hto : ¬ c.checkTimedOut ())
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (h6 : Sane st)
    (h7 : InterpretProtocolStable st)
    (hlok : LeaderOkC st)
    (hnr : ¬ SomeRetired st.nodes) (hnrs : ¬ RetiringStep st tr)
    (hnm : ∀ cr src msg ps, l = .message cr src msg ps →
        st.extra.pp.send = none)
    (hni : l = .interrupt → ∀ v pf oc, c.interrupt () ≠ .send v pf oc) :
    let pcall := applyCodec pcall0 codec
    let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
    let st' := next pcall crypto codec ctx0 st tr qy
    InterpretProtocolStable st' := by
  intro pcall spec1 spec2 spec3 ctx0 st'
  by_cases hst : st.stable
  · exact protocolStable_monotonic pcall0 crypto cparams codec st tr
      qy hbcs h2 (by rw [hb]; trivial) (by rw [hb]; exact hto) hst h6 h7
      (by rw [hb]; exact fun ⟨_, _, h⟩ => hnrs
           (by unfold RetiringStep; rw [hb]; exact h))
  obtain ⟨q, hq, hq1, hq2, hq3⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h2 hb hd
  subst hq
  have hqs := queryValidity_some crypto codec _ st tr.base (some q) h2
  have SD := sends_durable_core pcall crypto codec ctx0 st tr (some q) hqs
  have hnr' : ¬ SomeRetired st'.nodes :=
      fun h => hnr ((SD.2.2.2.2.2.2.2 hnrs).1 h)
  have h7l : InterpretProtocolStableLive st := h7.resolve_left hnr
  refine Or.inr ?_
  have hnr2 : ¬ AbstractEphemeralVote.Retiring st.time
      (transition2 crypto codec tr ctx0 (some q)) := fun h =>
      hnrs ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h)
  have hnr3 : ¬ AbstractEphemeralVote.Retiring st.time
      (transition3 crypto codec tr ctx0 (some q)) := fun h =>
      hnrs ((transition3_retiring crypto codec tr ctx0 q d c l st hb).1 h)
  have hinv' : Invar crypto codec st' :=
    reachable_invar_next pcall0 crypto cparams codec st tr _ h6 hbcs h2
  have hni1 := h6.nodes
  have hppd7 := h6.ppDeadline
  have hppd : st.extra.pp.deadline.isSome = false := by
    cases hx : st.extra.pp.deadline.isSome
    · rfl
    · exact absurd (hppd7 hx).2.2.1 hst
  have hA : st.extra.pp.send.isSome → (computePrepareSend st.nodes).isSome ∧
      UnanimousPrepare st.nodes (computePrepareSend st.nodes).get! :=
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
      have := prepare_send_pp_send crypto codec st h6 hlok (by simp [hx])
      rw [hnm cr src msg ps hl] at this; simp at this
  have hnotmsg :
      (∀ msg sigs, EnumeratedNetwork.transitionEvent crypto tr.base ≠ .message msg sigs) ∨
      ∃ cr src msg ps, l = .message cr src msg ps := by
    cases l with
    | message cr src msg ps => exact Or.inr ⟨cr, src, msg, ps, rfl⟩
    | _ => left; intro msg sigs; rw [hb]; simp [EnumeratedNetwork.transitionEvent]
  have hpp : q.pp.nowSendableMessage c.unseal_ () = none := by
    refine pp_now_sendable_none pcall0 crypto codec st tr q d c hq1 hlok ?_
    rcases hnotmsg with h | ⟨cr, src, msg, ps, hl⟩
    · exact Or.inl h
    · exact Or.inr (hnm cr src msg ps hl)
  have hp :
      q.p.nowSendableMessage (EphemeralBroadcastAPI.checkViewProof c.unseal_) =
      none := by
    refine p_now_sendable_none pcall0 crypto codec st tr q d c
      (fun h => hnr ⟨d, hd.1, hd.2, Or.inr (Or.inl h)⟩) hq2 ?_
    rcases hnotmsg with h | ⟨cr, src, msg, ps, hl⟩
    · exact Or.inl h
    · exact Or.inr (hpsn cr src msg ps hl)
  have hnp2 : ¬ PerturbPrepareProtocolStable st
      (transition2 crypto codec tr ctx0 (some q)) := by
    refine not_perturb_prepare_dest crypto codec ctx0 st tr q d c l hb hpp ?_
    intro cr src msg ps hl hs hn
    cases hx : st.nodes[src]!.get!.p.send with
    | none => rfl
    | some _ =>
      have o := hni1 src ⟨hs, hn⟩
      have := o.pSendProposed ⟨by rw [hx]; rfl, hlok⟩
      rw [hnm cr src msg ps hl] at this; simp at this
  have hnp3 : ¬ PerturbCommitProtocolStable st
      (transition3 crypto codec tr ctx0 (some q)) := by
    refine not_perturb_commit_dest crypto codec ctx0 st tr q d c l hb hp ?_
    intro cr src msg ps hl hs hn
    cases hx : st.nodes[src]!.get!.c.send with
    | none => rfl
    | some _ =>
      have o := hni1 src ⟨hs, hn⟩
      have := (o.cSendQuorum (by rw [hx]; rfl)).1
      rw [hpsn cr src msg ps hl] at this; simp at this
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr (some q) :=
      hN
  have hEx := nextExtra_local pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
  rw [← hE] at hEx
  replace hEx : st'.extra = _ := hEx
  have hnodes' : InterpretProtocolStableNodes st'.nodes :=
    protocolStable_nodes_next pcall0 crypto cparams codec st tr _ h6 h2
      (by rw [hb]; exact hto) h7l.2.2.2.1
      hbcs hnr hnrs
  have hpP : st'.extra.p.pstable = true := by
    rw [hEx]
    exact vote_nextExtra_pstable_true _ _ _ _ _ _ _ _ _ _ _ h7l.2.1
      (decide_eq_false hnr2) (Or.inr (decide_eq_false hnp2))
  have hcP : st'.extra.c.pstable = true := by
    rw [hEx]
    exact vote_nextExtra_pstable_true _ _ _ _ _ _ _ _ _ _ _ h7l.2.2.1
      (decide_eq_false hnr3) (Or.inr (decide_eq_false hnp3))
  refine ⟨?_, hpP, hcP, hnodes', fun ⟨ha, hb'⟩ =>
    nextCommitDeadline_some pcall0 crypto cparams codec st tr _ hbcs h2
      (by rw [hb]; trivial) (by rw [hb]; exact hto) h6 h7 (by rw [hb]; exact hd)
      ⟨hcP, hnodes', ha, hb'⟩⟩
  rintro ⟨hs', hnu'⟩
  exfalso
  apply hnu'
  apply unanimousPrepare_next pcall crypto codec ctx0 st tr (some q) h6 hqs
  apply hA
  have hito := not_interruptTransitionOk_dest crypto codec ctx0 tr q d c l
    (EphemeralBroadcastRestriction.leader st)
    (decide (EphemeralBroadcastRestriction.leader st < st.nodes.length ∧
        st.nodes[EphemeralBroadcastRestriction.leader st]!.isSome))
      st.extra.pp hb hni
  rw [hEx] at hs'
  have hf :=
    (preprepare_nextExtra_facts st.extra.pp st.stable st.time st.delay _ _
    tr.abs.pp.deadline _ _ _ (decide_eq_false (fun h => hnrs
      ((transition1_retiring crypto codec tr ctx0 q d c l st hb).1 h.1)))
    (fun h => absurd (of_decide_eq_true h) hito)).2.1 hs'
  rcases hf with hf | hf
  · exact hf
  · exact absurd (of_decide_eq_true hf) hito

theorem abstract_nextBase_pstable {Private Message Nonce : Type}
    (pcall0 : Codec.Bytes Message →
        AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractEphemeralBroadcast.State Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce) :
    (AbstractEphemeralBroadcast.nextBase (pcall0 codec) crypto codec
      st tr).pstable =
      match tr.base with
      | .global _ => st.extra.pstable
      | .local_ dest ctx _ =>
        if dest < st.nodes.length ∧ st.nodes[dest]!.isSome then
          let sp := AbstractEphemeralBroadcast.proxy ctx.unseal_
            (pcall0 codec) crypto st st.nodes[dest]!.get!
          decide (AbstractEphemeralBroadcast.NextProtocolStable sp tr)
        else st.extra.pstable := by
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · simp only [AbstractEphemeralBroadcast.nextBase_old, hb]
  · simp only [AbstractEphemeralBroadcast.nextBase_old, hb]
    by_cases h1 : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · simp only [h1, not_true_eq_false, ↓reduceIte, and_self]
      unfold AbstractEphemeralBroadcast.nextExtra
      rw [hb]
    · simp only [h1, not_false_eq_true, ↓reduceIte]

theorem abstract_leader_interpret {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3) :
    AbstractEphemeralBroadcast.leader
      (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
          interpretNode st).extra.params
      (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
          interpretNode st).nodes.length = leader st := by
  simp only [AbstractEphemeralBroadcast.leader,
    ProofBuilder.semiInterpretStateExtra,
    ProofBuilder.semiInterpretNodes_spec, leader]
  rfl

theorem decide_congr_iff {p q : Prop} (h : p ↔ q) : decide p = decide q := by
  by_cases hp : p
  · simp [hp, h.mp hp]
  · simp [hp, (not_congr h).mp hp]

theorem proxy_leaderok {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (u : PreprepareAPI.UnsealQ)
    (pcall : AbstractEphemeralBroadcast.PrivateCall (Private P1 P2 P3))
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (st : State P1 P2 P3) (n : AbstractEphemeralBroadcast.Node) :
    (AbstractEphemeralBroadcast.proxy u pcall crypto
      (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
          interpretNode st) n).leaderok = decide (LeaderOkA st) := by
  simp only [AbstractEphemeralBroadcast.proxy_old]
  rw [abstract_leader_interpret, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  have e : (ProofBuilder.semiInterpretStateExtra codec
      interpretExtraState interpretNode
      st).nodes = ProofBuilder.semiInterpretNodes interpretNode codec st := rfl
  rw [e, getElem!_interpretNodes, ProofBuilder.semiInterpretNodes_spec]
  unfold LeaderOkA
  cases h : st.nodes[leader st]! <;> simp [interpretNodeHelper]

theorem reachable_nextExtra_protocolStable {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
    (hok : Sane st) (hbcs : BroadcastContextStep codec st tr) (h2 :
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
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy) :

    let pcall := applyCodec pcall0 codec
    let spec1 :=
        AbstractPreprepare.spec (Private := P1) (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
    let st' := next pcall crypto codec ctx0 st tr qy

    let refn := @interpretNode M1 M2 M3 P1 P2 P3
    let refst := @interpretExtraState M1 M2 M3 P1 P2 P3
    let reftr := interpretTransition (Nonce := Nonce) pcall0 cparams
    let ast := ProofBuilder.semiInterpretStateExtra codec refst refn st
    let atr : AbstractEphemeralBroadcast.Transition (Private P1 P2 P3) Nonce :=
      { base := tr.base, abs := reftr crypto codec st tr qy }

    let avv := interpretPrivateCall pcall0

    (interpretExtraState codec st').pstable =
      (AbstractEphemeralBroadcast.nextBase (avv codec) crypto codec ast
          atr).pstable := by
  have hlatch : LatchStep st tr := hbcs.1
  intro pcall spec1 spec2 spec3 ctx0 st' refn refst reftr ast atr avv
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
    unfold AbstractEphemeralBroadcast.NextProtocolStable
    rw [hatr, hb]
    dsimp only
    rw [hW]
    split_ifs with hc
    · refine ⟨fun h => Or.inr (Or.inr (decide_eq_true h)), fun h => ?_⟩
      obtain ⟨hc1, hto, hnret⟩ := hc
      have hnrs : ¬ RetiringStep st tr := by
        unfold RetiringStep; rw [hb]; intro h'; apply hnret
        unfold AbstractEphemeralBroadcast.Retiring; rw [hatr, hb]; exact h'
      obtain ⟨q, hq', -⟩ :=
          (queryValidity_local crypto codec _ st tr.base qy d c l hb h2).1 hd
      have hqs := queryValidity_some crypto codec _ st tr.base qy h2
      have SD := sends_durable_core pcall crypto codec ctx0 st tr qy hqs
      by_cases hsr' : SomeRetired st'.nodes
      · exact Or.inl hsr'
      have hsr : ¬ SomeRetired st.nodes := fun h => hsr' (SD.2.2.2.2.2.2.1 h)
      have h7 : InterpretProtocolStable st := of_decide_eq_true hc1
      rcases h with hs | hnp | hp
      · exact protocolStable_monotonic pcall0 crypto cparams codec st tr
          qy hbcs h2 (by rw [hb]; trivial) (by rw [hb]; exact hto) hs hok h7
          (by rw [hb]; exact fun ⟨_, _, h'⟩ => hnrs
               (by unfold RetiringStep; rw [hb]; exact h'))
      · unfold AbstractEphemeralBroadcast.PerturbProtocolStable at hnp
        rw [hatr, hb] at hnp
        dsimp only at hnp
        simp only [not_or] at hnp
        obtain ⟨hlok, -, hnm, hni⟩ := hnp
        have hlok' : LeaderOkC st := by
          have := not_not.mp hlok
          rw [proxy_leaderok] at this
          exact (leaderOkC_iff_a st hok).2 (of_decide_eq_true this)
        have hnm' : ∀ cr src msg ps, l = .message cr src msg ps →
            st.extra.pp.send = none := by
          intro cr src msg ps hl
          subst hl
          cases hx : st.extra.pp.send with
          | none => rfl
          | some _ =>
            exfalso
            apply hnm
            refine ⟨trivial, ?_⟩
            simp [AbstractEphemeralBroadcast.proxy_old, ast, refst,
                  ProofBuilder.semiInterpretStateExtra,
              interpretExtraState, interpretSend, hx]
        have hni' : l = .interrupt →
            ∀ v pf oc, c.interrupt () ≠ .send v pf oc := by
          intro hl v pf oc hci
          subst hl
          exact hni ⟨trivial, by rw [hci]; trivial⟩
        exact protocolStable_unperturbed pcall0 crypto cparams codec st tr qy
          hbcs h2 d c l hb hto hd hok h7 hlok' hsr hnrs hnm' hni'
      · exact of_decide_eq_true hp
    · exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

theorem abstract_nextNodeLocal_ccert_other {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractEphemeralBroadcast.StateProxy Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce)
    (d : Nat) (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l)
    (hr : ¬ AbstractEphemeralBroadcast.Retiring sp.time tr)
    (hcr : ¬ AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec
      c.unseal_ pcall sp.xz.csend sp.size sp.extra.priv sp.node d
        (EnumeratedNetwork.transitionEvent crypto tr.base)) :
    (AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec sp tr).ccert =
      sp.node.ccert := by
  unfold AbstractEphemeralBroadcast.nextNodeLocal
  unfold AbstractEphemeralBroadcast.nextNodeRule
  simp only [hr, ↓reduceIte]
  rw [hb] at hcr
  simp only [hb, hcr, ↓reduceIte]
  split_ifs <;> rfl

theorem abstract_nextNodeLocal_ccert_commit {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractEphemeralBroadcast.StateProxy Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce)
    (d : Nat) (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (msg : Runtime.Message) (sigs : List Signature) (pcert : ValueCertificate)
    (val : ViewValue) (hb : tr.base = .local_ d c l)
    (hr : ¬ AbstractEphemeralBroadcast.Retiring sp.time tr)
    (he : EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs)
    (hph : pcall.phase (EphemeralBroadcastAPI.checkViewProof c.unseal_)
      sp.extra.priv d msg sigs = .commit pcert val)
    (hcr : AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec c.unseal_
      pcall sp.xz.csend sp.size sp.extra.priv sp.node d
        (EnumeratedNetwork.transitionEvent crypto tr.base)) :
    (AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec sp tr).ccert =
      if sp.extra.send.isSome then
        some ({ pcert with view := sp.extra.params.view },
            sp.extra.send.get!.1) else none := by
  unfold AbstractEphemeralBroadcast.nextNodeLocal
  unfold AbstractEphemeralBroadcast.nextNodeRule
  simp only [hr, ↓reduceIte]
  rw [hb] at hcr he
  simp only [hb]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcr)]
  simp only [he, hph]

theorem vote_nextNodeLocal_recv_cases_ok {Private Message Nonce : Type}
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
          size node d lmsg (EnumeratedNetwork.signMessages crypto ps src)) := by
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
    obtain ⟨hr1, -⟩ := h4
    exact ⟨by simpa [Option.isNone_iff_eq_none] using hr1.2.2.2.1, _, _, _, _,
               _, _, rfl, hr1⟩

theorem lockstep3_message_inv {M1 M2 M3 C1 C2 C3 Nonce : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (d : Nat)
    (ctx : JoinProgram3.X3 C1 C2 C3)
    (l : EnumeratedNetwork.LocalTransition Nonce) (d' : Nat) (ctx' : C3)
    (cr : Time) (src : NodeID) (m : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (h : AbstractProtocol3.lockstep3 codec (.local_ d ctx l) = .local_ d' ctx'
        (.message cr src m ps)) :
    d' = d ∧ ctx' = ctx.c ∧ l = .message cr src m ps := by
  unfold AbstractProtocol3.lockstep3 at h
  cases l with
  | message => dsimp only at h; split_ifs at h <;> simp_all
  | _ => simp_all

theorem interpretPhase_commit {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (pcall : PrivateCall P1 P2 P3)
    (pfcheck : EphemeralBroadcastAPI.CheckViewProofQ)
    (st : State P1 P2 P3) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hacc : AbstractEphemeralVote.AcceptCertificateHelper
      (AbstractProtocol3.codec3 codec) pfcheck
      pcall.c st.extra.c.priv (computeCommitSend st.nodes) st.nodes.length
        st.nodes[d]!.get!.c d msg sigs) :
    interpretPhaseHelper codec pcall pfcheck (interpretPrivate st) d msg sigs =
      .commit
        { view := st.extra.p.params.view, votedata :=
            (pcall.c.decode msg sigs).get!.raw,
          voters := pcall.c.newCertificate st.extra.c.priv d
            (pcall.c.decode msg sigs).get!.src
            (pcall.c.decode msg sigs).get!.raw sigs }
        (pcall.c.decode msg sigs).get!.val := by
  unfold interpretPhaseHelper interpretPrivate
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd), ite_eq_left_of_eq_true _ _
      (eq_true hacc)]

theorem interpretPhase_commit_inv {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (pcall : PrivateCall P1 P2 P3)
    (pfcheck : EphemeralBroadcastAPI.CheckViewProofQ)
    (st : State P1 P2 P3) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature)
    (h : interpretPhaseHelper codec pcall pfcheck (interpretPrivate st) d msg
        sigs ≠ .noop) : (d < st.nodes.length ∧ st.nodes[d]!.isSome) ∧
    AbstractEphemeralVote.AcceptCertificateHelper
      (AbstractProtocol3.codec3 codec) pfcheck
      pcall.c st.extra.c.priv (computeCommitSend st.nodes) st.nodes.length
        st.nodes[d]!.get!.c d msg sigs := by
  unfold interpretPhaseHelper interpretPrivate at h
  dsimp only at h
  split_ifs at h with h1 h2
  · exact ⟨h1, h2⟩
  · exact absurd rfl h
  · exact absurd rfl h

theorem commitCert_dest {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
 (hok : Sane st) (hbcs : BroadcastContextStep codec st tr) (h2 :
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
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome) :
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
    st'.nodes[d]!.get!.c.recv =
      (AbstractEphemeralBroadcast.nextNodeLocal (avv codec) crypto codec
        (AbstractEphemeralBroadcast.proxy c.unseal_ (avv codec) crypto ast
          (interpretNodeHelper st.nodes[d]!.get!)) atr).ccert := by
  intro pcall spec1 spec2 spec3 ctx0 st' ast atr avv
  obtain ⟨q, hq, hq1, hq2, hq3⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h2 hb hd
  subst hq
  have hni := hok.nodes
  have hv1 := hok.ppPView
  have hv2 := hok.ppCView
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr (some q) :=
      hN
  set node := st.nodes[d]!.get! with hnode
  have hR :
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
  have hcs_eq : AbstractEphemeralBroadcast.computeCommitSend ast.nodes =
      computeCommitSend st.nodes := computeCommitSend_interpret codec st
  set sp := AbstractEphemeralBroadcast.proxy c.unseal_ (avv codec) crypto ast
    (interpretNodeHelper node) with hsp
  have hlatch : LatchStep st tr := hbcs.1
  by_cases hret : AbstractEphemeralBroadcast.Retiring sp.time atr
  · have hrs : RetiringStep st tr := by
      unfold RetiringStep; rw [hb]
      unfold AbstractEphemeralBroadcast.Retiring
          at hret; rw [hatrb] at hret; exact hret
    have h3r := (transition3_retiring crypto codec tr ctx0 q d c l st hb).2 hrs
    unfold AbstractEphemeralBroadcast.nextNodeLocal
    unfold AbstractEphemeralBroadcast.nextNodeRule
    simp only [hret, ↓reduceIte, hatrb]
    rw [hR, AbstractEphemeralVote.nextNodeLocal,
      vote_nextNodeActive_retiring _ _ _ _ _ _ _ _ _ h3r]
  have hnrs : ¬ RetiringStep st tr := fun h => hret (by
    unfold RetiringStep at h; rw [hb] at h
    unfold AbstractEphemeralBroadcast.Retiring; rw [hatrb]; exact h)
  have hnr3 : ¬ AbstractEphemeralVote.Retiring st.time
      (transition3 crypto codec tr ctx0 (some q)) := fun h =>
      hnrs ((transition3_retiring crypto codec tr ctx0 q d c l st hb).1 h)
  have hsp_csend : sp.xz.csend = computeCommitSend st.nodes := hcs_eq
  have hEx := nextExtra_local pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
  rw [← hE] at hEx
  replace hEx : st'.extra = _ := hEx
  have htr3a : (transition3 crypto codec tr ctx0 (some q)).abs = tr.abs.c := by
    rw [transition3_local crypto codec tr ctx0 q d c l hb]
  have hph_eq : ∀ msg sigs,
      (avv codec).phase (EphemeralBroadcastAPI.checkViewProof c.unseal_)
      sp.extra.priv d msg sigs = interpretPhaseHelper codec pcall
        (EphemeralBroadcastAPI.checkViewProof c.unseal_)
          (interpretPrivate st) d msg sigs :=
    fun _ _ => rfl
  by_cases hcr : AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec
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
          (EphemeralBroadcastAPI.checkViewProof c.unseal_)
          (interpretPrivate st) d lmsg (EnumeratedNetwork.signMessages crypto ps src) ≠
            .noop := by
        intro hn
        rw [hph_eq, hn] at hphc
        exact hphc
      obtain ⟨-, hacc⟩ :=
          interpretPhase_commit_inv codec pcall _ st d lmsg _ hnn
      have hph := interpretPhase_commit codec pcall _ st d lmsg _ hd hacc
      rw [abstract_nextNodeLocal_ccert_commit (avv codec) crypto codec
        sp atr d c _ lmsg
        (EnumeratedNetwork.signMessages crypto ps src) _ _ hatrb hret he
          (by rw [hph_eq, hph]) hcr]
      · obtain ⟨m, hm⟩ := decode3_commit codec lmsg hacc.2.1.1
        have htr3 := transition3_local crypto codec tr ctx0 q d c _ hb
        rw [(lockstep_commit codec d _ cr src lmsg ps m hm).2.2] at htr3
        have hcert :=
          hq3.2.2.2.2.2.2.2.2.2.1 d lmsg (EnumeratedNetwork.signMessages crypto ps src)
          hacc.2.1.2.2.1 hacc.2.2.2.2.1
        have hrec := vote_nextNodeLocal_recv_accept pcall.c crypto
          (AbstractProtocol3.codec3 codec)
          (computeCommitSend st.nodes) st.extra.c st.nodes.length st.time
          (transition3 crypto codec tr ctx0 (some q)) node.c hnr3 d _ cr
            src lmsg ps
          (by rw [htr3]) hacc hcert
        rw [hR, hrec]
        have hcs :
            (AbstractEphemeralBroadcast.computeCommitSend ast.nodes).isSome :=
            by rw [hcs_eq]; exact hacc.1
        obtain ⟨hsend, hval⟩ := commit_send_is_proposal codec st hok hcs
        have hsend' : sp.extra.send.isSome := hsend
        rw [ite_eq_left_of_eq_true _ _ (eq_true hsend')]
        have hvv : (pcall.c.decode lmsg
            (EnumeratedNetwork.signMessages crypto ps src)).get!.val =
            sp.extra.send.get!.1 := by
          rw [hacc.2.2.2.2.2]
          rw [← hcs_eq]; exact hval
        rw [hvv]
        congr 3
        show st.extra.c.params.view = st.extra.pp.params.view
        rw [hv2]
    | interrupt =>
      exfalso; rw [hatrb] at hcr; exact hcr
    | timeout t =>
      exfalso; rw [hatrb] at hcr; exact hcr
  ·
    rw [abstract_nextNodeLocal_ccert_other (avv codec) crypto codec sp atr d c l
        hatrb hret hcr]
    · rw [hR]
      show _ = node.c.recv
      rcases vote_nextNodeLocal_recv_cases_ok pcall.c crypto
          (AbstractProtocol3.codec3 codec)
          (computeCommitSend st.nodes) st.extra.c st.nodes.length st.time
          (transition3 crypto codec tr ctx0 (some q)) node.c hnr3 with
        h | ⟨h0, d', ctx', cr, src, lmsg, ps, hb3, hacc⟩
      · exact h
      · exfalso
        apply hcr
        rw [transition3_local crypto codec tr ctx0 q d c l hb] at hb3
        obtain ⟨hdd, hcc, hll⟩ :=
            lockstep3_message_inv codec d _ l d' ctx' cr src lmsg ps hb3
        subst hll
        rw [hdd, hcc] at hacc
        have he : EnumeratedNetwork.transitionEvent crypto atr.base =
            .message lmsg (EnumeratedNetwork.signMessages crypto ps src) := by
              rw [hatrb]; rfl
        rw [he]
        obtain ⟨m, hm⟩ := decode3_commit codec lmsg hacc.2.1.1
        have hph := interpretPhase_commit codec pcall
          (EphemeralBroadcastAPI.checkViewProof c.unseal_) st d lmsg _ hd hacc
        refine ⟨by simp [hm], by rw [hsp_csend]; exact hacc.1, ?_, ?_, ?_, ?_⟩
        · rw [hph_eq, hph]; trivial
        · rw [hph_eq, hph, hsp_csend]; exact hacc.2.2.2.2.2
        · intro hv
          exfalso
          have hpv : node.p.vproof.isSome := by
            rw [(hni d hd).vproofEq]; exact hacc.2.2.1
          have hv' : node.p.vproof.isNone := hv
          cases hx : node.p.vproof <;> simp_all
        · show node.c.recv.isNone
          rw [h0]; rfl

theorem getElem!_set_same {A : Type} [Inhabited A] (l : List A)
    (i : Nat) (x : A) (h : i < l.length) : (l.set i x)[i]! = x := by
  simp only [getElem!_def, List.getElem?_set_self h]

theorem getElem!_set_other {A : Type} [Inhabited A] (l : List A)
    (j i : Nat) (x : A) (h : j ≠ i) : (l.set j x)[i]! = l[i]! := by
  simp only [getElem!_def, List.getElem?_set_ne h]

theorem allCommitDelivered_next {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)

    (hok : Sane st)
    (hbcs : BroadcastContextStep codec st tr)
    (h2 :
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
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy) :
    let pcall := applyCodec pcall0 codec
    let spec1 :=
        AbstractPreprepare.spec (Private := P1) (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
    let st' := next pcall crypto codec ctx0 st tr qy

    let refn := @interpretNode M1 M2 M3 P1 P2 P3
    let refst := @interpretExtraState M1 M2 M3 P1 P2 P3
    let reftr := interpretTransition (Nonce := Nonce) pcall0 cparams
    let ast := ProofBuilder.semiInterpretStateExtra codec refst refn st
    let atr : AbstractEphemeralBroadcast.Transition (Private P1 P2 P3) Nonce :=
      { base := tr.base, abs := reftr crypto codec st tr qy }

    let avv := interpretPrivateCall pcall0
    let anodes' :=
        AbstractEphemeralBroadcast.nextNodes (avv codec) crypto codec ast atr

    AllCommitDelivered st'.nodes ↔
        AbstractEphemeralBroadcast.AllDelivered anodes' := by
  intro pcall spec1 spec2 spec3 ctx0 st' refn refst reftr ast atr avv anodes'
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
  have hfacts : anodes'.length = st.nodes.length ∧
      (∀ i : Nat, anodes'[i]!.isSome = st.nodes[i]!.isSome) ∧
      (∀ i : Nat, i < st.nodes.length → st.nodes[i]!.isSome →
        anodes'[i]!.get!.ccert = st'.nodes[i]!.get!.c.recv) := by
    have hsame : anodes' = ast.nodes →
        (∀ i : Nat, st'.nodes[i]! = st.nodes[i]!) →
        anodes'.length = st.nodes.length ∧
        (∀ i : Nat, anodes'[i]!.isSome = st.nodes[i]!.isSome) ∧
        (∀ i : Nat, i < st.nodes.length → st.nodes[i]!.isSome →
          anodes'[i]!.get!.ccert = st'.nodes[i]!.get!.c.recv) := by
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
              (AbstractEphemeralBroadcast.nextNodeLocal (avv codec) crypto codec
              (AbstractEphemeralBroadcast.proxy ctx.unseal_
                (avv codec) crypto ast ast.nodes[dest]!.get!) atr))
          else ast.nodes
        | .global _ => ast.nodes) :=
      AbstractEphemeralBroadcast.nextNodes_old _ _ _ _ _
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
            exact (commitCert_dest pcall0 crypto cparams codec st tr qy hok hbcs
                h2 d c l hb hd).symm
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
  rw [AbstractEphemeralBroadcast.allDelivered_iff]
  constructor
  · intro h i ⟨hi, hs⟩
    rw [hAl] at hi; rw [hAs] at hs
    rw [hAc i hi hs]
    exact h i ⟨by rw [hlen']; exact hi, by rw [hval']; exact hs⟩
  · intro h i ⟨hi, hs⟩
    rw [hlen'] at hi; rw [hval'] at hs
    rw [← hAc i hi hs]
    exact h i ⟨by rw [hAl]; exact hi, by rw [hAs]; exact hs⟩

theorem noneRetired_facts {P1 P2 P3 : Type} (st : State P1 P2 P3)
    (h1 : ¬ SomeRetired st.nodes) : (LeaderOkC st ↔
        (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome)) ∧
    (LeaderOkA st ↔
        (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome)) ∧
    (AllPreprepareDeliveredU st.nodes ↔ AllPreprepareDelivered st.nodes) ∧
    (AllPrepareDeliveredU st.nodes ↔ AllPrepareDelivered st.nodes) ∧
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
        ⟨hid.1, hid.2.1⟩⟩, hn⟩

theorem retired_proposed {P1 P2 P3 : Type} (st : State P1 P2 P3) (h1 : Sane st)
    (h2 : SomeRetired st.nodes) : st.extra.pp.send.isSome ∨ ¬ LeaderOkA st := by
  obtain ⟨x, hx1, hx2, hx3⟩ := h2
  by_cases hA : LeaderOkA st
  · left
    have hC : LeaderOkC st := (leaderOkC_iff_a st h1).2 hA
    have hni := h1.nodes x ⟨hx1, hx2⟩
    rcases hx3 with h | h | h
    ·
      have := hni.ppRetired h
      subst this
      exact absurd (Or.inl h) hA.2.2
    · exact hni.pSendProposed ⟨hni.pRetired h, hC⟩
    · obtain ⟨hps, -⟩ := hni.cSendQuorum (hni.cRetired h)
      obtain ⟨k, hk, hkn, hks⟩ := computePrepareSend_isSome_node st.nodes hps
      have hkp : st.nodes[k]!.get!.p.send.isSome := by rw [hks]; exact hps
      exact (h1.nodes k ⟨hk, hkn⟩).pSendProposed ⟨hkp, hC⟩
  · exact Or.inr hA

theorem sends_causal {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)

    (h1 : Invar crypto codec st) :
    ((computeCommitSend st.nodes).isSome →
        (computePrepareSend st.nodes).isSome) ∧
    ((computePrepareSend st.nodes).isSome → (interpretSend st).isSome) := by
  have hni := h1.nodes
  refine ⟨fun hc => ?_, fun hp => ?_⟩
  · obtain ⟨k, hk, hkn, hks⟩ := computeCommitSend_isSome_node st.nodes hc
    have hcs : st.nodes[k]!.get!.c.send.isSome := by rw [hks]; exact hc
    exact ((hni k ⟨hk, hkn⟩).cSendQuorum hcs).1
  · obtain ⟨k, hk, hkn, hks⟩ := computePrepareSend_isSome_node st.nodes hp
    have hps : st.nodes[k]!.get!.p.send.isSome := by rw [hks]; exact hp
    unfold interpretSend
    dsimp only
    by_cases hs : st.extra.pp.send.isSome
    · simp [hs]
    · have hl : ¬ LeaderOkA st := fun ha =>
        hs ((hni k ⟨hk, hkn⟩).pSendProposed ⟨hps, (leaderOkC_iff_a st h1).2 ha⟩)
      simp only [hs, Bool.false_eq_true, ↓reduceIte, hl,
        not_false_eq_true, hp, and_self, Option.isSome_some]
theorem interpretDeadline_some_cases {P1 P2 P3 : Type} (delay : Time)
    (ex : ExtraState P1 P2 P3) (nodes : List (Option Node)) (w : Time)
    (h : interpretDeadline delay ex nodes = some w) :
    ¬ AllCommitDelivered nodes ∧
    (ProtocolDefinitions.leader ex.pp.params.leader0 nodes.length
      ex.pp.params.view < nodes.length ∧
      nodes[ProtocolDefinitions.leader ex.pp.params.leader0 nodes.length
          ex.pp.params.view]!.isSome) ∧
    ((ex.c.deadline = some w) ∨ (ex.c.deadline = none ∧
       ¬ ((computeCommitSend nodes).isSome ∧ UnanimousCommit nodes
           (computeCommitSend nodes).get!) ∧
       ∃ p, ex.p.deadline = some p ∧ w = p + delay + delay + 1 + 1 + 1) ∨
     (ex.c.deadline = none ∧
       ¬ ((computeCommitSend nodes).isSome ∧ UnanimousCommit nodes
           (computeCommitSend nodes).get!) ∧ ex.p.deadline = none ∧
       ¬ ((computePrepareSend nodes).isSome ∧ UnanimousPrepare nodes
           (computePrepareSend nodes).get!) ∧
       ∃ pp, ex.pp.deadline = some pp ∧
         w = pp + delay + delay + delay + delay + 1 + 1 + 1 + 1 + 1 + 1)) := by
  unfold interpretDeadline at h
  dsimp only at h
  split_ifs at h with h1 hr h2 h3 h4 h5 h6 h7
  · exact ⟨h1, ⟨h2.1, h2.2.1⟩, Or.inl h⟩
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h5
    rw [hp, Option.get!_some] at h
    refine ⟨h1, ⟨h2.1, h2.2.1⟩, Or.inr
        (Or.inl ⟨by simpa using h3, h4, p, hp, (Option.some.inj h).symm⟩)⟩
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h7
    rw [hp, Option.get!_some] at h
    refine ⟨h1, ⟨h2.1, h2.2.1⟩, Or.inr (Or.inr ⟨by simpa using h3, h4, by simpa
                                                                           using
                                                                           h5,
                                                                           h6,
                                                                           p,
                                                                           hp,
      (Option.some.inj h).symm⟩)⟩

theorem interpretDeadline_of_c {P1 P2 P3 : Type} (delay : Time)
    (ex : ExtraState P1 P2 P3) (nodes : List (Option Node)) (w : Time)
    (h1 : ¬ AllCommitDelivered nodes) (hnr : ¬ SomeRetired nodes)
    (h2 : ProtocolDefinitions.leader ex.pp.params.leader0 nodes.length
      ex.pp.params.view < nodes.length ∧
      nodes[ProtocolDefinitions.leader ex.pp.params.leader0 nodes.length
          ex.pp.params.view]!.isSome) (h3 : ex.c.deadline = some w) :
    interpretDeadline delay ex nodes = some w := by
  unfold interpretDeadline
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _
    (eq_false hnr), ite_eq_right_of_eq_false _ _
    (eq_false (not_not.mpr ⟨h2.1, h2.2, fun h => hnr ⟨_, h2.1, h2.2, h⟩⟩)),
    ite_eq_left_of_eq_true _ _ (eq_true (by rw [h3]; rfl)), h3]

theorem interpretDeadline_of_p {P1 P2 P3 : Type} (delay : Time)
    (ex : ExtraState P1 P2 P3) (nodes : List (Option Node)) (p : Time)
    (h1 : ¬ AllCommitDelivered nodes) (hnr : ¬ SomeRetired nodes)
    (h2 : ProtocolDefinitions.leader ex.pp.params.leader0 nodes.length
      ex.pp.params.view < nodes.length ∧
      nodes[ProtocolDefinitions.leader ex.pp.params.leader0 nodes.length
          ex.pp.params.view]!.isSome) (h3 : ex.c.deadline = none)
    (h4 : ¬ ((computeCommitSend nodes).isSome ∧ UnanimousCommit nodes
        (computeCommitSend nodes).get!)) (h5 : ex.p.deadline = some p) :
    interpretDeadline delay ex nodes =
      some (p + delay + delay + 1 + 1 + 1) := by
  unfold interpretDeadline
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _
    (eq_false hnr), ite_eq_right_of_eq_false _ _
    (eq_false (not_not.mpr ⟨h2.1, h2.2, fun h => hnr ⟨_, h2.1, h2.2, h⟩⟩)),
    ite_eq_right_of_eq_false _ _ (eq_false (by rw [h3]; simp)),
      ite_eq_right_of_eq_false _ _ (eq_false h4),
    ite_eq_left_of_eq_true _ _ (eq_true (by rw [h5]; rfl)), h5,
      Option.get!_some]

theorem interpretDeadline_of_pp {P1 P2 P3 : Type} (delay : Time)
    (ex : ExtraState P1 P2 P3) (nodes : List (Option Node)) (pp : Time)
    (h1 : ¬ AllCommitDelivered nodes) (hnr : ¬ SomeRetired nodes)
    (h2 : ProtocolDefinitions.leader ex.pp.params.leader0 nodes.length
      ex.pp.params.view < nodes.length ∧
      nodes[ProtocolDefinitions.leader ex.pp.params.leader0 nodes.length
          ex.pp.params.view]!.isSome) (h3 : ex.c.deadline = none)
    (h4 : ¬ ((computeCommitSend nodes).isSome ∧ UnanimousCommit nodes
        (computeCommitSend nodes).get!)) (h5 : ex.p.deadline = none)
    (h6 : ¬ ((computePrepareSend nodes).isSome ∧ UnanimousPrepare nodes
        (computePrepareSend nodes).get!))
    (h7 : ex.pp.deadline = some pp) : interpretDeadline delay ex nodes =
      some (pp + delay + delay + delay + delay + 1 + 1 + 1 + 1 + 1 + 1) := by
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

theorem interpretDeadline_none {P1 P2 P3 : Type} (delay : Time)
    (ex : ExtraState P1 P2 P3) (nodes : List (Option Node))
    (h : AllCommitDelivered nodes ∨
      ¬ (ProtocolDefinitions.leader ex.pp.params.leader0 nodes.length
        ex.pp.params.view < nodes.length ∧
        nodes[ProtocolDefinitions.leader ex.pp.params.leader0 nodes.length
            ex.pp.params.view]!.isSome) ∨
      (ex.c.deadline = none ∧ ex.p.deadline = none ∧ ex.pp.deadline = none)) :
    interpretDeadline delay ex nodes = none := by
  cases hx : interpretDeadline delay ex nodes with
  | none => rfl
  | some w =>
    obtain ⟨h1, h2, h3⟩ := interpretDeadline_some_cases delay ex nodes w hx
    rcases h with h | h | ⟨hc, hp, hpp⟩
    · exact absurd h h1
    · exact absurd h2 h
    · rcases h3 with h3 | ⟨-, -, p, hp', -⟩ | ⟨-, -, -, -, p, hp', -⟩
      · rw [hc] at h3; cases h3
      · rw [hp] at hp'; cases hp'
      · rw [hpp] at hp'; cases hp'

theorem preprepare_nextExtra_send_new {Private : Type}
    (ex : AbstractPreprepare.ExtraState Private)
    (stable : Bool) (time delay : Time) (delivered' : Bool)
    (deadline : Option Time) (interrupt : PreprepareAPI.InterruptQ)
    (retiring leaderRetiring : Bool) (hlr : leaderRetiring = false)
    (v : ViewValue) (pf : ViewProof) (oc : Option ValueCertificate)
    (hi : interrupt () = .send v pf oc) :
    (AbstractPreprepare.nextExtra ex stable time delay true delivered' deadline
      interrupt retiring leaderRetiring).send = some (v, pf) := by
  unfold AbstractPreprepare.nextExtra
  dsimp only
  rw [hi]
  split_ifs <;> first | rfl | simp_all

theorem preprepare_nextExtra_send_keep {Private : Type}
    (ex : AbstractPreprepare.ExtraState Private)
    (stable : Bool) (time delay : Time) (delivered' : Bool)
    (deadline : Option Time) (interrupt : PreprepareAPI.InterruptQ)
    (retiring leaderRetiring : Bool) (hlr : leaderRetiring = false) :
    (AbstractPreprepare.nextExtra ex stable time delay false delivered' deadline
      interrupt retiring leaderRetiring).send = ex.send := by
  unfold AbstractPreprepare.nextExtra
  dsimp only
  split_ifs <;> first | rfl | simp_all

section SendFacts
variable {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (q : Query) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)

theorem interruptTransitionOk_local_iff (leader : NodeID) (leaderok : Bool)
    (ex : AbstractPreprepare.ExtraState P1) (hb : tr.base = .local_ d c l) :
    AbstractPreprepare.InterruptTransitionOk leader leaderok ex
      (transition1 crypto codec tr ctx0 (some q)) ↔
    (l = .interrupt ∧ leaderok = true ∧ d = leader ∧ ex.send.isNone ∧
      ∃ v pf oc, c.interrupt () = .send v pf oc) := by
  unfold AbstractPreprepare.InterruptTransitionOk
  rw [transition1_local crypto codec tr ctx0 q d c l hb]
  have he : EnumeratedNetwork.transitionEvent crypto tr.base =
    EnumeratedNetwork.transitionEvent crypto
    (EnumeratedNetwork.Transition.local_ d c l : EnumeratedNetwork.Transition
        EphemeralBroadcastAPI.Context Nonce) := by
    rw [hb]
  rw [he]
  cases l with
  | interrupt =>
    simp only [AbstractProtocol3.lockstep1,
      EphemeralBroadcastImplementation.context,
      EphemeralBroadcastImplementation.preprepareContext,
        EnumeratedNetwork.transitionEvent,
      EphemeralBroadcastImplementation.preprepareInterrupt, true_and]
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
    simp only [AbstractProtocol3.lockstep1]
    constructor
    · rintro ⟨h, -⟩; exact h.elim
    · rintro ⟨h, -⟩; cases h
  | message cr src msg ps =>
    simp only [AbstractProtocol3.lockstep1,
      EphemeralBroadcastImplementation.context,
      EphemeralBroadcastImplementation.preprepareContext,
        EnumeratedNetwork.transitionEvent]
    constructor
    · split_ifs
      · rintro ⟨h, -⟩; exact h.elim
      · rintro ⟨-, -, -, -, h⟩; exact h.elim
    · rintro ⟨h, -⟩; cases h

theorem preprepareInterrupt_local (hb : tr.base = .local_ d c .interrupt)
    (v : ViewValue) (pf : ViewProof) (oc : Option ValueCertificate)
    (hi : c.interrupt () = .send v pf oc) :
    EphemeralBroadcastImplementation.preprepareInterrupt c
      (EnumeratedNetwork.transitionEvent crypto
          (transition1 crypto codec tr ctx0 (some q)).base) () =
      .send v pf oc := by
  rw [transition1_local crypto codec tr ctx0 q d c _ hb]
  simp only [AbstractProtocol3.lockstep1, EnumeratedNetwork.transitionEvent,
    EphemeralBroadcastImplementation.preprepareInterrupt, hi]

theorem fresh_prepare_send_dest (hb : tr.base = .local_ d c l)
    (v : ViewValue) (h0 : st.nodes[d]!.get!.p.send = none)
    (hnr : ¬ AbstractEphemeralVote.Retiring st.time
        (transition2 crypto codec tr ctx0 (some q)))
    (h : (AbstractEphemeralVote.nextNodeLocal (applyCodec pcall0 codec).p crypto
      (AbstractProtocol3.codec2 codec) (computePrepareSend st.nodes) st.extra.p
        st.nodes.length st.time (transition2 crypto codec tr ctx0 (some q))
        st.nodes[d]!.get!.p).send = some v) :
    ¬ c.checkTimedOut () ∧ (q.pp.nowSendableMessage c.unseal_ ()).isSome ∧
    v = (q.pp.nowSendableMessage c.unseal_ ()).get!.1 := by
  obtain ⟨d', ctx2, pf, hb2, hi⟩ :=
      vote_nextNodeLocal_send_fresh _ _ _ _ _ _ _ _ _ hnr v h0 h
  rw [transition2_local crypto codec tr ctx0 q d c l hb] at hb2
  obtain ⟨l2, hl2, -⟩ :=
    lockstep2_local codec d (EphemeralBroadcastImplementation.context codec
    (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
  simp only [hl2, EnumeratedNetwork.Transition.local_.injEq] at hb2
  obtain ⟨-, rfl, -⟩ := hb2
  change EphemeralBroadcastImplementation.prepareInterruptHelper q c
    (EnumeratedNetwork.transitionEvent crypto tr.base) = _ at hi
  unfold EphemeralBroadcastImplementation.prepareInterruptHelper at hi
  dsimp only at hi
  split_ifs at hi with h1 h2 h3 h4
  all_goals first
    | exact absurd hi (interruptWake_not_send _ _ _ _)
    | (simp at hi; done)
    | (simp only [EphemeralVoteAPI.InterruptR.send.injEq] at hi
       exact ⟨by simpa using h3, h4, hi.1.symm⟩)

end SendFacts

private theorem nextDeadline_le_old {Private : Type} (pstable' : Bool)
    (time delay w : Time) (send : Option ViewValue) (delivered' : Bool)
    (tr : AbstractEphemeralVote.ExtraTransition Private)
    (hs : send.isSome = true)
    (h : (AbstractEphemeralVote.nextDeadline pstable' time delay (some w) send
      false delivered' tr).isSome = true) :
    (AbstractEphemeralVote.nextDeadline pstable' time delay (some w) send
      false delivered' tr).get! ≤ w := by
  unfold AbstractEphemeralVote.nextDeadline at h ⊢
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
    generalize (if AbstractEphemeralVote.ValidAcquireDeadline time delay tr then
      tr.deadline.get! else time) = t0
    split_ifs with c5
    · exact Nat.le_refl _
    · exact Nat.le_of_not_lt (fun hlt => c5 ⟨trivial, hlt⟩)
  · simp [c4] at h

theorem vote_nextExtra_deadline_le {Private : Type}
    (certx : Private → ValueCertificate → Option ViewValue)
    (stable : Bool) (time delay : Time)
    (ex : AbstractEphemeralVote.ExtraState Private)
    (perturb : Bool) (send send' : Option ViewValue)
    (delivered' retiring : Bool)
    (tr : AbstractEphemeralVote.ExtraTransition Private) (hr : retiring = false)
    (hs : send.isSome) (hd : ex.deadline.isSome) (h' :
      (AbstractEphemeralVote.nextExtra certx stable time delay ex
      perturb send send' delivered' retiring tr).deadline.isSome) :
    (AbstractEphemeralVote.nextExtra certx stable time delay ex
      perturb send send' delivered' retiring tr).deadline.get! ≤
        ex.deadline.get! := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hd
  have hn : (send.isNone && send'.isSome) = false := by cases send <;> simp_all
  revert h'
  unfold AbstractEphemeralVote.nextExtra
  dsimp only
  rw [hn, hw, hr]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs
  all_goals first
    | (intro h; simp at h)
    | exact nextDeadline_le_old _ _ _ _ _ _ _ hs

theorem preprepare_nextExtra_deadline_keep {Private : Type}
    (ex : AbstractPreprepare.ExtraState Private)
    (stable : Bool) (time delay : Time) (delivered' : Bool)
    (deadline : Option Time) (interrupt : PreprepareAPI.InterruptQ)
    (retiring leaderRetiring : Bool) (hr : retiring = false)
    (hlr : leaderRetiring = false)
    (hst : stable = true) (hdl : delivered' = false) (hd : ex.deadline.isSome) :
    (AbstractPreprepare.nextExtra ex stable time delay false delivered' deadline
      interrupt retiring leaderRetiring).deadline = ex.deadline := by
  unfold AbstractPreprepare.nextExtra
  subst hst hdl
  dsimp only
  simp [hd, hr, hlr]

theorem preprepare_nextExtra_deadline_new {Private : Type}
    (ex : AbstractPreprepare.ExtraState Private)
    (stable : Bool) (time delay : Time) (delivered' : Bool)
    (deadline : Option Time) (interrupt : PreprepareAPI.InterruptQ)
    (retiring leaderRetiring : Bool) (hlr : leaderRetiring = false)
    (v : ViewValue) (pf : ViewProof) (oc : Option ValueCertificate)
    (hst : stable = true) (hdl : delivered' = false)
    (hi : interrupt () = .send v pf oc) :
    (AbstractPreprepare.nextExtra ex stable time delay true delivered' deadline
      interrupt retiring leaderRetiring).deadline = some (time + delay) := by
  unfold AbstractPreprepare.nextExtra
  subst hst hdl
  dsimp only
  rw [hi]
  simp [hlr]

theorem unanimousCommit_allPrepareDelivered {P1 P2 P3 : Type}
    (st : State P1 P2 P3)
    (hni : NodesInvar st) (h : (computeCommitSend st.nodes).isSome ∧
      UnanimousCommit st.nodes (computeCommitSend st.nodes).get!) :
    AllPrepareDeliveredU st.nodes := by
  intro i ⟨hi, hs, hr⟩
  exact ((hni i ⟨hi, hs⟩).cSendRecv hr (h.2 i ⟨hi, hs⟩).1).1

theorem unanimousPrepare_allPreprepareDelivered {P1 P2 P3 : Type}
    (st : State P1 P2 P3)
    (hni : NodesInvar st) (h : (computePrepareSend st.nodes).isSome ∧
      UnanimousPrepare st.nodes (computePrepareSend st.nodes).get!) :
    AllPreprepareDeliveredU st.nodes := by
  intro i ⟨hi, hs, hr⟩
  exact ((hni i ⟨hi, hs⟩).pSendRecv hr (h.2 i ⟨hi, hs⟩).1).1

theorem allPrepareDelivered_nextNodes {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)

    (hq : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome →
      ∃ q, qy = some q ∧ AbstractEphemeralVote.ContextStepOk crypto.hash st.nodes[d]!.get!.p
          (transition2 crypto codec tr ctx0 qy))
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
      (fun h' => hnrs
          ((transition2_retiring crypto codec tr ctx0 q i c' l' st hb).1 h'))
      (h i ⟨hi, hsi⟩)

theorem honest_send_iff {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall (Private P1 P2 P3))
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (st : State P1 P2 P3) (n : AbstractEphemeralBroadcast.Node)
    (atr : AbstractEphemeralBroadcast.Transition (Private P1 P2 P3) Nonce)
    (d : Nat) (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : atr.base = .local_ d c l) :
    AbstractEphemeralBroadcast.HonestSendTransitionOk
      (AbstractEphemeralBroadcast.proxy c.unseal_ pcall crypto
        (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st)
        n) atr ↔ (l = .interrupt ∧ d = leader st ∧ LeaderOkA st ∧
        (interpretSend st).isNone ∧ ∃ v pf oc, c.interrupt () =
          .send v pf oc) := by
  unfold AbstractEphemeralBroadcast.HonestSendTransitionOk
  rw [hb, proxy_leaderok]
  have hLa : AbstractEphemeralBroadcast.leader
      (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
          interpretNode st).extra.params
      (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
          interpretNode st).nodes.length =
      leader st := abstract_leader_interpret codec st
  simp only [AbstractEphemeralBroadcast.proxy_old]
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

theorem interpretSend_proof {P1 P2 P3 : Type} (st : State P1 P2 P3) :
    ((interpretSend st).isSome = true ∧
      (interpretSend st).get!.2.isSome = true) ↔
      st.extra.pp.send.isSome = true := by
  unfold interpretSend
  dsimp only
  by_cases h : st.extra.pp.send.isSome
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; simp [h]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    split <;> simp [h]

theorem interpretSend_none_pp {P1 P2 P3 : Type} (st : State P1 P2 P3)
    (h : (interpretSend st).isNone) : st.extra.pp.send = none := by
  cases hx : st.extra.pp.send with
  | none => rfl
  | some _ =>
    unfold interpretSend at h
    simp [hx] at h

theorem interpretSend_none_of {P1 P2 P3 : Type} (st : State P1 P2 P3)
    (h1 : st.extra.pp.send = none)
    (h2 : LeaderOkA st) : interpretSend st = none := by
  unfold interpretSend
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [h1])),
    ite_eq_right_of_eq_false _ _ (eq_false (fun h => h.1 h2))]

theorem abstract_nextBase_deadline {Private Message Nonce : Type}
    (pcall0 : Codec.Bytes Message →
        AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractEphemeralBroadcast.State Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce) :
    (AbstractEphemeralBroadcast.nextBase (pcall0 codec) crypto codec
      st tr).deadline =
      match tr.base with
      | .global _ => st.extra.deadline
      | .local_ dest ctx _ =>
        if dest < st.nodes.length ∧ st.nodes[dest]!.isSome then
          (AbstractEphemeralBroadcast.nextExtra (pcall0 codec) crypto codec
            (AbstractEphemeralBroadcast.proxy ctx.unseal_
              (pcall0 codec) crypto st st.nodes[dest]!.get!)
            (AbstractEphemeralBroadcast.summarize
              (AbstractEphemeralBroadcast.nextNodes (pcall0 codec) crypto codec
                  st tr) ctx.unseal_)
            tr).deadline
        else st.extra.deadline := by
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · simp only [AbstractEphemeralBroadcast.nextBase_old, hb]
  · simp only [AbstractEphemeralBroadcast.nextBase_old, hb]
    by_cases h1 : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · simp only [h1, not_true_eq_false, ↓reduceIte, and_self]
    · simp only [h1, not_false_eq_true, ↓reduceIte]

private theorem nextDeadline_eq_witness (D W : Option Time)
    (stable : Bool) (time delay : Time) (delivered' pstable ps : Bool)
    (dsend : Option ViewValue) (newsend : Bool) (hdl : delivered' = false)
    (P2 : dsend.isSome = true → D.isSome = true → ps = true →
      ∃ w, W = some w ∧ ((time ≤ w ∧ w ≤ D.get!) ∨ w = D.get!))
    (P3 : stable = true → newsend = true →
      AbstractEphemeralBroadcast.ValidAcquireDeadline W time delay)
    (P4 : dsend.isNone = true → ¬ newsend = true → W = none)
    (P5 : ∀ w, W = some w →
      AbstractEphemeralBroadcast.ValidAcquireDeadline W time delay ∧
      ¬ (D.isSome = true ∧ D.get! < w)) :
    W = AbstractEphemeralBroadcast.nextDeadline D W stable time delay delivered'
      pstable ps dsend newsend := by
  subst hdl
  unfold AbstractEphemeralBroadcast.nextDeadline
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
    split_ifs <;> first | rfl | (exfalso; tauto)
  · obtain ⟨hv, hlt⟩ := P5 w rfl
    split_ifs with b2 b3 b4 b5 b6 b7
    all_goals first
      | rfl
      | exact absurd b7 hlt
      | (cases P4 b5.1 b5.2)
      | (obtain ⟨_, hw, hor⟩ := P2 b2.1 b2.2.1 b2.2.2
         cases hw
         rcases hor with h | h
         · exact absurd ⟨rfl, h⟩ b3
         · rw [h])

theorem interpretDeadline_some_nr {P1 P2 P3 : Type} (delay : Time)
    (ex : ExtraState P1 P2 P3) (nodes : List (Option Node)) (w : Time)
    (h : interpretDeadline delay ex nodes = some w) : ¬ SomeRetired nodes := by
  intro hsr
  have : interpretDeadline delay ex nodes = none := by
    unfold interpretDeadline; simp only [hsr, ↓reduceIte]; split_ifs <;> rfl
  rw [this] at h; cases h

theorem nextExtra_local_pp_retiring_le {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (q : Query)
    (nodes' : List (Option Node)) (d : Nat)
    (c : EphemeralBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hne : d ≠ leader st) (hrs : RetiringStep st tr) :
    let ex' := (nextExtra crypto codec ctx0 pcall st tr (some q) nodes').pp
    ex'.deadline.isSome → st.extra.pp.deadline.isSome →
      ex'.deadline.get! ≤ st.extra.pp.deadline.get! := by
  intro ex'
  have hex : ex' = _ := congrArg JoinProgram3.X3.pp
    (nextExtra_local pcall crypto codec ctx0 st tr q nodes' d c l h hd)
  clear_value ex'
  subst hex
  dsimp only
  have hni : ¬ AbstractPreprepare.InterruptTransitionOk (leader st)
      (decide (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome))
        st.extra.pp
      (transition1 crypto codec tr ctx0 (some q)) := fun hh =>
    hne ((interruptTransitionOk_local_iff crypto codec ctx0 tr q d c l _ _ _
        h).mp hh).2.2.1
  have hnl : ¬ (AbstractPreprepare.Retiring st.time
      (transition1 crypto codec tr ctx0 (some q)) ∧
      d = leader st) := fun hh => hne hh.2
  have hr1 : AbstractPreprepare.Retiring st.time
      (transition1 crypto codec tr ctx0 (some q)) :=
    (transition1_retiring crypto codec tr ctx0 q d c l st h).2 hrs
  unfold AbstractPreprepare.nextExtra
  simp only [decide_eq_false hni, decide_eq_false hnl, decide_eq_true hr1,
    Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
  intro h1 h2
  split_ifs at h1 ⊢ <;> simp_all

theorem reachable_nextExtra_deadline_retiring {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
    (hbcs : BroadcastContextStep codec st tr) (h3 : Sane st)
    (h4 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome
      | .global _ => False)
    (h5 : match tr.base with
      | .local_ _ ctx l =>
        ctx.retire () = true ∧
            (match l with | .timeout t => t ≤ st.time | _ => True)
      | .global _ => True)
    (h8 :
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
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy) :

    let pcall := applyCodec pcall0 codec
    let spec1 :=
        AbstractPreprepare.spec (Private := P1) (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
    let st' := next pcall crypto codec ctx0 st tr qy

    let refn := @interpretNode M1 M2 M3 P1 P2 P3
    let refst := @interpretExtraState M1 M2 M3 P1 P2 P3
    let reftr := interpretTransition (Nonce := Nonce) pcall0 cparams
    let ast := ProofBuilder.semiInterpretStateExtra codec refst refn st
    let atr : AbstractEphemeralBroadcast.Transition (Private P1 P2 P3) Nonce :=
      { base := tr.base, abs := reftr crypto codec st tr qy }

    let avv := interpretPrivateCall pcall0

    (interpretExtraState codec st').deadline =
      (AbstractEphemeralBroadcast.nextBase (avv codec) crypto codec ast
          atr).deadline := by
  intro pcall spec1 spec2 spec3 ctx0 st' refn refst reftr ast atr avv
  show interpretDeadline st'.delay st'.extra st'.nodes = _
  rw [abstract_nextBase_deadline]
  have hatr : atr.base = tr.base := rfl
  have hW :
      atr.abs.deadline = interpretDeadline st'.delay st'.extra st'.nodes := rfl
  rw [hatr]
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at h4; exact h4.elim
  rw [hb] at h4 h5
  have hd := h4
  have hvalid := interpretNodes_valid codec st d
  have hd' : d < ast.nodes.length ∧ ast.nodes[d]!.isSome := hvalid.mpr hd
  dsimp only
  simp only [hd', and_self, ↓reduceIte]
  unfold AbstractEphemeralBroadcast.nextExtra
  rw [hatr, hb]
  dsimp only
  set sp := AbstractEphemeralBroadcast.proxy c.unseal_ (avv codec) crypto ast
    ast.nodes[d]!.get!
    with hsp
  have hLsp : AbstractEphemeralBroadcast.leader sp.extra.params sp.size =
      leader st := abstract_leader_interpret codec st
  have hRet : AbstractEphemeralBroadcast.Retiring sp.time atr := by
    unfold AbstractEphemeralBroadcast.Retiring; rw [hatr, hb]; exact h5
  simp only [hRet, ↓reduceIte]
  have hspD :
      sp.extra.deadline = interpretDeadline st.delay st.extra st.nodes := rfl
  have hspT : sp.time = st.time := rfl
  have hspY : sp.delay = st.delay := rfl
  rw [hspD, hspT, hspY, hW]
  obtain ⟨q, hq, -, -, -⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h8 hb hd
  subst hq
  have hqs := queryValidity_some crypto codec _ st tr.base (some q) h8
  have SD := sends_durable_core pcall crypto codec ctx0 st tr (some q) hqs
  have hrs : RetiringStep st tr := by unfold RetiringStep; rw [hb]; exact h5
  have hinv' : Invar crypto codec st' :=
    reachable_invar_next pcall0 crypto cparams codec st tr _ h3 hbcs h8
  obtain ⟨hN, hE, hDy⟩ :=
      next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr (some q) :=
      hN
  replace hDy : st'.delay = st.delay := hDy
  obtain ⟨hTm, -⟩ :=
      next_local_time pcall crypto codec ctx0 st tr (some q) d c l hb
  replace hTm : st'.time = st.time := hTm
  have hVp := (nextExtra_local_vote pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd) hrs
  have hVc := (nextExtra_local_vote_c pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd) hrs
  obtain ⟨x1, -⟩ := nextExtra_local_pp_send pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
  have hle := nextExtra_local_pp_retiring_le pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
  rw [← hE] at hVp hVc x1 hle
  obtain ⟨-, -, -, hlen, hL⟩ :=
      leader_next pcall crypto codec ctx0 st tr (some q)
  replace hlen : st'.nodes.length = st.nodes.length := hlen
  replace hL : leader st' = leader st := hL
  have hlv' : (leader st' < st'.nodes.length ∧ st'.nodes[leader st']!.isSome) ↔
      (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome) := by
    rw [hL, hlen, hN, nextNodes_isSome]
  have hpd := h3.pDeadline
  have hppd' := hinv'.ppDeadline
  have hpd' := hinv'.pDeadline
  have hcdl := h3.cDeadline
  have hcdl' := hinv'.cDeadline
  unfold InterpretContextOkDeadline at hcdl'
  have hUC : ((computeCommitSend st.nodes).isSome ∧
      UnanimousCommit st.nodes (computeCommitSend st.nodes).get!) →
      ((computeCommitSend st'.nodes).isSome ∧
      UnanimousCommit st'.nodes (computeCommitSend st'.nodes).get!) :=
    unanimousCommit_next pcall crypto codec ctx0 st tr (some q) h3 hqs
  have hUP : ((computePrepareSend st.nodes).isSome ∧
      UnanimousPrepare st.nodes (computePrepareSend st.nodes).get!) →
      ((computePrepareSend st'.nodes).isSome ∧
      UnanimousPrepare st'.nodes (computePrepareSend st'.nodes).get!) :=
    unanimousPrepare_next pcall crypto codec ctx0 st tr (some q) h3 hqs
  cases hLw : interpretDeadline st'.delay st'.extra st'.nodes with
  | none => split_ifs <;> rfl
  | some w =>
  have hnr' : ¬ SomeRetired st'.nodes := interpretDeadline_some_nr _ _ _ _ hLw
  have hnr : ¬ SomeRetired st.nodes := fun h => hnr' (SD.2.2.2.2.2.2.1 h)
  obtain ⟨-, hlvw, hcases⟩ := interpretDeadline_some_cases _ _ _ _ hLw
  have hlv : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome :=
      hlv'.mp hlvw
  obtain ⟨-, nA, -, -, -⟩ := noneRetired_facts st hnr
  have hla : LeaderOkA st := nA.2 hlv
  have hdl : d ≠ leader st := by
    intro hdl
    obtain ⟨hdr, -, -, -⟩ :=
      nextNodes_dest_retired pcall crypto codec ctx0 st tr q d c l hb hd
    obtain ⟨-, hpp2, hp', hc'⟩ := hdr hrs
    have hnRd : ¬ RetiredAt
        (nextNodes crypto codec ctx0 pcall st tr (some q))[d]!.get! := by
      rw [← hN]; exact fun h => hnr' ⟨d, by rw [hlen]; exact hd.1,
        by rw [hN, nextNodes_isSome]; exact hd.2, h⟩
    have hpn : st.nodes[d]!.get!.p.send = none := by
      cases hx : st.nodes[d]!.get!.p.send with
      | none => rfl
      | some _ =>
        exfalso; apply hnRd; unfold RetiredAt; right; left
        rw [hp']; show (_ || st.nodes[d]!.get!.p.send.isSome) =
                   true; rw [hx]; simp
    have hcn : st.nodes[d]!.get!.c.send = none := by
      cases hx : st.nodes[d]!.get!.c.send with
      | none => rfl
      | some _ =>
        exfalso; apply hnRd; unfold RetiredAt; right; right
        rw [hc']; show (_ || st.nodes[d]!.get!.c.send.isSome) =
                   true; rw [hx]; simp
    have hpp0 : st'.extra.pp.deadline = none := (x1
          ⟨(transition1_retiring crypto codec tr ctx0 q d c l st hb).2 hrs,
          hdl⟩).2
    have hc0 : st'.extra.c.deadline = none := by
      cases hx : st'.extra.c.deadline with
      | none => rfl
      | some _ =>
        have e := hVc (by rw [hx]; rfl)
        obtain ⟨-, -, -, -, hU⟩ := hcdl (by rw [← e, hx]; rfl)
        have := (hU d hd).1
        rw [hcn] at this; cases this
    have hp0 : st'.extra.p.deadline = none := by
      cases hx : st'.extra.p.deadline with
      | none => rfl
      | some _ =>
        have e := hVp (by rw [hx]; rfl)
        obtain ⟨-, -, -, -, hU⟩ := hpd (by rw [← e, hx]; rfl)
        have := (hU d hd).1
        rw [hpn] at this; cases this
    rw [interpretDeadline_none _ _ _ (Or.inr (Or.inr ⟨hc0, hp0, hpp0⟩))] at hLw
    cases hLw
  refine (ite_eq_left ⟨fun h => by
    rw [hLsp] at h; simp only [Bool.and_eq_true, decide_eq_true_eq]
                  at h; exact hdl h.2, rfl, ?_⟩).symm
  rw [hTm, hDy] at hppd' hpd' hcdl'
  rcases hDc : interpretDeadline st.delay st.extra st.nodes with _ | D
  ·
    rw [ite_eq_right (by simp)]
    unfold AbstractEphemeralBroadcast.ValidAcquireDeadline
    simp only [Option.isSome_some, Option.get!_some, true_and]
    unfold Time at *
    rcases hcases with hc | ⟨-, -, p, hp, rfl⟩ | ⟨-, -, -, -, pp, hpp, rfl⟩
    · obtain ⟨t1, t2, -⟩ := hcdl' (by rw [hc]; rfl)
      rw [hc, Option.get!_some] at t1 t2
      constructor <;> omega
    · obtain ⟨t1, t2, -⟩ := hpd' (by rw [hp]; rfl)
      rw [hp, Option.get!_some] at t1 t2
      constructor <;> omega
    · obtain ⟨t1, t2, -⟩ := hppd' (by rw [hpp]; rfl)
      rw [hpp, Option.get!_some] at t1 t2
      constructor <;> omega
  · rw [ite_eq_left (Option.isSome_some), Option.get!_some, Option.get!_some]
    obtain ⟨hnacd, hlvD, hcasesD⟩ := interpretDeadline_some_cases _ _ _ _ hDc
    have hc0 : st'.extra.c.deadline = none → st.extra.c.deadline = none →
        ¬ ((computeCommitSend st'.nodes).isSome ∧
          UnanimousCommit st'.nodes (computeCommitSend st'.nodes).get!) →
        ¬ ((computeCommitSend st.nodes).isSome ∧
          UnanimousCommit st.nodes (computeCommitSend st.nodes).get!) :=
      fun _ _ hn h => hn (hUC h)
    have hcn : ¬ ((computeCommitSend st'.nodes).isSome ∧
        UnanimousCommit st'.nodes (computeCommitSend st'.nodes).get!) →
        st.extra.c.deadline = none := by
      intro hn
      cases hx : st.extra.c.deadline with
      | none => rfl
      | some _ =>
        obtain ⟨-, -, -, h1', h2'⟩ := hcdl (by rw [hx]; rfl)
        exact absurd (hUC ⟨h1', h2'⟩) hn
    have hpn : ¬ ((computePrepareSend st'.nodes).isSome ∧
        UnanimousPrepare st'.nodes (computePrepareSend st'.nodes).get!) →
        st.extra.p.deadline = none := by
      intro hn
      cases hx : st.extra.p.deadline with
      | none => rfl
      | some _ =>
        obtain ⟨-, -, -, h1', h2'⟩ := hpd (by rw [hx]; rfl)
        exact absurd (hUP ⟨h1', h2'⟩) hn
    rcases
        hcases with hc
                     | ⟨-, hncU', p, hp, rfl⟩ | ⟨-, hncU', -, hnpU', pp, hpp, rfl⟩
    · left
      have e := hVc (by rw [hc]; rfl)
      rw [hc] at e
      rw [← hDc, interpretDeadline_of_c _ _ _ _ hnacd hnr hlvD e.symm]
    · left
      have e := hVp (by rw [hp]; rfl)
      rw [hp] at e
      rw [← hDc, interpretDeadline_of_p _ _ _ _ hnacd hnr hlvD (hcn hncU')
        (fun h => hncU' (hUC h)) e.symm, hDy]
    · right
      rcases hcasesD with hc | ⟨-, -, p, hp, -⟩ | ⟨-, -, -, -, P, hP, hD⟩
      · exact absurd hc (by rw [hcn hncU']; simp)
      · exact absurd hp (by rw [hpn hnpU']; simp)
      · have t := hle hdl hrs (by rw [hpp]; rfl) (by rw [hP]; rfl)
        rw [hpp, hP, Option.get!_some, Option.get!_some] at t
        obtain ⟨t1, -⟩ := hppd' (by rw [hpp]; rfl)
        rw [hpp, Option.get!_some] at t1
        subst hD
        unfold Time at *
        constructor <;> omega

theorem reachable_nextExtra_deadline {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
 (hok : Sane st) (hbcs : BroadcastContextStep codec st tr) (h2 :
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
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy) :

    let pcall := applyCodec pcall0 codec
    let spec1 :=
        AbstractPreprepare.spec (Private := P1) (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
    let st' := next pcall crypto codec ctx0 st tr qy

    let refn := @interpretNode M1 M2 M3 P1 P2 P3
    let refst := @interpretExtraState M1 M2 M3 P1 P2 P3
    let reftr := interpretTransition (Nonce := Nonce) pcall0 cparams
    let ast := ProofBuilder.semiInterpretStateExtra codec refst refn st
    let atr : AbstractEphemeralBroadcast.Transition (Private P1 P2 P3) Nonce :=
      { base := tr.base, abs := reftr crypto codec st tr qy }

    let avv := interpretPrivateCall pcall0

    (interpretExtraState codec st').pstable =
      (AbstractEphemeralBroadcast.nextBase (avv codec) crypto codec
          ast atr).pstable
    →
    (interpretExtraState codec st').deadline =
      (AbstractEphemeralBroadcast.nextBase (avv codec) crypto codec ast
          atr).deadline := by
  have hlatch : LatchStep st tr := hbcs.1
  intro pcall spec1 spec2 spec3 ctx0 st' refn refst reftr ast atr avv hps
  by_cases hRS : ∃ d c l, tr.base = .local_ d c l ∧
      (d < st.nodes.length ∧ st.nodes[d]!.isSome) ∧ RetiringStep st tr
  · obtain ⟨d, c, l, hb, hd, hrs⟩ := hRS
    exact reachable_nextExtra_deadline_retiring pcall0 crypto cparams codec st
      tr qy hbcs hok (by rw [hb]; exact hd)
      (by rw [hb]; unfold RetiringStep at hrs; rw [hb] at hrs; exact hrs) h2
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
    unfold AbstractEphemeralBroadcast.nextExtra
    rw [hatr, hb]
    dsimp only
    set sp := AbstractEphemeralBroadcast.proxy c.unseal_ (avv codec) crypto ast
      ast.nodes[d]!.get!
      with hsp
    have hlokA : sp.leaderok = decide (LeaderOkA st) :=
      proxy_leaderok c.unseal_ (avv codec) crypto codec st _
    have hhon :=
      honest_send_iff (avv codec) crypto codec st ast.nodes[d]!.get! atr d c l
      (by rw [hatr, hb])
    have hpst : decide (AbstractEphemeralBroadcast.NextProtocolStable sp atr) =
        decide (InterpretProtocolStable st') := by
      have := hps
      rw [abstract_nextBase_pstable, hatr, hb] at this
      dsimp only at this
      simp only [hd', and_self, ↓reduceIte] at this
      exact this.symm
    have hdel : (AbstractEphemeralBroadcast.summarize
        (AbstractEphemeralBroadcast.nextNodes (avv codec) crypto codec ast atr)
          c.unseal_).delivered =
        decide (AllCommitDelivered st'.nodes) := by
      show decide (AbstractEphemeralBroadcast.AllDelivered _) = _
      exact decide_congr_iff
        (allCommitDelivered_next pcall0 crypto cparams codec st tr qy
            hok hbcs h2).symm
    rw [hpst, hdel]
    have h8 : AbstractEphemeralBroadcast.ValidContextExtra ast.extra c.unseal_ ∧
        AbstractEphemeralBroadcast.ValidContextNodes ast.nodes c.unseal_ := by
      exact broadcastContextStep_local hbcs hb hd
    have hnrs : ¬ RetiringStep st tr := fun hr => hRS ⟨d, c, l, hb, hd, hr⟩
    have hnret : ¬ AbstractEphemeralBroadcast.Retiring sp.time atr := by
      intro h; apply hnrs
      unfold RetiringStep; rw [hb]
      unfold AbstractEphemeralBroadcast.Retiring
          at h; rw [hatr, hb] at h; exact h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnret)]
    obtain ⟨q, hq, hq1, hq2, hq3⟩ :=
        queryOk_dest pcall0 crypto cparams codec st tr qy d c l h2 hb hd
    subst hq
    have hqs := queryValidity_some crypto codec _ st tr.base (some q) h2
    have SD := sends_durable_core pcall crypto codec ctx0 st tr (some q) hqs
    have F' := nextNodes_node_facts pcall crypto codec ctx0 st tr (some q) hqs
    have hnr1 : ¬ AbstractPreprepare.Retiring st.time
        (transition1 crypto codec tr ctx0 (some q)) := fun h =>
        hnrs ((transition1_retiring crypto codec tr ctx0 q d c l st hb).1 h)
    have hnr2 : ¬ AbstractEphemeralVote.Retiring st.time
        (transition2 crypto codec tr ctx0 (some q)) := fun h =>
        hnrs ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h)
    have hnr3 : ¬ AbstractEphemeralVote.Retiring st.time
        (transition3 crypto codec tr ctx0 (some q)) := fun h =>
        hnrs ((transition3_retiring crypto codec tr ctx0 q d c l st hb).1 h)
    generalize hDS : (if sp.leaderok = true then
        if sp.extra.send.isSome = true ∧ sp.extra.send.get!.2.isSome = true then
          some sp.extra.send.get!.1 else none
      else none) = dsend
    have hsps : sp.extra.send = interpretSend st := rfl
    have hISp := interpretSend_proof st
    have hDS1 : dsend.isSome → LeaderOkA st ∧ st.extra.pp.send.isSome := by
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
    have hDS2 : LeaderOkA st → st.extra.pp.send.isSome → dsend.isSome := by
      intro hl hpp
      rw [← hDS, hlokA, hsps, ite_eq_left_of_eq_true _ _
        (eq_true (decide_eq_true hl)),
        ite_eq_left_of_eq_true _ _ (eq_true (hISp.mpr hpp))]
      rfl
    generalize hNS :
        (if AbstractEphemeralBroadcast.HonestSendTransitionOk sp atr then
        match c.interrupt () with
        | .send val proof _ => some (val, proof)
        | _ => none
      else none).isSome = newsend
    have hNS' : newsend = true ↔
        AbstractEphemeralBroadcast.HonestSendTransitionOk sp atr := by
      rw [← hNS]
      by_cases hh : AbstractEphemeralBroadcast.HonestSendTransitionOk sp atr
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
      reachable_invar_next pcall0 crypto cparams codec st tr _ hok hbcs h2
    obtain ⟨hvpp, hvp⟩ :=
      concrete_validContext pcall0 crypto cparams codec st tr q
      (EnumeratedNetwork.transitionEvent crypto tr.base) (by rw [hb]; trivial)
        (by rw [hb]; exact h8)
    simp only [hb] at hvpp hvp
    have hcs :=
      vote_contextStepOk_local pcall0 crypto cparams codec st tr q d c l
      hlatch h2 hb
    have hcs2 := hcs.1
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
      (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd hnr2
    have hEc := nextExtra_local_c pcall crypto codec ctx0 st tr q
      (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd hnr3
    have hEpp := nextExtra_local_pp pcall crypto codec ctx0 st tr q
      (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
        (fun h => hnr1 h.1)
    rw [← hE, ← hN] at hEp hEc hEpp
    obtain ⟨-, -, -, hlen, hL⟩ :=
        leader_next pcall crypto codec ctx0 st tr (some q)
    replace hlen : st'.nodes.length = st.nodes.length := hlen
    replace hL : leader st' = leader st := hL
    have hlv' :
        (leader st' < st'.nodes.length ∧ st'.nodes[leader st']!.isSome) ↔
        (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome) := by
      rw [hL, hlen, hN, nextNodes_isSome]
    have hcv := congrArg (fun e => e.c) hEx
    have hpv := congrArg (fun e => e.p) hEx
    have hppD := congrArg (fun e => e.pp.deadline) hEx
    have hppS := congrArg (fun e => e.pp.send) hEx
    dsimp only at hcv hpv hppD hppS
    rw [← hN] at hcv hpv hppD
    obtain ⟨hni, hv1, hv2, hps5, hps6, -, hppd, hsm, hpd, hapd, happd⟩ := id hok
    obtain ⟨hni', -, -, hps5', hps6', -, hppd', -, hpd', hapd',
        happd'⟩ := id hinv'
    have hcdl := hok.cDeadline
    have hcdl' := hinv'.cDeadline
    by_cases hsr' : SomeRetired st'.nodes
    · have hsr : SomeRetired st.nodes := ((SD.2.2.2.2.2.2.2 hnrs).1 hsr')
      have hD0 : interpretDeadline st.delay st.extra st.nodes = none := by
        unfold interpretDeadline; simp only [hsr, ↓reduceIte]; split_ifs <;> rfl
      have hW0 : interpretDeadline st'.delay st'.extra st'.nodes = none := by
        unfold interpretDeadline; simp only [hsr', ↓reduceIte]; split_ifs <;>
            rfl
      rw [hW0, hD0]
      have hnh :
          ¬ AbstractEphemeralBroadcast.HonestSendTransitionOk sp atr := by
        intro hh
        obtain ⟨-, -, hla, hISn, -⟩ := hhon.mp hh
        rcases retired_proposed st hok hsr with h | h
        · have : (interpretSend st).isSome := by unfold interpretSend; simp [h]
          rw [Option.isNone_iff_eq_none] at hISn; rw [hISn] at this; cases this
        · exact h hla
      by_cases b1 : decide (AllCommitDelivered st'.nodes) = true
      · unfold AbstractEphemeralBroadcast.nextDeadline
        rw [ite_eq_left_of_eq_true _ _ (eq_true b1)]
      exact nextDeadline_eq_witness _ _ _ _ _ _ _ _ _ _
        (Bool.eq_false_iff.mpr b1)
        (fun _ hD _ => by simp at hD) (fun _ hn => absurd (hNS'.mp hn) hnh)
          (fun _ _ => rfl)
        (fun w hw => by cases hw)
    have hsr : ¬ SomeRetired st.nodes := fun h => hsr' (SD.2.2.2.2.2.2.1 h)
    obtain ⟨nC, nA, nPP, nP, nR⟩ := noneRetired_facts st hsr
    obtain ⟨nC', nA', nPP', nP', nR'⟩ := noneRetired_facts st' hsr'
    have hlok : sp.leaderok =
        decide (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome) := by
      rw [hlokA, Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; exact nA
    have hIPSl : InterpretProtocolStable st' →
        InterpretProtocolStableLive st' := fun h => h.resolve_left hsr'
    have hcle : st'.extra.c.deadline.isSome → st.extra.c.deadline.isSome →
        ((computeCommitSend st.nodes).isSome ∧
          UnanimousCommit st.nodes (computeCommitSend st.nodes).get!) →
        st'.extra.c.deadline.get! ≤ st.extra.c.deadline.get! := by
      intro hok h2 hU
      rw [hcv] at hok ⊢
      exact vote_nextExtra_deadline_le _ _ _ _ _ _ _ _ _ _ _
        (decide_eq_false hnr3)
        (by rw [ite_eq_left_of_eq_true _ _ (eq_true hU)]; exact hU.1) h2 hok
    have hple : st'.extra.p.deadline.isSome → st.extra.p.deadline.isSome →
        ((computePrepareSend st.nodes).isSome ∧
          UnanimousPrepare st.nodes (computePrepareSend st.nodes).get!) →
        st'.extra.p.deadline.get! ≤ st.extra.p.deadline.get! := by
      intro hok h2 hU
      rw [hpv] at hok ⊢
      exact vote_nextExtra_deadline_le _ _ _ _ _ _ _ _ _ _ _
        (decide_eq_false hnr2)
        (by rw [ite_eq_left_of_eq_true _ _ (eq_true hU)]; exact hU.1) h2 hok
    have hpsome : st'.extra.p.pstable = true →
        ((computePrepareSend st'.nodes).isSome ∧
          UnanimousPrepare st'.nodes (computePrepareSend st'.nodes).get!) →
        ¬ AllPrepareDelivered st'.nodes →
        (((computePrepareSend st.nodes).isSome ∧
          UnanimousPrepare st.nodes (computePrepareSend st.nodes).get! ∧
          st.extra.p.deadline.isSome) ∨
         ¬ ((computePrepareSend st.nodes).isSome ∧
          UnanimousPrepare st.nodes (computePrepareSend st.nodes).get!)) →
        st'.extra.p.deadline.isSome := by
      intro hps hU' hnd hor
      rw [hpv] at hps ⊢
      refine vote_nextExtra_deadline_some _ _ _ _ _ _ _ _ _ _ _
        (decide_eq_false hnr2) hps
        (by rw [ite_eq_left_of_eq_true _ _ (eq_true hU')]; exact hU'.1)
          (decide_eq_false hnd) ?_
      rcases hor with ⟨a, b, e⟩ | h
      · left
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨a, b⟩)]
        exact ⟨a, e⟩
      · right
        rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
        rfl
    have hlvd :
        ProtocolDefinitions.leader st'.extra.pp.params.leader0 st'.nodes.length
        st'.extra.pp.params.view < st'.nodes.length ∧
        st'.nodes[ProtocolDefinitions.leader st'.extra.pp.params.leader0
          st'.nodes.length st'.extra.pp.params.view]!.isSome ↔
        (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome) := hlv'
    have hlvs :
        ProtocolDefinitions.leader st.extra.pp.params.leader0 st.nodes.length
        st.extra.pp.params.view < st.nodes.length ∧
        st.nodes[ProtocolDefinitions.leader st.extra.pp.params.leader0
          st.nodes.length st.extra.pp.params.view]!.isSome ↔
        (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome) := Iff.rfl
    have hcU'APD : ((computeCommitSend st'.nodes).isSome ∧
        UnanimousCommit st'.nodes (computeCommitSend st'.nodes).get!) →
        AllPrepareDelivered st'.nodes := fun hU =>
        nP'.1 (unanimousCommit_allPrepareDelivered st' hni' hU)
    have hpU'APPD : ((computePrepareSend st'.nodes).isSome ∧
        UnanimousPrepare st'.nodes (computePrepareSend st'.nodes).get!) →
        AllPreprepareDelivered st'.nodes := fun hU =>
        nPP'.1 (unanimousPrepare_allPreprepareDelivered st' hni' hU)
    have KB2 : st.extra.pp.send.isSome →
        (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome) →
        (interpretDeadline st.delay st.extra st.nodes).isSome →
          InterpretProtocolStable st' →
        ¬ AllCommitDelivered st'.nodes →
        ∃ w, interpretDeadline st.delay st'.extra st'.nodes = some w ∧
          ((st.time ≤ w ∧
            w ≤ (interpretDeadline st.delay st.extra st.nodes).get!) ∨
            w = (interpretDeadline st.delay st.extra st.nodes).get!) := by
      intro hpps hlv hDs hIPS' hnacd'
      replace hIPS' := hIPSl hIPS'
      obtain ⟨Dv, hDv⟩ := Option.isSome_iff_exists.mp hDs
      rw [hDv, Option.get!_some]
      have hlvd' := hlvd.mpr hlv
      have hncU' : st'.extra.c.deadline = none →
          ¬ ((computeCommitSend st'.nodes).isSome ∧
          UnanimousCommit st'.nodes (computeCommitSend st'.nodes).get!) := by
        intro hc0 hU
        have := hIPS'.2.2.2.2 ⟨hcU'APD hU, hnacd'⟩
        rw [hc0] at this; exact absurd this (by simp)
      have hnapd' : st'.extra.c.deadline = none →
          ¬ AllPrepareDelivered st'.nodes := by
        intro hc0 hA
        have := hIPS'.2.2.2.2 ⟨hA, hnacd'⟩
        rw [hc0] at this; exact absurd this (by simp)
      rcases (interpretDeadline_some_cases _ _ _ Dv hDv).2.2 with
        hc | ⟨hc0, hncU, pv, hp, hDp⟩ |
          ⟨hc0, hncU, hp0, hnpU, ppv, hpp, hDpp⟩
      ·
        obtain ⟨-, -, hAPD, hcU⟩ := hcdl (by rw [hc]; rfl)
        have hAPD' : AllPrepareDelivered st'.nodes := by
          rw [hN]; exact allPrepareDelivered_nextNodes pcall crypto codec
            ctx0 st tr (some q) (fun d' c' l' hb' _ => ⟨q, rfl, by
              rw [hb] at hb'; cases hb'; rw [← pNodeAt_local st tr d c l hb hd];
                          exact hcs2⟩)
            hnrs (nP.1 hAPD)
        have hc's := hIPS'.2.2.2.2 ⟨hAPD', hnacd'⟩
        obtain ⟨cv', hc'⟩ := Option.isSome_iff_exists.mp hc's
        refine ⟨cv', interpretDeadline_of_c _ _ _ _ hnacd' hsr' hlvd' hc', ?_⟩
        have hle := hcle hc's (by rw [hc]; rfl) hcU
        rw [hc', hc] at hle
        simp only [Option.get!_some] at hle
        rcases (hEc.2.1 hc's).2.2 with ⟨-, he⟩ | ⟨ht, -⟩
        · right; rw [hc', hc] at he; simpa using he
        · left; rw [hc'] at ht; exact ⟨by simpa using ht, hle⟩
      ·
        obtain ⟨htp, -, -, hpU⟩ := hpd (by rw [hp]; rfl)
        rw [hp] at htp
        simp only [Option.get!_some] at htp
        by_cases hc's : st'.extra.c.deadline.isSome
        · obtain ⟨cv', hc'⟩ := Option.isSome_iff_exists.mp hc's
          refine ⟨cv', interpretDeadline_of_c _ _ _ _ hnacd' hsr' hlvd'
              hc', Or.inl ?_⟩
          rcases (hEc.2.1 hc's).2.2 with ⟨h, -⟩ | ⟨ht, hb' | ⟨h, -⟩⟩
          · rw [hc0] at h; cases h
          · rw [hc'] at ht hb'
            simp only [Option.get!_some] at ht hb'
            rw [hDp]; unfold Time at *; omega
          · rw [hc0] at h; cases h
        · have hc0' : st'.extra.c.deadline = none :=
              Option.not_isSome_iff_eq_none.mp hc's
          have hpU' :=
              unanimousPrepare_next pcall crypto codec ctx0 st tr (some q)
              hok hqs hpU
          have hp's := hpsome hIPS'.2.1 hpU' (hnapd' hc0')
              (Or.inl ⟨hpU.1, hpU.2, by rw [hp]; rfl⟩)
          obtain ⟨pv', hp'⟩ := Option.isSome_iff_exists.mp hp's
          refine ⟨pv' + st.delay + st.delay + 1 + 1 + 1,
            interpretDeadline_of_p _ _ _ _ hnacd' hsr' hlvd' hc0'
              (hncU' hc0') hp', ?_⟩
          have hle := hple hp's (by rw [hp]; rfl) hpU
          rw [hp', hp] at hle
          simp only [Option.get!_some] at hle
          rcases (hEp.2.1 hp's).2.2 with ⟨-, he⟩ | ⟨ht, -⟩
          · right; rw [hp', hp]
                at he; simp only [Option.get!_some] at he; rw [he, hDp]
          · left; rw [hp'] at ht; simp only [Option.get!_some] at ht
            rw [hDp]; unfold Time at *; omega
      ·
        obtain ⟨htpp, hppt, hstab, hnappd⟩ := hppd (by rw [hpp]; rfl)
        rw [hpp] at htpp hppt
        simp only [Option.get!_some] at htpp hppt
        by_cases hc's : st'.extra.c.deadline.isSome
        · obtain ⟨cv', hc'⟩ := Option.isSome_iff_exists.mp hc's
          refine ⟨cv', interpretDeadline_of_c _ _ _ _ hnacd' hsr' hlvd'
              hc', Or.inl ?_⟩
          rcases (hEc.2.1 hc's).2.2 with ⟨h, -⟩ | ⟨ht, hb' | ⟨h, -⟩⟩
          · rw [hc0] at h; cases h
          · rw [hc'] at ht hb'
            simp only [Option.get!_some] at ht hb'
            rw [hDpp]; unfold Time at *; omega
          · rw [hc0] at h; cases h
        have hc0' : st'.extra.c.deadline = none :=
            Option.not_isSome_iff_eq_none.mp hc's
        by_cases hp's : st'.extra.p.deadline.isSome
        · obtain ⟨pv', hp'⟩ := Option.isSome_iff_exists.mp hp's
          refine ⟨pv' + st.delay + st.delay + 1 + 1 + 1,
            interpretDeadline_of_p _ _ _ _ hnacd' hsr' hlvd' hc0' (hncU' hc0')
              hp', Or.inl ?_⟩
          rcases (hEp.2.1 hp's).2.2 with ⟨h, -⟩ | ⟨ht, hb' | ⟨h, -⟩⟩
          · rw [hp0] at h; cases h
          · rw [hp'] at ht hb'
            simp only [Option.get!_some] at ht hb'
            rw [hDpp]; unfold Time at *; omega
          · rw [hp0] at h; cases h
        have hp0' : st'.extra.p.deadline = none :=
            Option.not_isSome_iff_eq_none.mp hp's
        have hnpU' : ¬ ((computePrepareSend st'.nodes).isSome ∧
            UnanimousPrepare st'.nodes (computePrepareSend st'.nodes).get!) :=
              fun hU' =>
          hp's (hpsome hIPS'.2.1 hU' (hnapd' hc0') (Or.inr hnpU))
        have hnito : ¬ AbstractPreprepare.InterruptTransitionOk (leader st)
            (decide (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome))
              st.extra.pp
            (transition1 crypto codec tr ctx0 (some q)) := fun h => by
          have :=
              ((interruptTransitionOk_local_iff crypto codec ctx0 tr q d c l _ _
              _ hb).mp h).2.2.2.1
          rw [Option.isNone_iff_eq_none] at this
          rw [this] at hpps; cases hpps
        have hnappd' : ¬ AllPreprepareDelivered st'.nodes := fun hA =>
          hnpU' (allPreprepareDelivered_unanimous crypto codec st' hinv'
            hIPS'.2.2.2.1 hA (hlv'.mpr hlv))
        have hpp' : st'.extra.pp.deadline = some ppv := by
          rw [hppD, decide_eq_false hnito, decide_eq_false hnappd']
          rw [preprepare_nextExtra_deadline_keep _ _ _ _ _ _ _ _ _
            (decide_eq_false hnr1) (decide_eq_false (fun h => hnr1 h.1)) hstab
              rfl (by rw [hpp]; rfl), hpp]
        refine ⟨ppv + st.delay + st.delay + st.delay + st.delay + 1 +
          1 + 1 + 1 + 1 + 1,
          interpretDeadline_of_pp _ _ _ _ hnacd' hsr' hlvd' hc0' (hncU' hc0')
            hp0' hnpU' hpp',
          Or.inr hDpp.symm⟩
    have KB3 : st.stable = true →
        AbstractEphemeralBroadcast.HonestSendTransitionOk sp atr →
        ¬ AllCommitDelivered st'.nodes →
        AbstractEphemeralBroadcast.ValidAcquireDeadline
          (interpretDeadline st.delay st'.extra st'.nodes)
            st.time st.delay := by
      intro hst hh hnacd'
      obtain ⟨hl, hdl, hlv, hISn, v, pf, oc, hci⟩ := hhon.mp hh
      subst hl
      have hpp0 : st.extra.pp.send = none := interpretSend_none_pp st hISn
      have hps0 : ¬ (computePrepareSend st.nodes).isSome := fun h => by
        have := prepare_send_pp_send crypto codec st hok
            ((leaderOkC_iff_a st hok).2 hlv) h
        rw [hpp0] at this; cases this
      have o4 := (hni d hd).ppRecvSend
      have o6 := (hni d hd).pRecvQuorum
      have hppr : st.nodes[d]!.get!.pp.recv = none := by
        cases hx : st.nodes[d]!.get!.pp.recv with
        | none => rfl
        | some _ =>
          have := o4 ⟨by rw [hx]; rfl, (leaderOkC_iff_a st hok).2 hlv⟩
          rw [hpp0] at this; cases this
      have hpr : st.nodes[d]!.get!.p.recv = none := by
        cases hx : st.nodes[d]!.get!.p.recv with
        | none => rfl
        | some _ => exact absurd (o6 (by rw [hx]; rfl)).1 hps0
      have hnode' : st'.nodes[d]!.get!.pp.recv = none ∧
          st'.nodes[d]!.get!.p.recv = none := by
        rw [hN, nextNodes_local pcall crypto codec ctx0 st tr
            (some q) d c _ hb hd]
        simp only [getElem!_set_same _ _ _ hd.1, Option.get!_some]
        constructor
        · rcases preprepare_nextNodeLocal_cases crypto codec pcall.pp
              st.extra.pp _ _ _ (transition1 crypto codec tr ctx0 (some q))
                st.nodes[d]!.get!.pp hnr1 with
            hk | ⟨-, d1, ctx1, l1, msg, sigs, hb1, he1, -, -⟩
          · rw [hk, hppr]
          · exfalso
            rw [transition1_local crypto codec tr ctx0 q d c _ hb] at he1
            simp [AbstractProtocol3.lockstep1, EnumeratedNetwork.transitionEvent] at he1
        · rcases vote_nextNodeLocal_recv_cases_ok pcall.p crypto
              (AbstractProtocol3.codec2 codec)
              (computePrepareSend st.nodes) st.extra.p st.nodes.length st.time
              (transition2 crypto codec tr ctx0 (some q))
                st.nodes[d]!.get!.p hnr2 with h
                                      | ⟨-, d', ctx', cr, src, lmsg, ps, hb2, -⟩
          · rw [h, hpr]
          · exfalso
            rw [transition2_local crypto codec tr ctx0 q d c _ hb] at hb2
            simp [AbstractProtocol3.lockstep2] at hb2
      have hd' : d < st'.nodes.length ∧ st'.nodes[d]!.isSome := by
        rw [hlen, hN, nextNodes_isSome]; exact hd
      have hnapd' : ¬ AllPrepareDelivered st'.nodes := fun h => by
        have := h d hd'; rw [hnode'.2] at this; cases this
      have hnappd' : ¬ AllPreprepareDelivered st'.nodes := fun h => by
        have := h d hd'; rw [hnode'.1] at this; cases this
      have hc0' : st'.extra.c.deadline = none := by
        cases hx : st'.extra.c.deadline with
        | none => rfl
        | some _ => exact absurd (nP'.1 (hcdl' (by rw [hx]; rfl)).2.2.1) hnapd'
      have hp0' : st'.extra.p.deadline = none := by
        cases hx : st'.extra.p.deadline with
        | none => rfl
        | some _ => exact absurd (nPP'.1 (hpd' (by rw [hx]; rfl)).2.2.1) hnappd'
      have hito : AbstractPreprepare.InterruptTransitionOk (leader st)
          (decide (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome))
            st.extra.pp
          (transition1 crypto codec tr ctx0 (some q)) :=
        (interruptTransitionOk_local_iff crypto codec ctx0 tr q d c
          _ _ _ _ hb).mpr ⟨rfl, decide_eq_true (nA.1 hlv),
              hdl, by rw [hpp0]; rfl, v, pf, oc, hci⟩
      have hpp' : st'.extra.pp.deadline = some (st.time + st.delay) := by
        rw [hppD, decide_eq_true hito, decide_eq_false hnappd']
        exact preprepare_nextExtra_deadline_new _ _ _ _ _ _ _ _ _
          (decide_eq_false (fun h => hnr1 h.1)) v pf oc hst rfl
          (preprepareInterrupt_local crypto codec ctx0 tr q d c hb v pf oc hci)
      rw [interpretDeadline_of_pp _ _ _ _ hnacd' hsr' (hlvd.mpr (nA.1 hlv)) hc0'
        (fun hU => hnapd' (hcU'APD hU)) hp0'
          (fun hU => hnappd' (hpU'APPD hU)) hpp']
      unfold AbstractEphemeralBroadcast.ValidAcquireDeadline
      simp only [Option.isSome_some, Option.get!_some, true_and]
      unfold Time at *
      constructor <;> omega
    have KB4 : dsend.isNone →
        ¬ AbstractEphemeralBroadcast.HonestSendTransitionOk sp atr →
        interpretDeadline st.delay st'.extra st'.nodes = none := by
      intro hdn hnh
      by_cases hlv : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome
      swap
      · exact interpretDeadline_none _ _ _
            (Or.inr (Or.inl (fun h => hlv (hlvd.mp h))))
      have hpp0 : st.extra.pp.send = none := by
        cases hx : st.extra.pp.send with
        | none => rfl
        | some _ =>
          have := hDS2 (nA.2 hlv) (by rw [hx]; rfl)
          rw [Option.isNone_iff_eq_none] at hdn
          rw [hdn] at this; cases this
      have hnito : ¬ AbstractPreprepare.InterruptTransitionOk (leader st)
          (decide (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome))
            st.extra.pp
          (transition1 crypto codec tr ctx0 (some q)) := fun h => by
        obtain ⟨hl, -, hdl, -, v, pf, oc, hci⟩ :=
          (interruptTransitionOk_local_iff crypto codec ctx0 tr q d c
              l _ _ _ hb).mp h
        exact hnh (hhon.mpr ⟨hl, hdl, nA.2 hlv, by rw [interpretSend_none_of st
                                                    hpp0 (nA.2 hlv)]; rfl,
          v, pf, oc, hci⟩)
      have hpp0' : st'.extra.pp.send = none := by
        rw [hppS, decide_eq_false hnito, preprepare_nextExtra_send_keep _
          _ _ _ _ _ _ _ _ (decide_eq_false (fun h => hnr1 h.1)), hpp0]
      have hIS' : interpretSend st' = none :=
          interpretSend_none_of st' hpp0' (nA'.2 (hlv'.mpr hlv))
      obtain ⟨hcp, hpi⟩ := sends_causal crypto codec st' hinv'
      have hps' : ¬ (computePrepareSend st'.nodes).isSome := fun h => by
        have := hpi h; rw [hIS'] at this; cases this
      have hcs' : ¬ (computeCommitSend st'.nodes).isSome :=
          fun h => hps' (hcp h)
      refine interpretDeadline_none _ _ _ (Or.inr (Or.inr ⟨?_, ?_, ?_⟩))
      · cases hx : st'.extra.c.deadline with
        | none => rfl
        | some _ => exact absurd (hcdl' (by rw [hx]; rfl)).2.2.2.1 hcs'
      · cases hx : st'.extra.p.deadline with
        | none => rfl
        | some _ => exact absurd (hpd' (by rw [hx]; rfl)).2.2.2.1 hps'
      · exact Option.isNone_iff_eq_none.mp
          (hps6'
              ⟨by rw [hpp0']; rfl, by
                   rw [hL]; rw [hlen, hN, nextNodes_isSome]; exact hlv⟩)
    have KB5 : ∀ w, interpretDeadline st.delay st'.extra st'.nodes = some w →
        AbstractEphemeralBroadcast.ValidAcquireDeadline
          (interpretDeadline st.delay st'.extra st'.nodes) st.time st.delay ∧
        ¬ ((interpretDeadline st.delay st.extra st.nodes).isSome ∧
          (interpretDeadline st.delay st.extra st.nodes).get! < w) := by
      intro w hw
      obtain ⟨-, hlvw, hcases⟩ := interpretDeadline_some_cases _ _ _ w hw
      have hlv : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome :=
          hlvd.mp hlvw
      rw [hw]
      unfold AbstractEphemeralBroadcast.ValidAcquireDeadline
      simp only [Option.isSome_some, Option.get!_some, true_and]
      have hold : ∀ Dv, interpretDeadline st.delay st.extra st.nodes = some Dv →
          (st.extra.c.deadline = some Dv ∧ (computeCommitSend st.nodes).isSome ∧
            UnanimousCommit st.nodes (computeCommitSend st.nodes).get!) ∨
          (st.extra.c.deadline = none ∧ ∃ pv, st.extra.p.deadline = some pv ∧
            Dv = pv + st.delay + st.delay + 1 + 1 + 1 ∧ st.time ≤ pv + 1 ∧
            (computePrepareSend st.nodes).isSome ∧
            UnanimousPrepare st.nodes (computePrepareSend st.nodes).get!) ∨
          (st.extra.c.deadline = none ∧ st.extra.p.deadline = none ∧ ∃ ppv,
            st.extra.pp.deadline = some ppv ∧
            Dv = ppv + st.delay + st.delay + st.delay + st.delay + 1 + 1 +
              1 + 1 + 1 + 1 ∧
            st.time ≤ ppv + 1) := by
        intro Dv hDv
        rcases (interpretDeadline_some_cases _ _ _ Dv hDv).2.2 with
          hc | ⟨hc0, -, pv, hp, hDp⟩ |
            ⟨hc0, -, hp0, -, ppv, hpp, hDpp⟩
        · exact Or.inl ⟨hc, (hcdl (by rw [hc]; rfl)).2.2.2⟩
        · obtain ⟨ht, -, -, hU⟩ := hpd (by rw [hp]; rfl)
          rw [hp] at ht
          exact Or.inr (Or.inl ⟨hc0, pv, hp, hDp, by simpa using ht, hU⟩)
        · obtain ⟨ht, -, -, -⟩ := hppd (by rw [hpp]; rfl)
          rw [hpp] at ht
          exact Or.inr (Or.inr ⟨hc0, hp0, ppv, hpp, hDpp, by simpa using ht⟩)
      rcases hcases with hc' | ⟨hc0', hncU', pv', hp', hw'⟩ |
          ⟨hc0', hncU', hp0', hnpU', ppv', hpp', hw'⟩
      ·
        obtain ⟨ht, hu, -, -⟩ := hcdl' (by rw [hc']; rfl)
        simp only [hc', hTm, hDy, Option.get!_some] at ht hu
        refine ⟨by unfold Time at *; constructor <;> omega, ?_⟩
        rintro ⟨hDs, hlt⟩
        obtain ⟨Dv, hDv⟩ := Option.isSome_iff_exists.mp hDs
        rw [hDv, Option.get!_some] at hlt
        have hc's : st'.extra.c.deadline.isSome := by rw [hc']; rfl
        rcases hold Dv
            hDv with ⟨hc, hcU⟩
                      | ⟨hc0, pv, -, hDp, htp, -⟩ | ⟨hc0, -, ppv, -, hDpp, htpp⟩
        · have := hcle hc's (by rw [hc]; rfl) hcU
          rw [hc', hc] at this; simp only [Option.get!_some] at this
          unfold Time at *; omega
        · rcases (hEc.2.1 hc's).2.2 with ⟨h, -⟩ | ⟨-, hb' | ⟨h, -⟩⟩
          · rw [hc0] at h; cases h
          · rw [hc'] at hb'; simp only [Option.get!_some] at hb'
            unfold Time at *; omega
          · rw [hc0] at h; cases h
        · rcases (hEc.2.1 hc's).2.2 with ⟨h, -⟩ | ⟨-, hb' | ⟨h, -⟩⟩
          · rw [hc0] at h; cases h
          · rw [hc'] at hb'; simp only [Option.get!_some] at hb'
            unfold Time at *; omega
          · rw [hc0] at h; cases h
      ·
        obtain ⟨ht, hu, -, -⟩ := hpd' (by rw [hp']; rfl)
        simp only [hp', hTm, hDy, Option.get!_some] at ht hu
        refine ⟨by rw [hw']; unfold Time at *; constructor <;> omega, ?_⟩
        rintro ⟨hDs, hlt⟩
        obtain ⟨Dv, hDv⟩ := Option.isSome_iff_exists.mp hDs
        rw [hDv, Option.get!_some] at hlt
        have hp's : st'.extra.p.deadline.isSome := by rw [hp']; rfl
        rcases hold Dv
            hDv with ⟨-, hcU⟩
                      | ⟨-, pv, hp, hDp, -, hpU⟩ | ⟨-, hp0, ppv, -, hDpp, htpp⟩
        · exact hncU'
              (unanimousCommit_next pcall crypto codec ctx0 st tr
                  (some q) hok hqs hcU)
        · have := hple hp's (by rw [hp]; rfl) hpU
          rw [hp', hp] at this; simp only [Option.get!_some] at this
          unfold Time at *; omega
        · rcases (hEp.2.1 hp's).2.2 with ⟨h, -⟩ | ⟨-, hb' | ⟨h, -⟩⟩
          · rw [hp0] at h; cases h
          · rw [hp'] at hb'; simp only [Option.get!_some] at hb'
            unfold Time at *; omega
          · rw [hp0] at h; cases h
      ·
        obtain ⟨ht, hu, -, -⟩ := hppd' (by rw [hpp']; rfl)
        simp only [hpp', hTm, hDy, Option.get!_some] at ht hu
        refine ⟨by rw [hw']; unfold Time at *; constructor <;> omega, ?_⟩
        rintro ⟨hDs, hlt⟩
        obtain ⟨Dv, hDv⟩ := Option.isSome_iff_exists.mp hDs
        rw [hDv, Option.get!_some] at hlt
        rcases hold Dv
            hDv with ⟨-, hcU⟩
                      | ⟨-, pv, -, -, -, hpU⟩ | ⟨-, -, ppv, hpp, hDpp, -⟩
        · exact hncU'
              (unanimousCommit_next pcall crypto codec ctx0 st tr
                  (some q) hok hqs hcU)
        · exact hnpU'
              (unanimousPrepare_next pcall crypto codec ctx0 st tr
                  (some q) hok hqs hpU)
        ·
          obtain ⟨-, -, hstab, -⟩ := hppd (by rw [hpp]; rfl)
          have hpps : st.extra.pp.send.isSome := by
            by_contra hn
            have := hps6 ⟨by simpa using hn, hlv⟩
            rw [hpp] at this; cases this
          have hnito : ¬ AbstractPreprepare.InterruptTransitionOk (leader st)
              (decide
                  (leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome))
                st.extra.pp
              (transition1 crypto codec tr ctx0 (some q)) := fun h => by
            have := ((interruptTransitionOk_local_iff crypto codec ctx0 tr q d
              c l _ _ _ hb).mp h).2.2.2.1
            rw [Option.isNone_iff_eq_none] at this
            rw [this] at hpps; cases hpps
          have hnappd' : ¬ AllPreprepareDelivered st'.nodes :=
            (hEpp.2.2.1 (by rw [hpp']; rfl)).2.1
          have hkeep : st'.extra.pp.deadline = st.extra.pp.deadline := by
            rw [hppD, decide_eq_false hnito, decide_eq_false hnappd']
            exact preprepare_nextExtra_deadline_keep _ _ _ _ _ _ _ _ _
              (decide_eq_false hnr1) (decide_eq_false (fun h => hnr1 h.1)) hstab
                rfl (by rw [hpp]; rfl)
          rw [hpp', hpp] at hkeep
          cases hkeep
          rw [hDpp, hw'] at hlt
          exact lt_irrefl _ hlt
    rw [hDy]
    by_cases b1 : decide (AllCommitDelivered st'.nodes) = true
    · unfold AbstractEphemeralBroadcast.nextDeadline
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

theorem computeSendBy_congr (f : Node → Option ViewValue)
    (nodes nodes' : List (Option Node)) (h1 : nodes'.length = nodes.length)
    (h2 : ∀ i : Nat, i < nodes.length → nodes'[i]!.isSome = nodes[i]!.isSome)
    (h3 : ∀ i : Nat, i < nodes.length → nodes[i]!.isSome → f nodes'[i]!.get! =
        f nodes[i]!.get!) : computeSendBy f nodes' = computeSendBy f nodes := by
  have hhon : AbstractEphemeralBroadcast.seqHonest nodes' =
      AbstractEphemeralBroadcast.seqHonest nodes := by
    apply List.ext_getElem
    · simp [AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes, h1]
    · intro i hi hi'
      have hil : i < nodes.length := by
        simpa [AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes]
          using hi'
      have := h2 i hil
      rw [getElem!_pos nodes' i (by omega), getElem!_pos nodes i hil] at this
      simpa [AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes]
          using this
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
    (pcall0 : Codec.Bytes Message →
        AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractEphemeralBroadcast.State Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce) :
    (AbstractEphemeralBroadcast.nextBase (pcall0 codec) crypto
      codec st tr).send =
      match tr.base with
      | .global _ => st.extra.send
      | .local_ dest ctx _ =>
        if dest < st.nodes.length ∧ st.nodes[dest]!.isSome then
          (AbstractEphemeralBroadcast.nextExtra (pcall0 codec) crypto codec
            (AbstractEphemeralBroadcast.proxy ctx.unseal_
              (pcall0 codec) crypto st st.nodes[dest]!.get!)
            (AbstractEphemeralBroadcast.summarize
              (AbstractEphemeralBroadcast.nextNodes (pcall0 codec) crypto codec
                  st tr) ctx.unseal_)
            tr).send
        else st.extra.send := by
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · simp only [AbstractEphemeralBroadcast.nextBase_old, hb]
  · simp only [AbstractEphemeralBroadcast.nextBase_old, hb]
    by_cases h1 : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · simp only [h1, not_true_eq_false, ↓reduceIte, and_self]
    · simp only [h1, not_false_eq_true, ↓reduceIte]

theorem interpretPreprepareProof_some {M1 M2 M3 P1 P2 P3 : Type}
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
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by simp [hdec], by simp [hdec], hd⟩),
    ite_eq_left_of_eq_true _ _
      (eq_true (show AbstractPreprepare.AcceptMessage _ _ _ _
      (decide (LeaderOkNodes (leader st) st.nodes)) _ _ _ from hacc))]

theorem reachable_nextExtra_send {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
 (hbcs : BroadcastContextStep codec st tr) (hok : Sane st) (h2 :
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
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy) :
    let pcall := applyCodec pcall0 codec
    let spec1 :=
        AbstractPreprepare.spec (Private := P1) (Message := M1) (Nonce := Nonce)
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

    (interpretExtraState codec st').send =
      (AbstractEphemeralBroadcast.nextBase (avv codec) crypto codec ast
          atr).send := by
  intro pcall spec1 spec2 spec3 ctx0 st' ast atr avv
  rw [abstract_nextBase_send]
  have hatr : atr.base = tr.base := rfl
  rw [hatr]
  show interpretSend st' = _
  have hA : ast.extra.send = interpretSend st := rfl
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · obtain ⟨hn, he⟩ := next_global pcall crypto codec ctx0 st tr qy g hb
    dsimp only
    rw [hA]
    unfold interpretSend LeaderOkA RetiredAt
        EphemeralBroadcastRestriction.leader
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
  unfold AbstractEphemeralBroadcast.nextExtra
  rw [hatr, hb]
  dsimp only
  obtain ⟨q, hq, hq1, hq2, hq3⟩ :=
      queryOk_dest pcall0 crypto cparams codec st tr qy d c l h2 hb hd
  subst hq
  have hqs := queryValidity_some crypto codec _ st tr.base (some q) h2
  have F := nextNodes_node_facts pcall crypto codec ctx0 st tr (some q) hqs
  have hS' : Sane st' := reachable_invar_next pcall0 crypto cparams codec st tr
      (some q) hok hbcs h2
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : st'.nodes = nextNodes crypto codec ctx0 pcall st tr (some q) :=
      hN
  have hEx := nextExtra_local pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
  rw [← hE] at hEx
  replace hEx : st'.extra = _ := hEx
  have hpp' := congrArg (fun e => e.pp.send) hEx
  dsimp only at hpp'
  obtain ⟨x1, x2⟩ := nextExtra_local_pp_send pcall crypto codec ctx0 st tr q
    (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd
  rw [← hE] at x1 x2
  obtain ⟨-, -, -, hlen, hL⟩ :=
      leader_next pcall crypto codec ctx0 st tr (some q)
  replace hlen : st'.nodes.length = st.nodes.length := hlen
  replace hL : EphemeralBroadcastRestriction.leader st' =
      EphemeralBroadcastRestriction.leader st := hL
  have hnode : ast.nodes[d]!.get! = interpretNodeHelper st.nodes[d]!.get! := by
    show (ProofBuilder.semiInterpretNodes interpretNode codec st)[d]!.get! = _
    rw [getElem!_interpretNodes]
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hd.2
    rw [hn]; rfl
  set sp := AbstractEphemeralBroadcast.proxy c.unseal_ (avv codec) crypto ast
    ast.nodes[d]!.get!
    with hsp
  have hsps : sp.extra.send = interpretSend st := rfl
  have hlok : sp.leaderok = decide (LeaderOkA st) :=
      proxy_leaderok c.unseal_ _ crypto codec st _
  have hLsp : AbstractEphemeralBroadcast.leader sp.extra.params sp.size =
      EphemeralBroadcastRestriction.leader st :=
    abstract_leader_interpret codec st
  have hstime : sp.time = st.time := rfl
  have hCA := leaderOkC_iff_a st hok
  have hCA' := leaderOkC_iff_a st' hS'
  have hRet : AbstractEphemeralBroadcast.Retiring st.time atr ↔
      RetiringStep st tr := by
    unfold AbstractEphemeralBroadcast.Retiring RetiringStep; rw
        [hatr, hb]; exact Iff.rfl
  by_cases hLR : RetiringStep st tr ∧ LeaderOkA st ∧
      d = EphemeralBroadcastRestriction.leader st
  ·
    obtain ⟨hrs, hla, hdl⟩ := hLR
    have hlrt : (decide (AbstractEphemeralBroadcast.Retiring sp.time atr) &&
        sp.leaderok && decide
          (d = AbstractEphemeralBroadcast.leader sp.extra.params sp.size)) =
          true := by
      rw [hlok, hLsp, hstime]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hRet.2 hrs, hla⟩, hdl⟩
    simp only [hlrt, ↓reduceIte]
    have hs'0 : st'.extra.pp.send = none := (x1
          ⟨(transition1_retiring crypto codec tr ctx0 q d c l st hb).2 hrs,
          hdl⟩).1
    obtain ⟨hdr, -, -, -⟩ :=
      nextNodes_dest_retired pcall crypto codec ctx0 st tr q d c l
      hb hd
    obtain ⟨-, hpp2, hp', -⟩ := hdr hrs
    have hcpsEq : computePrepareSend st'.nodes =
        computePrepareSend st.nodes := by
      rw [computePrepareSend_by, computePrepareSend_by]
      apply computeSendBy_congr _ _ _ hlen
          (fun i _ => by rw [hN, nextNodes_isSome])
      intro i hi hsi
      by_cases hid : i = d
      · subst hid
        show st'.nodes[i]!.get!.p.send = st.nodes[i]!.get!.p.send
        rw [hN, hp']
      · show st'.nodes[i]!.get!.p.send = st.nodes[i]!.get!.p.send
        rw [hN, nextNodes_getElem!_ne pcall crypto codec ctx0 st tr (some q) i
          (by rw [hb]; exact Ne.symm hid)]
    have hIS'n : ¬ (computePrepareSend st.nodes).isSome →
        interpretSend st' = none := by
      intro hc
      unfold interpretSend; dsimp only
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hs'0])),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h => hc (hcpsEq ▸ h.2)))]
    have hatrs : atr.abs.send = interpretSend st' := rfl
    by_cases hs0 : st.extra.pp.send.isSome
    · have hIS : interpretSend st =
          some (st.extra.pp.send.get!.1, some st.extra.pp.send.get!.2) := by
        unfold interpretSend; simp [hs0]
      rw [hsps, hIS]
      simp only [Option.isSome_some, true_and, Option.get!_some]
      by_cases hc : (computePrepareSend st.nodes).isSome
      ·
        obtain ⟨k, hk, hkn, hks⟩ := computePrepareSend_isSome_node st.nodes hc
        have hkp : st.nodes[k]!.get!.p.send.isSome := by rw [hks]; exact hc
        have hval := hok.ctxNodes k ⟨hk, hkn⟩
        have hv := hval.pSendProposal ⟨hCA.2 hla, hs0, hkp⟩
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
            st.extra.pp.send.get!.1 := by rw [← hks]; exact hv
        rw [hIS', hcv]
        rw [ite_eq_left_of_eq_true _ _
            (eq_true (Or.inr (by rw [hatrs, hIS', hcv])))]
      · rw [hIS'n hc]
        have hnv : ¬ (sp.xz.voted = true) := by
          show ¬ decide (AbstractEphemeralBroadcast.SomeVoted ast.nodes) = true
          rw [decide_eq_true_eq, AbstractEphemeralBroadcast.someVoted_iff]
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
          have hni := hok.nodes i hi'
          rcases hv with hv | hv
          · exact hc (hni.cSendQuorum
                (by simpa [interpretNodeHelper] using hv)).1
          · exact hc (hni.pRecvQuorum hv).1
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by
          rintro (h | h)
          · exact hnv h
          · rw [hatrs, hIS'n hc] at h; simp at h))]
    ·
      have hc : ¬ (computePrepareSend st.nodes).isSome := by
        intro hc
        obtain ⟨k, hk, hkn, hks⟩ := computePrepareSend_isSome_node st.nodes hc
        have hkp : st.nodes[k]!.get!.p.send.isSome := by rw [hks]; exact hc
        exact hs0 ((hok.nodes k ⟨hk, hkn⟩).pSendProposed ⟨hkp, hCA.2 hla⟩)
      have hIS : interpretSend st = none := by
        unfold interpretSend; dsimp only
        rw [ite_eq_right_of_eq_false _ _ (eq_false hs0),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => h.1 hla))]
      rw [hIS'n hc, hsps, hIS]
      simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte]
  · have hlrf : (decide (AbstractEphemeralBroadcast.Retiring sp.time atr) &&
        sp.leaderok && decide
          (d = AbstractEphemeralBroadcast.leader sp.extra.params sp.size)) =
          false := by
      rw [hlok, hLsp, hstime, Bool.eq_false_iff]
      intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact hLR ⟨hRet.1 h.1.1, h.1.2, h.2⟩
    simp only [hlrf, Bool.false_eq_true, ↓reduceIte]
    have hhon := honest_send_iff (avv codec) crypto codec st
        ast.nodes[d]!.get! atr d c l hb
    have hlr1 : LeaderOkA st → ¬ (AbstractPreprepare.Retiring st.time
        (transition1 crypto codec tr ctx0 (some q)) ∧
          d = EphemeralBroadcastRestriction.leader st) := fun ha h =>
      hLR ⟨(transition1_retiring crypto codec tr ctx0 q d c l st hb).1 h.1, ha,
          h.2⟩
    have hlv' : LeaderOkA st' → LeaderOkA st := by
      rintro ⟨h1', h2', h3'⟩
      rw [hL] at h1' h2' h3'
      have h1'' : EphemeralBroadcastRestriction.leader st <
          st.nodes.length := by rw [hlen] at h1'; exact h1'
      have h2'' : st.nodes[EphemeralBroadcastRestriction.leader st]!.isSome := by rw [hN,
                                                                                      nextNodes_isSome] at h2'; exact h2'
      refine ⟨h1'', h2'', fun hr => h3' ?_⟩
      rw [hN]; exact (F _ ⟨h1'', h2''⟩).2.2.1 hr
    by_cases hs0 : st.extra.pp.send.isSome
    ·
      have hla : LeaderOkA st := hCA.1 (hok.ppSendLeader hs0)
      have hsame := (pp_send_next pcall crypto codec ctx0 st tr (some q)
        (by rw [hb]; exact fun h => hlr1 hla
             ⟨(transition1_retiring crypto codec tr ctx0 q d c l st
          hb).2 h.1, h.2⟩)).1 hs0
      replace hsame : st'.extra.pp.send = st.extra.pp.send := hsame
      have hIS : interpretSend st =
          some (st.extra.pp.send.get!.1, some st.extra.pp.send.get!.2) := by
        unfold interpretSend; simp [hs0]
      have hIS' : interpretSend st' = interpretSend st := by
        rw [hIS]; unfold interpretSend; simp [hsame, hs0]
      rw [hIS', AbstractEphemeralBroadcast.nextSend, hsps, hIS]
      simp
    by_cases hlv : LeaderOkA st
    ·
      have hIS : interpretSend st = none := by
        unfold interpretSend; dsimp only
        rw [ite_eq_right_of_eq_false _ _ (eq_false hs0),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => h.1 hlv))]
      have hnm : ¬ AbstractEphemeralBroadcast.MaliciousSendTransitionOk
          (avv codec) crypto sp atr := by
        unfold AbstractEphemeralBroadcast.MaliciousSendTransitionOk
        rw [hatr, hb, hlok]
        rintro ⟨-, h, -⟩
        exact h (decide_eq_true hlv)
      simp
          only [hnm, ↓reduceIte, AbstractEphemeralBroadcast.nextSend, hsps, hIS,
                 Option.isSome_none,
        Bool.false_eq_true]
      have hlvh : EphemeralBroadcastRestriction.leader st < st.nodes.length ∧
          st.nodes[EphemeralBroadcastRestriction.leader st]!.isSome :=
          ⟨hlv.1, hlv.2.1⟩
      by_cases hito : AbstractPreprepare.InterruptTransitionOk
          (EphemeralBroadcastRestriction.leader st)
          (decide (EphemeralBroadcastRestriction.leader st < st.nodes.length ∧
              st.nodes[EphemeralBroadcastRestriction.leader st]!.isSome))
            st.extra.pp
          (transition1 crypto codec tr ctx0 (some q))
      · obtain ⟨hl, -, hdl, -, v, pf, oc, hci⟩ :=
          (interruptTransitionOk_local_iff crypto codec ctx0 tr q d c l _
              _ _ hb).mp hito
        subst hl
        have hs' : st'.extra.pp.send = some (v, pf) := by
          rw [hpp', decide_eq_true hito, decide_eq_false (hlr1 hlv)]
          exact preprepare_nextExtra_send_new _ _ _ _ _ _ _ _ _ rfl v pf oc
            (preprepareInterrupt_local crypto codec ctx0 tr q d c
                hb v pf oc hci)
        have hh : AbstractEphemeralBroadcast.HonestSendTransitionOk sp atr :=
          hhon.mpr ⟨rfl, hdl, hlv, by rw [hIS]; rfl, v, pf, oc, hci⟩
        simp only [hh, ↓reduceIte, hci, Option.isSome_some]
        unfold interpretSend
        simp [hs']
      · have hs' : st'.extra.pp.send = none := by
          rw [hpp', decide_eq_false hito, decide_eq_false (hlr1 hlv),
            preprepare_nextExtra_send_keep _ _ _ _ _ _ _ _ _ rfl]
          simpa using hs0
        have hh :
            ¬ AbstractEphemeralBroadcast.HonestSendTransitionOk sp atr := by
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
          by_cases hdl : d = EphemeralBroadcastRestriction.leader st
          · subst hdl
            have hrs : ¬ RetiringStep st tr := fun h => hLR ⟨h, hlv, rfl⟩
            have := (F _ hd).2.2.2 hrs
            rw [← hN] at this
            exact hlv.2.2 (this.1 hr)
          · have hsame : st'.nodes[EphemeralBroadcastRestriction.leader st]! =
                st.nodes[EphemeralBroadcastRestriction.leader st]! := by
              rw [hN]; exact nextNodes_getElem!_ne pcall crypto codec ctx0
                st tr (some q) _ (by rw [hb]; exact hdl)
            rw [hsame] at hr; exact hlv.2.2 hr
        unfold interpretSend; dsimp only
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hs'])),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => h.1 hla'))]
    ·
      have hs' : st'.extra.pp.send = none := by
        by_cases hlrt : AbstractPreprepare.Retiring st.time
            (transition1 crypto codec tr ctx0 (some q)) ∧
            d = EphemeralBroadcastRestriction.leader st
        · exact (x1 hlrt).1
        have hito : ¬ AbstractPreprepare.InterruptTransitionOk
            (EphemeralBroadcastRestriction.leader st)
            (decide (EphemeralBroadcastRestriction.leader st < st.nodes.length ∧
                st.nodes[EphemeralBroadcastRestriction.leader st]!.isSome))
              st.extra.pp
            (transition1 crypto codec tr ctx0 (some q)) := by
          intro h
          obtain ⟨hl, hlo, hdl, -⟩ :=
            (interruptTransitionOk_local_iff crypto codec ctx0 tr q d c
                l _ _ _ hb).mp h
          have hlo' := of_decide_eq_true hlo
          have hr : RetiredAt st.nodes[d]!.get! := by
            rw [hdl]; by_contra hr; exact hlv ⟨hlo'.1, hlo'.2, hr⟩
          have hc := latchStep_local st tr d c l hbcs.1 hb hd hr
          subst hl
          exact hlrt
            ⟨(transition1_retiring crypto codec tr ctx0 q d c _ st hb).2
            (by unfold RetiringStep; rw [hb]; exact ⟨hc, trivial⟩), hdl⟩
        rw [hpp', decide_eq_false hito, decide_eq_false hlrt,
          preprepare_nextExtra_send_keep _ _ _ _ _ _ _ _ _ rfl]
        simpa using hs0
      have hh : ¬ AbstractEphemeralBroadcast.HonestSendTransitionOk sp atr :=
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
      simp only [hh, ↓reduceIte, AbstractEphemeralBroadcast.nextSend, hsps]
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
          have hfresh : st.nodes[d]!.get!.p.send = none ∧
              (st'.nodes[d]!.get!.p.send).isSome := by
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
                by_cases h0 : st.nodes[i]!.get!.p.send.isSome
                · rw [hN]; exact (F i ⟨hi, hsi⟩).1 h0
                · have h0' : st.nodes[i]!.get!.p.send = none :=
                      Option.not_isSome_iff_eq_none.mp h0
                  have : ¬ (st'.nodes[i]!.get!.p.send).isSome :=
                      fun h => hnf ⟨h0', h⟩
                  show (st'.nodes[i]!.get!).p.send = (st.nodes[i]!.get!).p.send
                  rw [h0', Option.not_isSome_iff_eq_none.mp this]
              · rw [hN, nextNodes_getElem!_ne pcall crypto codec ctx0
                  st tr (some q) i (by rw [hb]; exact Ne.symm hid)]
            rw [← heq]; exact hps'
          obtain ⟨h0, hs1⟩ := hfresh
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs1
          have hrs : ¬ RetiringStep st tr := by
            intro hr
            obtain ⟨-, -, hp', -⟩ :=
              (nextNodes_dest_retired pcall crypto codec ctx0 st tr q d
                  c l hb hd).1 hr
            have : st'.nodes[d]!.get!.p.send =
                st.nodes[d]!.get!.p.send := by rw [hN, hp']
            rw [this, h0] at hv; cases hv
          have hRp : st'.nodes[d]!.get!.p =
              AbstractEphemeralVote.nextNodeLocal pcall.p crypto
              (AbstractProtocol3.codec2 codec)
                (computePrepareSend st.nodes) st.extra.p
              st.nodes.length st.time
                (transition2 crypto codec tr ctx0 (some q))
              st.nodes[d]!.get!.p := by
            rw [hN, nextNodes_local pcall crypto codec ctx0 st tr
                (some q) d c l hb hd]
            simp [hd.1]
          have hpsd : computePrepareSend st'.nodes = some v := by
            have :=
              set_prepare_send pcall0 crypto cparams codec st tr (some q) d
              (by simpa using hps) hd.1 hd.2 (by rw [h0]; rfl) ⟨hs1, hps'⟩
            rw [this, hv]
          rw [hRp] at hv
          obtain ⟨hto, hns, hvv⟩ :=
            fresh_prepare_send_dest pcall0 crypto codec ctx0 st tr q d c l hb
            v h0
            (fun h => hrs
                ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h))
              hv
          obtain ⟨msg, sigs, m, he, hm, hu, hget⟩ :=
              pp_send_spec pcall0 crypto codec st tr q d c hq1 hns
          have hacc :=
              ((AbstractPreprepare.nowSendable_old (hq1.1 c.unseal_)).1.mp
              hns).2.2
          rw [leaderok_state1, he] at hacc
          simp only [AbstractProtocol3.state1, nodes1_get] at hacc
          have hpp : interpretPreprepareProofHelper codec pcall c.unseal_
              (interpretPrivate st) d msg
              sigs = some (pcall.pp.decode msg).get! :=
            interpretPreprepareProof_some codec pcall c.unseal_ st d msg
              sigs m hd hm hacc
          have hpp2 : (avv codec).pproof c.unseal_ sp.extra.priv d msg sigs =
              some (pcall.pp.decode msg).get! := hpp
          have he' :
              EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ d c l :
              EnumeratedNetwork.Transition EphemeralBroadcastAPI.Context Nonce) =
                .message msg sigs := by
            rw [← hb]; exact he
          have hmal :
              AbstractEphemeralBroadcast.MaliciousSendTransitionOk (avv codec)
              crypto sp atr := by
            unfold AbstractEphemeralBroadcast.MaliciousSendTransitionOk
            rw [hatr, hb]
            dsimp only
            rw [he']
            refine ⟨?_, by rw [hlok]; exact fun h => hlv (of_decide_eq_true h),
              by rw [hsps, hIS]; simp [hps], by
                            rw [hmsend]; exact hps', hto, ?_⟩
            · cases l with
              | message => trivial
              | _ => simp [EnumeratedNetwork.transitionEvent] at he'
            · dsimp only
              rw [hpp2]
              exact ⟨rfl, hu⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hmal), he']
          dsimp only
          rw [hpp2]
          simp only [Option.isSome_some, ↓reduceIte, Option.get!_some, hpsd]
          rw [hvv, hget]
          rfl
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hps')]
          have hnmal : ¬ AbstractEphemeralBroadcast.MaliciousSendTransitionOk
              (avv codec) crypto sp atr := by
            unfold AbstractEphemeralBroadcast.MaliciousSendTransitionOk
            rw [hatr, hb]
            rintro ⟨-, -, -, h, -⟩
            rw [hmsend] at h
            exact hps' h
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnmal)]
          rfl

theorem abstract_extraState_ext {Private : Type}
    (a b : AbstractEphemeralBroadcast.ExtraState Private)
    (h1 : a.params = b.params) (h2 : a.priv = b.priv) (h3 : a.send = b.send)
    (h5 : a.pstable = b.pstable) (h6 : a.deadline = b.deadline) : a = b := by
  cases a; cases b
  simp only at h1 h2 h3 h5 h6
  subst h1 h2 h3 h5 h6
  rfl

theorem abstract_nextBase_params {Private Message Nonce : Type}
    (pcall0 : Codec.Bytes Message →
        AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractEphemeralBroadcast.State Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce) :
    (AbstractEphemeralBroadcast.nextBase (pcall0 codec) crypto codec st
        tr).params = st.extra.params := by
  rw [AbstractEphemeralBroadcast.nextBase_old]
  split
  · rfl
  · split
    · rfl
    · unfold AbstractEphemeralBroadcast.nextExtra
      split <;> rfl

theorem abstract_nextBase_priv {Private Message Nonce : Type}
    (pcall0 : Codec.Bytes Message →
        AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractEphemeralBroadcast.State Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce)
    (h : AbstractEphemeralBroadcast.CheckCertificateMonotonic
        (pcall0 codec).certx st.extra.priv tr.abs.priv ∧
      AbstractEphemeralBroadcast.CheckCertificateMonotonic
        (pcall0 codec).ccertx st.extra.priv tr.abs.priv) :
    (AbstractEphemeralBroadcast.nextBase (pcall0 codec) crypto
      codec st tr).priv =
      match tr.base with
      | .global _ => st.extra.priv
      | .local_ dest _ _ =>
        if dest < st.nodes.length ∧
            st.nodes[dest]!.isSome then tr.abs.priv else st.extra.priv := by
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · simp only [AbstractEphemeralBroadcast.nextBase_old, hb]
  · simp only [AbstractEphemeralBroadcast.nextBase_old, hb]
    by_cases h1 : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · simp only [h1, not_true_eq_false, ↓reduceIte, and_self]
      unfold AbstractEphemeralBroadcast.nextExtra
      rw [hb]
      dsimp only
      exact ite_eq_left_of_eq_true _ _ (eq_true h)
    · simp only [h1, not_false_eq_true, ↓reduceIte]

theorem vote_nextExtra_priv_mono {Private : Type}
    (certx : Private → ValueCertificate → Option ViewValue)
    (stable : Bool) (time delay : Time)
    (ex : AbstractEphemeralVote.ExtraState Private)
    (perturb : Bool) (send send' : Option ViewValue)
    (delivered' retiring : Bool)
    (tr : AbstractEphemeralVote.ExtraTransition Private) (cert) :
    AbstractEphemeralVote.CheckCertificateMonotonicAt certx ex.priv
      (AbstractEphemeralVote.nextExtra certx stable time delay ex
        perturb send send' delivered' retiring tr).priv cert := by
  unfold AbstractEphemeralVote.nextExtra
  dsimp only
  split_ifs with h
  · exact h cert
  · intro _; rfl

theorem reachable_nextExtra {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
 (hok : Sane st) (hbcs : BroadcastContextStep codec st tr) (h2 :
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
      ProofBuilder.QueryValidity crypto codec qyp st tr.base qy) :

    let pcall := applyCodec pcall0 codec
    let spec1 :=
        AbstractPreprepare.spec (Private := P1) (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
    let st' := next pcall crypto codec ctx0 st tr qy

    let refn := @interpretNode M1 M2 M3 P1 P2 P3
    let refst := @interpretExtraState M1 M2 M3 P1 P2 P3
    let reftr := interpretTransition (Nonce := Nonce) pcall0 cparams
    let ast := ProofBuilder.semiInterpretStateExtra codec refst refn st
    let atr : AbstractEphemeralBroadcast.Transition (Private P1 P2 P3) Nonce :=
      { base := tr.base, abs := reftr crypto codec st tr qy }

    let avv := interpretPrivateCall pcall0

    interpretExtraState codec st' =
      AbstractEphemeralBroadcast.nextBase (avv codec) crypto codec ast atr := by
  have hlatch : LatchStep st tr := hbcs.1
  intro pcall spec1 spec2 spec3 ctx0 st' refn refst reftr ast atr avv
  have hps :=
      reachable_nextExtra_protocolStable pcall0 crypto cparams codec st tr
      qy hok hbcs h2
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr qy
  have hmono :
        (∀ cert, AbstractEphemeralVote.CheckCertificateMonotonicAt pcall.p.certx
        st.extra.p.priv st'.extra.p.priv cert) ∧
      (∀ cert, AbstractEphemeralVote.CheckCertificateMonotonicAt pcall.c.certx
        st.extra.c.priv st'.extra.c.priv cert) := by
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
        exact ⟨fun cert => vote_nextExtra_priv_mono _ _ _ _ _ _ _ _
          _ _ _ cert,
          fun cert => vote_nextExtra_priv_mono _ _ _ _ _ _ _ _ _ _ _ cert⟩
    · rw [nextExtra_noop pcall crypto codec ctx0 st tr qy _ hv] at hE
      rw [hE]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  apply abstract_extraState_ext
  · rw [abstract_nextBase_params]
    obtain ⟨hp, -⟩ := leader_next pcall crypto codec ctx0 st tr qy
    show
      ({ leader0 := st'.extra.pp.params.leader0, view :=
          st'.extra.pp.params.view } :
      AbstractEphemeralBroadcast.Parameters) =
      { leader0 := st.extra.pp.params.leader0, view := st.extra.pp.params.view }
    rw [show st'.extra.pp.params = st.extra.pp.params from hp]
  · rw [abstract_nextBase_priv avv crypto codec ast atr
      ⟨fun cert => hmono.1 cert, fun cert => hmono.2 cert⟩]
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
        qy hbcs hok h2
  · exact hps
  · exact reachable_nextExtra_deadline pcall0 crypto cparams codec st tr qy
        hok hbcs h2 hps

end EphemeralBroadcastRestriction
