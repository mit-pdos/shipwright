import Lib4H.HotStuffRound.Task

open Runtime (NodeID Time Event)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffRoundRestriction

theorem voteDeadline_pp_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hs : Sane st) (hlatch : LatchStep st tr) (hnrs : ¬ RetiringStep st tr)
    (hla : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome)
    (hctx : st.extra.second.pp.ctxok = true)
    (hcs : AbstractRelayedVote.ContextStepOk (pNodeAt st tr)
      (transition2 crypto codec tr ctx0 (some q)))
    (hL1 : ReadyPrepare st.extra.second.pp.params st.nodes ∧
      ¬ AllPrepareDelivered st.nodes → st.extra.second.pp.deadline.isSome)
    (hps' : (next pcall crypto codec ctx0 st tr (some q)).extra.second.pp.pstable
      = true) :
    ReadyPrepare (next pcall crypto codec ctx0 st tr (some q)).extra.second.pp.params
        (next pcall crypto codec ctx0 st tr (some q)).nodes ∧
      ¬ AllPrepareDelivered (next pcall crypto codec ctx0 st tr (some q)).nodes →
      (next pcall crypto codec ctx0 st tr (some q)).extra.second.pp.deadline.isSome := by
  rintro ⟨hR', hnd'⟩
  have hlenN := nextNodes_length pcall crypto codec ctx0 st tr (some q)
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : (next pcall crypto codec ctx0 st tr (some q)).nodes =
      nextNodes crypto codec ctx0 pcall st tr (some q) := hN
  have hlen' : (next pcall crypto codec ctx0 st tr (some q)).nodes.length =
      st.nodes.length := by rw [hN]; exact hlenN
  have hvalid : ∀ i, (i < (next pcall crypto codec ctx0 st tr (some q)).nodes.length ∧
      (next pcall crypto codec ctx0 st tr (some q)).nodes[i]!.isSome) ↔
      (i < st.nodes.length ∧ st.nodes[i]!.isSome) := by
    intro i; rw [hlen', hN, nextNodes_isSome]
  obtain ⟨hk2, -, -⟩ :=
      not_broken_children crypto codec st tr ctx0 q d c l hs hlatch hb hd
  have hnr2 : ¬ AbstractRelayedVote.Retiring st.time
      (transition2 crypto codec tr ctx0 (some q)) := fun h' =>
      hnrs ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h')
  have hcs' := hcs
  rw [pNodeAt_local st tr d c l hb hd] at hcs'
  have hparams := (leader_next pcall crypto codec ctx0 st tr (some q)).2.1
  rw [hparams] at hR'
  have hEc :=
    congrArg (fun x => JoinProgram3.X3.pp (JoinProgram2Sum.X2.second x))
    (nextExtra_local pcall crypto codec ctx0 st tr q
      (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd)
  rw [← hE] at hEc
  dsimp only at hEc
  rw [← hN] at hEc
  rw [hEc] at hps' ⊢
  have hdel : decide (AllPrepareDelivered
      (next pcall crypto codec ctx0 st tr (some q)).nodes) = false := by
    simpa using hnd'
  have hgoal1 : (if ReadyPrepare st.extra.second.pp.params
      (next pcall crypto codec ctx0 st tr (some q)).nodes then
      computePrepareSend (next pcall crypto codec ctx0 st tr (some q)).nodes
      else none).isSome := by
    rw [if_pos hR']; exact hR'.1
  have hlh := decide_eq_true (leaderHonest_state1 st hs hla)
  by_cases hR : ReadyPrepare st.extra.second.pp.params st.nodes
  · have hcd : st.extra.second.pp.deadline.isSome := by
      refine hL1 ⟨hR, fun hall => hnd' ?_⟩
      intro i hi
      have hi' := (hvalid i).mp hi
      rcases nextNodes_getElem! pcall crypto codec ctx0 st tr (some q)
          i with he | ⟨c', l', hb', -, -, he⟩
      · rw [hN, he]; exact hall i hi'
      · rw [hN, he]
        rw [hb] at hb'; cases hb'
        exact vote_nextNodeLocal_recv _ _ _ _ _ _ _ _ _ hk2 hnr2 hctx
            hcs' (hall _ hi')
    refine vote_nextExtra_deadline_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (decide_eq_false hnr2) hctx ?_ hps' hgoal1 hdel
      (Or.inl ⟨by rw [if_pos hR]; exact hR.1, hcd⟩)
    exact (vote_nextExtra_basic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1 hctx
      (decide_eq_true hcs)
  · refine vote_nextExtra_deadline_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (decide_eq_false hnr2) hctx ?_ hps' hgoal1 hdel
      (Or.inr ⟨by rw [if_neg hR]; rfl, hlh⟩)
    exact (vote_nextExtra_basic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1 hctx
      (decide_eq_true hcs)

theorem voteDeadline_p_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hs : Sane st) (hlatch : LatchStep st tr) (hnrs : ¬ RetiringStep st tr)
    (hla : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome)
    (hctx : st.extra.second.p.ctxok = true)
    (hcs : AbstractRelayedVote.ContextStepOk (pcNodeAt st tr)
      (transition3 crypto codec tr ctx0 (some q)))
    (hL2 : ReadyPrecommit st.extra.second.p.params st.nodes ∧
      ¬ AllPrecommitDelivered st.nodes → st.extra.second.p.deadline.isSome)
    (hps' : (next pcall crypto codec ctx0 st tr (some q)).extra.second.p.pstable
      = true) :
    ReadyPrecommit (next pcall crypto codec ctx0 st tr (some q)).extra.second.p.params
        (next pcall crypto codec ctx0 st tr (some q)).nodes ∧
      ¬ AllPrecommitDelivered (next pcall crypto codec ctx0 st tr (some q)).nodes →
      (next pcall crypto codec ctx0 st tr (some q)).extra.second.p.deadline.isSome := by
  rintro ⟨hR', hnd'⟩
  have hlenN := nextNodes_length pcall crypto codec ctx0 st tr (some q)
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : (next pcall crypto codec ctx0 st tr (some q)).nodes =
      nextNodes crypto codec ctx0 pcall st tr (some q) := hN
  have hlen' : (next pcall crypto codec ctx0 st tr (some q)).nodes.length =
      st.nodes.length := by rw [hN]; exact hlenN
  have hvalid : ∀ i, (i < (next pcall crypto codec ctx0 st tr (some q)).nodes.length ∧
      (next pcall crypto codec ctx0 st tr (some q)).nodes[i]!.isSome) ↔
      (i < st.nodes.length ∧ st.nodes[i]!.isSome) := by
    intro i; rw [hlen', hN, nextNodes_isSome]
  obtain ⟨-, hk2, -⟩ :=
      not_broken_children crypto codec st tr ctx0 q d c l hs hlatch hb hd
  have hnr2 : ¬ AbstractRelayedVote.Retiring st.time
      (transition3 crypto codec tr ctx0 (some q)) := fun h' =>
      hnrs ((transition3_retiring crypto codec tr ctx0 q d c l st hb).1 h')
  have hcs' := hcs
  rw [pcNodeAt_local st tr d c l hb hd] at hcs'
  have hparams := (leader_next pcall crypto codec ctx0 st tr (some q)).2.2.1
  rw [hparams] at hR'
  have hEc :=
    congrArg (fun x => JoinProgram3.X3.p (JoinProgram2Sum.X2.second x))
    (nextExtra_local pcall crypto codec ctx0 st tr q
      (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd)
  rw [← hE] at hEc
  dsimp only at hEc
  rw [← hN] at hEc
  rw [hEc] at hps' ⊢
  have hdel : decide (AllPrecommitDelivered
      (next pcall crypto codec ctx0 st tr (some q)).nodes) = false := by
    simpa using hnd'
  have hgoal1 : (if ReadyPrecommit st.extra.second.p.params
      (next pcall crypto codec ctx0 st tr (some q)).nodes then
      computePrecommitSend (next pcall crypto codec ctx0 st tr (some q)).nodes
      else none).isSome := by
    rw [if_pos hR']; exact hR'.1
  have hlh := decide_eq_true (leaderHonest_state2 st hs hla)
  by_cases hR : ReadyPrecommit st.extra.second.p.params st.nodes
  · have hcd : st.extra.second.p.deadline.isSome := by
      refine hL2 ⟨hR, fun hall => hnd' ?_⟩
      intro i hi
      have hi' := (hvalid i).mp hi
      rcases nextNodes_getElem! pcall crypto codec ctx0 st tr (some q)
          i with he | ⟨c', l', hb', -, -, he⟩
      · rw [hN, he]; exact hall i hi'
      · rw [hN, he]
        rw [hb] at hb'; cases hb'
        exact vote_nextNodeLocal_recv _ _ _ _ _ _ _ _ _ hk2 hnr2 hctx
            hcs' (hall _ hi')
    refine vote_nextExtra_deadline_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (decide_eq_false hnr2) hctx ?_ hps' hgoal1 hdel
      (Or.inl ⟨by rw [if_pos hR]; exact hR.1, hcd⟩)
    exact (vote_nextExtra_basic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1 hctx
      (decide_eq_true hcs)
  · refine vote_nextExtra_deadline_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (decide_eq_false hnr2) hctx ?_ hps' hgoal1 hdel
      (Or.inr ⟨by rw [if_neg hR]; rfl, hlh⟩)
    exact (vote_nextExtra_basic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1 hctx
      (decide_eq_true hcs)

theorem voteDeadline_c_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hs : Sane st) (hlatch : LatchStep st tr) (hnrs : ¬ RetiringStep st tr)
    (hla : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome)
    (hctx : st.extra.second.c.ctxok = true)
    (hcs : AbstractRelayedVote.ContextStepOk (cNodeAt st tr)
      (transition4 crypto codec tr ctx0 (some q)))
    (hL3 : ReadyCommit st.extra.second.c.params st.nodes ∧
      ¬ AllCommitDelivered st.nodes → st.extra.second.c.deadline.isSome)
    (hps' : (next pcall crypto codec ctx0 st tr (some q)).extra.second.c.pstable
      = true) :
    ReadyCommit (next pcall crypto codec ctx0 st tr (some q)).extra.second.c.params
        (next pcall crypto codec ctx0 st tr (some q)).nodes ∧
      ¬ AllCommitDelivered (next pcall crypto codec ctx0 st tr (some q)).nodes →
      (next pcall crypto codec ctx0 st tr (some q)).extra.second.c.deadline.isSome := by
  rintro ⟨hR', hnd'⟩
  have hlenN := nextNodes_length pcall crypto codec ctx0 st tr (some q)
  obtain ⟨hN, hE, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : (next pcall crypto codec ctx0 st tr (some q)).nodes =
      nextNodes crypto codec ctx0 pcall st tr (some q) := hN
  have hlen' : (next pcall crypto codec ctx0 st tr (some q)).nodes.length =
      st.nodes.length := by rw [hN]; exact hlenN
  have hvalid : ∀ i, (i < (next pcall crypto codec ctx0 st tr (some q)).nodes.length ∧
      (next pcall crypto codec ctx0 st tr (some q)).nodes[i]!.isSome) ↔
      (i < st.nodes.length ∧ st.nodes[i]!.isSome) := by
    intro i; rw [hlen', hN, nextNodes_isSome]
  obtain ⟨-, -, hk2⟩ :=
      not_broken_children crypto codec st tr ctx0 q d c l hs hlatch hb hd
  have hnr2 : ¬ AbstractRelayedVote.Retiring st.time
      (transition4 crypto codec tr ctx0 (some q)) := fun h' =>
      hnrs ((transition4_retiring crypto codec tr ctx0 q d c l st hb).1 h')
  have hcs' := hcs
  rw [cNodeAt_local st tr d c l hb hd] at hcs'
  have hparams := (leader_next pcall crypto codec ctx0 st tr (some q)).2.2.2.1
  rw [hparams] at hR'
  have hEc :=
    congrArg (fun x => JoinProgram3.X3.c (JoinProgram2Sum.X2.second x))
    (nextExtra_local pcall crypto codec ctx0 st tr q
      (nextNodes crypto codec ctx0 pcall st tr (some q)) d c l hb hd)
  rw [← hE] at hEc
  dsimp only at hEc
  rw [← hN] at hEc
  rw [hEc] at hps' ⊢
  have hdel : decide (AllCommitDelivered
      (next pcall crypto codec ctx0 st tr (some q)).nodes) = false := by
    simpa using hnd'
  have hgoal1 : (if ReadyCommit st.extra.second.c.params
      (next pcall crypto codec ctx0 st tr (some q)).nodes then
      computeCommitSend (next pcall crypto codec ctx0 st tr (some q)).nodes
      else none).isSome := by
    rw [if_pos hR']; exact hR'.1
  have hlh := decide_eq_true (leaderHonest_state3 st hs hla)
  by_cases hR : ReadyCommit st.extra.second.c.params st.nodes
  · have hcd : st.extra.second.c.deadline.isSome := by
      refine hL3 ⟨hR, fun hall => hnd' ?_⟩
      intro i hi
      have hi' := (hvalid i).mp hi
      rcases nextNodes_getElem! pcall crypto codec ctx0 st tr (some q)
          i with he | ⟨c', l', hb', -, -, he⟩
      · rw [hN, he]; exact hall i hi'
      · rw [hN, he]
        rw [hb] at hb'; cases hb'
        exact vote_nextNodeLocal_recv _ _ _ _ _ _ _ _ _ hk2 hnr2 hctx
            hcs' (hall _ hi')
    refine vote_nextExtra_deadline_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (decide_eq_false hnr2) hctx ?_ hps' hgoal1 hdel
      (Or.inl ⟨by rw [if_pos hR]; exact hR.1, hcd⟩)
    exact (vote_nextExtra_basic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1 hctx
      (decide_eq_true hcs)
  · refine vote_nextExtra_deadline_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (decide_eq_false hnr2) hctx ?_ hps' hgoal1 hdel
      (Or.inr ⟨by rw [if_neg hR]; rfl, hlh⟩)
    exact (vote_nextExtra_basic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1 hctx
      (decide_eq_true hcs)

theorem childCertAtLeader_pp_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hs : Sane st) (hlatch : LatchStep st tr) (hnrs : ¬ RetiringStep st tr)
    (hla : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome)
    (hctx : st.extra.second.pp.ctxok = true)
    (hcs : AbstractRelayedVote.ContextStepOk (pNodeAt st tr)
      (transition2 crypto codec tr ctx0 (some q)))
    (hC1 : CertAtLeaderPrepare st)
    (hstep : d ≠ leader st →
      (next pcall crypto codec ctx0 st tr (some q)).nodes[d]!.get!.second.pp.recv.isSome →
      st.nodes[d]!.get!.second.pp.recv.isSome ∨
        st.nodes[leader st]!.get!.second.pp.recv.isSome) :
    AbstractRelayedVote.CertAtLeader st.extra.second.pp.params
      (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2
        (next pcall crypto codec ctx0 st tr (some q)).nodes)) := by
  have hlenN := nextNodes_length pcall crypto codec ctx0 st tr (some q)
  obtain ⟨hN, -, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : (next pcall crypto codec ctx0 st tr (some q)).nodes =
      nextNodes crypto codec ctx0 pcall st tr (some q) := hN
  have hlen' : (next pcall crypto codec ctx0 st tr (some q)).nodes.length =
      st.nodes.length := by rw [hN]; exact hlenN
  obtain ⟨hk2, -, -⟩ :=
      not_broken_children crypto codec st tr ctx0 q d c l hs hlatch hb hd
  have hnr2 : ¬ AbstractRelayedVote.Retiring st.time
      (transition2 crypto codec tr ctx0 (some q)) := fun h' =>
      hnrs ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h')
  have hcs' := hcs
  rw [pNodeAt_local st tr d c l hb hd] at hcs'
  have hkeep : ∀ j, j < st.nodes.length → st.nodes[j]!.isSome →
      st.nodes[j]!.get!.second.pp.recv.isSome →
      (next pcall crypto codec ctx0 st tr (some q)).nodes[j]!.get!.second.pp.recv.isSome := by
    intro j hj hjs hr
    rcases nextNodes_getElem! pcall crypto codec ctx0 st tr (some q)
        j with he | ⟨c', l', hb', -, -, he⟩
    · rw [hN, he]; exact hr
    · rw [hN, he]
      rw [hb] at hb'; cases hb'
      exact vote_nextNodeLocal_recv _ _ _ _ _ _ _ _ _ hk2 hnr2 hctx hcs' hr
  have hcore : ∀ i, i < st.nodes.length →
      (next pcall crypto codec ctx0 st tr (some q)).nodes[i]!.isSome →
      (next pcall crypto codec ctx0 st tr (some q)).nodes[i]!.get!.second.pp.recv.isSome →
      (next pcall crypto codec ctx0 st tr (some q)).nodes[leader st]!.get!.second.pp.recv.isSome := by
    intro i hi hsome hr
    have hsome0 : st.nodes[i]!.isSome := by
      rw [hN, nextNodes_isSome] at hsome; exact hsome
    have viaC1 : st.nodes[i]!.get!.second.pp.recv.isSome →
        (next pcall crypto codec ctx0 st tr (some q)).nodes[leader st]!.get!.second.pp.recv.isSome :=
      fun h0 => hkeep _ hla.1 hla.2 (hC1 i ⟨hi, hsome0, h0⟩).2.2
    rcases nextNodes_getElem! pcall crypto codec ctx0 st tr (some q)
        i with he | ⟨c', l', hb', -, -, -⟩
    · rw [hN, he] at hr; exact viaC1 hr
    · rw [hb] at hb'
      simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
      obtain ⟨hdi, -, -⟩ := hb'
      subst hdi
      by_cases hdl : d = leader st
      · rw [← hdl]; exact hr
      · rcases hstep hdl hr with h0 | h0
        · exact viaC1 h0
        · exact hkeep _ hla.1 hla.2 h0
  have hlen1 : (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2
      (next pcall crypto codec ctx0 st tr (some q)).nodes)).length =
      st.nodes.length := by
    rw [← AbstractProtocol3.nodes1_spec, ← AbstractProtocol2Sum.nodes2_spec]
    exact hlen'
  have hld : AbstractRelayedVote.leaderOf st.extra.second.pp.params
      (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2
        (next pcall crypto codec ctx0 st tr (some q)).nodes)).length
      = leader st := by
    obtain ⟨-, -, -, -, -, hv, -, -, hl, -⟩ := hs
    unfold AbstractRelayedVote.leaderOf leader
    rw [hlen1, ← hv, ← hl]
  have hget : ∀ j : Nat, (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2
      (next pcall crypto codec ctx0 st tr (some q)).nodes))[j]! =
      Option.map (fun n : Node => n.second.pp)
        (next pcall crypto codec ctx0 st tr (some q)).nodes[j]! := by
    intro j; rw [getElem!_nodes1, getElem!_sumNodes2]
    cases (next pcall crypto codec ctx0 st tr (some q)).nodes[j]! <;> rfl
  intro ln hln i n hn hr
  rw [hld] at hln
  obtain ⟨-, hl2, rfl⟩ := honestNode_iff_get!.1 hln
  obtain ⟨hi1, hi2, rfl⟩ := honestNode_iff_get!.1 hn
  rw [hlen1] at hi1
  rw [hget] at hl2 hr ⊢
  cases hx : (next pcall crypto codec ctx0 st tr (some q)).nodes[i]! with
  | none => rw [hget, hx] at hi2; simp at hi2
  | some ni =>
    have key := hcore i hi1 (by rw [hx]; rfl)
      (by rw [hx] at hr; rw [hx]; simpa using hr)
    cases hy : (next pcall crypto codec ctx0 st tr (some q)).nodes[leader st]! with
    | none => rw [hy] at hl2; simp at hl2
    | some nl => rw [hy] at key; simpa using key

theorem childCertAtLeader_p_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hs : Sane st) (hlatch : LatchStep st tr) (hnrs : ¬ RetiringStep st tr)
    (hla : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome)
    (hctx : st.extra.second.p.ctxok = true)
    (hcs : AbstractRelayedVote.ContextStepOk (pcNodeAt st tr)
      (transition3 crypto codec tr ctx0 (some q)))
    (hC : CertAtLeaderPrecommit st)
    (hstep : d ≠ leader st →
      (next pcall crypto codec ctx0 st tr (some q)).nodes[d]!.get!.second.p.recv.isSome →
      st.nodes[d]!.get!.second.p.recv.isSome ∨
        st.nodes[leader st]!.get!.second.p.recv.isSome) :
    AbstractRelayedVote.CertAtLeader st.extra.second.p.params
      (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2
        (next pcall crypto codec ctx0 st tr (some q)).nodes)) := by
  have hlenN := nextNodes_length pcall crypto codec ctx0 st tr (some q)
  obtain ⟨hN, -, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : (next pcall crypto codec ctx0 st tr (some q)).nodes =
      nextNodes crypto codec ctx0 pcall st tr (some q) := hN
  have hlen' : (next pcall crypto codec ctx0 st tr (some q)).nodes.length =
      st.nodes.length := by rw [hN]; exact hlenN
  obtain ⟨-, hk2, -⟩ :=
      not_broken_children crypto codec st tr ctx0 q d c l hs hlatch hb hd
  have hnr2 : ¬ AbstractRelayedVote.Retiring st.time
      (transition3 crypto codec tr ctx0 (some q)) := fun h' =>
      hnrs ((transition3_retiring crypto codec tr ctx0 q d c l st hb).1 h')
  have hcs' := hcs
  rw [pcNodeAt_local st tr d c l hb hd] at hcs'
  have hkeep : ∀ j, j < st.nodes.length → st.nodes[j]!.isSome →
      st.nodes[j]!.get!.second.p.recv.isSome →
      (next pcall crypto codec ctx0 st tr (some q)).nodes[j]!.get!.second.p.recv.isSome := by
    intro j hj hjs hr
    rcases nextNodes_getElem! pcall crypto codec ctx0 st tr (some q)
        j with he | ⟨c', l', hb', -, -, he⟩
    · rw [hN, he]; exact hr
    · rw [hN, he]
      rw [hb] at hb'; cases hb'
      exact vote_nextNodeLocal_recv _ _ _ _ _ _ _ _ _ hk2 hnr2 hctx hcs' hr
  have hcore : ∀ i, i < st.nodes.length →
      (next pcall crypto codec ctx0 st tr (some q)).nodes[i]!.isSome →
      (next pcall crypto codec ctx0 st tr (some q)).nodes[i]!.get!.second.p.recv.isSome →
      (next pcall crypto codec ctx0 st tr (some q)).nodes[leader st]!.get!.second.p.recv.isSome := by
    intro i hi hsome hr
    have hsome0 : st.nodes[i]!.isSome := by
      rw [hN, nextNodes_isSome] at hsome; exact hsome
    have viaC1 : st.nodes[i]!.get!.second.p.recv.isSome →
        (next pcall crypto codec ctx0 st tr (some q)).nodes[leader st]!.get!.second.p.recv.isSome :=
      fun h0 => hkeep _ hla.1 hla.2 (hC i ⟨hi, hsome0, h0⟩).2.2
    rcases nextNodes_getElem! pcall crypto codec ctx0 st tr (some q)
        i with he | ⟨c', l', hb', -, -, -⟩
    · rw [hN, he] at hr; exact viaC1 hr
    · rw [hb] at hb'
      simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
      obtain ⟨hdi, -, -⟩ := hb'
      subst hdi
      by_cases hdl : d = leader st
      · rw [← hdl]; exact hr
      · rcases hstep hdl hr with h0 | h0
        · exact viaC1 h0
        · exact hkeep _ hla.1 hla.2 h0
  have hlen1 : (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2
      (next pcall crypto codec ctx0 st tr (some q)).nodes)).length =
      st.nodes.length := by
    rw [← AbstractProtocol3.nodes2_spec, ← AbstractProtocol2Sum.nodes2_spec]
    exact hlen'
  have hld : AbstractRelayedVote.leaderOf st.extra.second.p.params
      (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2
        (next pcall crypto codec ctx0 st tr (some q)).nodes)).length
      = leader st := by
    obtain ⟨-, -, -, -, -, -, hv, -, -, hl, -⟩ := hs
    unfold AbstractRelayedVote.leaderOf leader
    rw [hlen1, ← hv, ← hl]
  have hget : ∀ j : Nat, (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2
      (next pcall crypto codec ctx0 st tr (some q)).nodes))[j]! =
      Option.map (fun n : Node => n.second.p)
        (next pcall crypto codec ctx0 st tr (some q)).nodes[j]! := by
    intro j; rw [getElem!_nodes2, getElem!_sumNodes2]
    cases (next pcall crypto codec ctx0 st tr (some q)).nodes[j]! <;> rfl
  intro ln hln i n hn hr
  rw [hld] at hln
  obtain ⟨-, hl2, rfl⟩ := honestNode_iff_get!.1 hln
  obtain ⟨hi1, hi2, rfl⟩ := honestNode_iff_get!.1 hn
  rw [hlen1] at hi1
  rw [hget] at hl2 hr ⊢
  cases hx : (next pcall crypto codec ctx0 st tr (some q)).nodes[i]! with
  | none => rw [hget, hx] at hi2; simp at hi2
  | some ni =>
    have key := hcore i hi1 (by rw [hx]; rfl)
      (by rw [hx] at hr; rw [hx]; simpa using hr)
    cases hy : (next pcall crypto codec ctx0 st tr (some q)).nodes[leader st]! with
    | none => rw [hy] at hl2; simp at hl2
    | some nl => rw [hy] at key; simpa using key

theorem childCertAtLeader_c_next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hs : Sane st) (hlatch : LatchStep st tr) (hnrs : ¬ RetiringStep st tr)
    (hla : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome)
    (hctx : st.extra.second.c.ctxok = true)
    (hcs : AbstractRelayedVote.ContextStepOk (cNodeAt st tr)
      (transition4 crypto codec tr ctx0 (some q)))
    (hC : CertAtLeaderCommit st)
    (hstep : d ≠ leader st →
      (next pcall crypto codec ctx0 st tr (some q)).nodes[d]!.get!.second.c.recv.isSome →
      st.nodes[d]!.get!.second.c.recv.isSome ∨
        st.nodes[leader st]!.get!.second.c.recv.isSome) :
    AbstractRelayedVote.CertAtLeader st.extra.second.c.params
      (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2
        (next pcall crypto codec ctx0 st tr (some q)).nodes)) := by
  have hlenN := nextNodes_length pcall crypto codec ctx0 st tr (some q)
  obtain ⟨hN, -, -⟩ := next_nodes_extra pcall crypto codec ctx0 st tr (some q)
  replace hN : (next pcall crypto codec ctx0 st tr (some q)).nodes =
      nextNodes crypto codec ctx0 pcall st tr (some q) := hN
  have hlen' : (next pcall crypto codec ctx0 st tr (some q)).nodes.length =
      st.nodes.length := by rw [hN]; exact hlenN
  obtain ⟨-, -, hk2⟩ :=
      not_broken_children crypto codec st tr ctx0 q d c l hs hlatch hb hd
  have hnr2 : ¬ AbstractRelayedVote.Retiring st.time
      (transition4 crypto codec tr ctx0 (some q)) := fun h' =>
      hnrs ((transition4_retiring crypto codec tr ctx0 q d c l st hb).1 h')
  have hcs' := hcs
  rw [cNodeAt_local st tr d c l hb hd] at hcs'
  have hkeep : ∀ j, j < st.nodes.length → st.nodes[j]!.isSome →
      st.nodes[j]!.get!.second.c.recv.isSome →
      (next pcall crypto codec ctx0 st tr (some q)).nodes[j]!.get!.second.c.recv.isSome := by
    intro j hj hjs hr
    rcases nextNodes_getElem! pcall crypto codec ctx0 st tr (some q)
        j with he | ⟨c', l', hb', -, -, he⟩
    · rw [hN, he]; exact hr
    · rw [hN, he]
      rw [hb] at hb'; cases hb'
      exact vote_nextNodeLocal_recv _ _ _ _ _ _ _ _ _ hk2 hnr2 hctx hcs' hr
  have hcore : ∀ i, i < st.nodes.length →
      (next pcall crypto codec ctx0 st tr (some q)).nodes[i]!.isSome →
      (next pcall crypto codec ctx0 st tr (some q)).nodes[i]!.get!.second.c.recv.isSome →
      (next pcall crypto codec ctx0 st tr (some q)).nodes[leader st]!.get!.second.c.recv.isSome := by
    intro i hi hsome hr
    have hsome0 : st.nodes[i]!.isSome := by
      rw [hN, nextNodes_isSome] at hsome; exact hsome
    have viaC1 : st.nodes[i]!.get!.second.c.recv.isSome →
        (next pcall crypto codec ctx0 st tr (some q)).nodes[leader st]!.get!.second.c.recv.isSome :=
      fun h0 => hkeep _ hla.1 hla.2 (hC i ⟨hi, hsome0, h0⟩).2.2
    rcases nextNodes_getElem! pcall crypto codec ctx0 st tr (some q)
        i with he | ⟨c', l', hb', -, -, -⟩
    · rw [hN, he] at hr; exact viaC1 hr
    · rw [hb] at hb'
      simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
      obtain ⟨hdi, -, -⟩ := hb'
      subst hdi
      by_cases hdl : d = leader st
      · rw [← hdl]; exact hr
      · rcases hstep hdl hr with h0 | h0
        · exact viaC1 h0
        · exact hkeep _ hla.1 hla.2 h0
  have hlen1 : (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2
      (next pcall crypto codec ctx0 st tr (some q)).nodes)).length =
      st.nodes.length := by
    rw [← AbstractProtocol3.nodes3_spec, ← AbstractProtocol2Sum.nodes2_spec]
    exact hlen'
  have hld : AbstractRelayedVote.leaderOf st.extra.second.c.params
      (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2
        (next pcall crypto codec ctx0 st tr (some q)).nodes)).length
      = leader st := by
    obtain ⟨-, -, -, -, -, -, -, hv, -, -, hl, -⟩ := hs
    unfold AbstractRelayedVote.leaderOf leader
    rw [hlen1, ← hv, ← hl]
  have hget : ∀ j : Nat, (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2
      (next pcall crypto codec ctx0 st tr (some q)).nodes))[j]! =
      Option.map (fun n : Node => n.second.c)
        (next pcall crypto codec ctx0 st tr (some q)).nodes[j]! := by
    intro j; rw [getElem!_nodes3, getElem!_sumNodes2]
    cases (next pcall crypto codec ctx0 st tr (some q)).nodes[j]! <;> rfl
  intro ln hln i n hn hr
  rw [hld] at hln
  obtain ⟨-, hl2, rfl⟩ := honestNode_iff_get!.1 hln
  obtain ⟨hi1, hi2, rfl⟩ := honestNode_iff_get!.1 hn
  rw [hlen1] at hi1
  rw [hget] at hl2 hr ⊢
  cases hx : (next pcall crypto codec ctx0 st tr (some q)).nodes[i]! with
  | none => rw [hget, hx] at hi2; simp at hi2
  | some ni =>
    have key := hcore i hi1 (by rw [hx]; rfl)
      (by rw [hx] at hr; rw [hx]; simpa using hr)
    cases hy : (next pcall crypto codec ctx0 st tr (some q)).nodes[leader st]! with
    | none => rw [hy] at hl2; simp at hl2
    | some nl => rw [hy] at key; simpa using key

theorem certStep_pp {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hs : Sane st) (hlatch : LatchStep st tr) (hnrs : ¬ RetiringStep st tr)
    (hla : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome)
    (hctx : st.extra.second.pp.ctxok = true)
    (hcs : AbstractRelayedVote.ContextStepOk (pNodeAt st tr)
      (transition2 crypto codec tr ctx0 (some q)))
    (hq2 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.pp (codecP codec)) (codecP codec)
        (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.pp)
    (hps : st.extra.second.pp.pstable = true) :
    d ≠ leader st →
    (next (applyCodec pcall0 codec) crypto codec ctx0 st tr (some q)).nodes[d]!.get!.second.pp.recv.isSome →
    st.nodes[d]!.get!.second.pp.recv.isSome ∨
      st.nodes[leader st]!.get!.second.pp.recv.isSome := by
  intro hne hr
  obtain ⟨hN, -, -⟩ := next_nodes_extra (applyCodec pcall0 codec) crypto codec ctx0 st tr (some q)
  replace hN : (next (applyCodec pcall0 codec) crypto codec ctx0 st tr (some q)).nodes =
      nextNodes crypto codec ctx0 (applyCodec pcall0 codec) st tr (some q) := hN
  obtain ⟨hk2, -, -⟩ :=
      not_broken_children crypto codec st tr ctx0 q d c l hs hlatch hb hd
  have hnr2 : ¬ AbstractRelayedVote.Retiring st.time
      (transition2 crypto codec tr ctx0 (some q)) := fun h' =>
      hnrs ((transition2_retiring crypto codec tr ctx0 q d c l st hb).1 h')
  have hcs' := hcs
  rw [pNodeAt_local st tr d c l hb hd] at hcs'
  have hld : AbstractRelayedVote.leaderOf st.extra.second.pp.params st.nodes.length
      = leader st := by
    obtain ⟨-, -, -, -, -, hv, -, -, hl, -⟩ := hs
    unfold AbstractRelayedVote.leaderOf leader
    rw [← hv, ← hl]
  by_cases hr0 : st.nodes[d]!.get!.second.pp.recv.isSome
  · exact Or.inl hr0
  right
  rcases nextNodes_getElem! (applyCodec pcall0 codec) crypto codec ctx0 st tr (some q)
      d with he | ⟨c', l', hb', -, -, he⟩
  · rw [hN, he] at hr; exact absurd hr hr0
  rw [hb] at hb'; cases hb'
  rw [hN, he, Option.get!_some] at hr
  dsimp only at hr
  have hok : (st.extra.second.pp.ctxok &&
      ((st.extra.second.pp.ctxok && decide (AbstractRelayedVote.ContextStepOk
        st.nodes[d]!.get!.second.pp (transition2 crypto codec tr ctx0 (some q)))) ||
      (transition2 crypto codec tr ctx0 (some q)).abs.ctxok)) = true := by
    simp only [hctx, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl hcs'
  have hdd : ∀ d' ctx l'', (transition2 crypto codec tr ctx0 (some q)).base =
      .local_ d' ctx l'' → d' = d := by
    intro d' ctx l'' htb
    rw [transition2_local crypto codec tr ctx0 q d c l hb] at htb
    obtain ⟨l1, h1, -⟩ := sumLockstep2_local codec d
      (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
    rw [h1] at htb
    obtain ⟨l2, h2, -⟩ := lockstep1_local (AbstractProtocol2Sum.codec2 codec) d _ l1
    rw [h2] at htb
    cases htb; rfl
  rcases vote_nextNodeLocal_recv_char (applyCodec pcall0 codec).second.pp crypto
      (codecP codec) (computePrepareSend st.nodes) st.extra.second.pp
      st.nodes.length st.time (transition2 crypto codec tr ctx0 (some q))
      st.nodes[d]!.get!.second.pp hk2 hnr2 hok with
    h' | ⟨-, d', ctx, cr, src, lmsg, ps, htb, hacc, -⟩ |
      ⟨-, d', ctx, cr, src, lmsg, ps, htb, hacc, -⟩
  · rw [h'] at hr; exact absurd hr hr0
  · have h1 : d' = leader st := hld ▸ hacc.2.1.1
    exact absurd (hdd _ _ _ htb ▸ h1) hne
  · rcases hacc.2.1.2.2.1 with h1 | hfl
    · exact absurd (hdd _ _ _ htb ▸ (hld ▸ h1 : d' = leader st)) hne
    obtain ⟨n, hn⟩ := leaderHonest_state1 st hs hla
    have hfh : AbstractRelayedVote.FromLeaderHeld (pcall0.second.pp (codecP codec))
        (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)) := by
      have h := hq2
      unfold AbstractRelayedVote.QueryValidHelper at h
      repeat (first | exact h.2 | replace h := h.2)
    have hlen : (AbstractProtocol3.nodes1
        (AbstractProtocol2Sum.nodes2 st.nodes)).length = st.nodes.length := by
      rw [← AbstractProtocol3.nodes1_spec, ← AbstractProtocol2Sum.nodes2_spec]
    have hlen' : (AbstractProtocol3.state1 (AbstractProtocol2Sum.state2 st)).nodes.length
        = st.nodes.length := hlen
    have hnr := hfh hps n lmsg _ hn hacc.2.1.2.1 (by
      first | (rw [hlen']; exact hfl) | (erw [hlen']; exact hfl) | (rw [hlen]; exact hfl))
    rw [honestNode_iff_get!] at hn
    obtain ⟨-, -, hn⟩ := hn
    have hld1 : AbstractRelayedVote.leaderOf st.extra.second.pp.params
        (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 st.nodes)).length =
          leader st := by
      rw [hlen]; exact hld
    first | rw [hld1] at hn | erw [hld1] at hn
    change (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 st.nodes))[leader st]!.get!
      = n at hn
    rw [getElem!_nodes1, getElem!_sumNodes2] at hn
    rw [← hn] at hnr
    cases hx : st.nodes[leader st]! with
    | none => rw [hx] at hla; exact absurd hla.2 (by simp)
    | some v => rw [hx] at hnr; simpa [hx] using hnr

theorem certStep_p {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hs : Sane st) (hlatch : LatchStep st tr) (hnrs : ¬ RetiringStep st tr)
    (hla : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome)
    (hctx : st.extra.second.p.ctxok = true)
    (hcs : AbstractRelayedVote.ContextStepOk (pcNodeAt st tr)
      (transition3 crypto codec tr ctx0 (some q)))
    (hq2 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.p (codecPC codec)) (codecPC codec)
        (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.p)
    (hps : st.extra.second.p.pstable = true) :
    d ≠ leader st →
    (next (applyCodec pcall0 codec) crypto codec ctx0 st tr (some q)).nodes[d]!.get!.second.p.recv.isSome →
    st.nodes[d]!.get!.second.p.recv.isSome ∨
      st.nodes[leader st]!.get!.second.p.recv.isSome := by
  intro hne hr
  obtain ⟨hN, -, -⟩ := next_nodes_extra (applyCodec pcall0 codec) crypto codec ctx0 st tr (some q)
  replace hN : (next (applyCodec pcall0 codec) crypto codec ctx0 st tr (some q)).nodes =
      nextNodes crypto codec ctx0 (applyCodec pcall0 codec) st tr (some q) := hN
  obtain ⟨-, hk2, -⟩ :=
      not_broken_children crypto codec st tr ctx0 q d c l hs hlatch hb hd
  have hnr2 : ¬ AbstractRelayedVote.Retiring st.time
      (transition3 crypto codec tr ctx0 (some q)) := fun h' =>
      hnrs ((transition3_retiring crypto codec tr ctx0 q d c l st hb).1 h')
  have hcs' := hcs
  rw [pcNodeAt_local st tr d c l hb hd] at hcs'
  have hld : AbstractRelayedVote.leaderOf st.extra.second.p.params st.nodes.length
      = leader st := by
    obtain ⟨-, -, -, -, -, -, hv, -, -, hl, -⟩ := hs
    unfold AbstractRelayedVote.leaderOf leader
    rw [← hv, ← hl]
  by_cases hr0 : st.nodes[d]!.get!.second.p.recv.isSome
  · exact Or.inl hr0
  right
  rcases nextNodes_getElem! (applyCodec pcall0 codec) crypto codec ctx0 st tr (some q)
      d with he | ⟨c', l', hb', -, -, he⟩
  · rw [hN, he] at hr; exact absurd hr hr0
  rw [hb] at hb'; cases hb'
  rw [hN, he, Option.get!_some] at hr
  dsimp only at hr
  have hok : (st.extra.second.p.ctxok &&
      ((st.extra.second.p.ctxok && decide (AbstractRelayedVote.ContextStepOk
        st.nodes[d]!.get!.second.p (transition3 crypto codec tr ctx0 (some q)))) ||
      (transition3 crypto codec tr ctx0 (some q)).abs.ctxok)) = true := by
    simp only [hctx, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl hcs'
  have hdd : ∀ d' ctx l'', (transition3 crypto codec tr ctx0 (some q)).base =
      .local_ d' ctx l'' → d' = d := by
    intro d' ctx l'' htb
    rw [transition3_local crypto codec tr ctx0 q d c l hb] at htb
    obtain ⟨l1, h1, -⟩ := sumLockstep2_local codec d
      (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
    rw [h1] at htb
    obtain ⟨l2, h2, -⟩ := lockstep2_local (AbstractProtocol2Sum.codec2 codec) d _ l1
    rw [h2] at htb
    cases htb; rfl
  rcases vote_nextNodeLocal_recv_char (applyCodec pcall0 codec).second.p crypto
      (codecPC codec) (computePrecommitSend st.nodes) st.extra.second.p
      st.nodes.length st.time (transition3 crypto codec tr ctx0 (some q))
      st.nodes[d]!.get!.second.p hk2 hnr2 hok with
    h' | ⟨-, d', ctx, cr, src, lmsg, ps, htb, hacc, -⟩ |
      ⟨-, d', ctx, cr, src, lmsg, ps, htb, hacc, -⟩
  · rw [h'] at hr; exact absurd hr hr0
  · have h1 : d' = leader st := hld ▸ hacc.2.1.1
    exact absurd (hdd _ _ _ htb ▸ h1) hne
  · rcases hacc.2.1.2.2.1 with h1 | hfl
    · exact absurd (hdd _ _ _ htb ▸ (hld ▸ h1 : d' = leader st)) hne
    obtain ⟨n, hn⟩ := leaderHonest_state2 st hs hla
    have hfh : AbstractRelayedVote.FromLeaderHeld (pcall0.second.p (codecPC codec))
        (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)) := by
      have h := hq2
      unfold AbstractRelayedVote.QueryValidHelper at h
      repeat (first | exact h.2 | replace h := h.2)
    have hlen : (AbstractProtocol3.nodes2
        (AbstractProtocol2Sum.nodes2 st.nodes)).length = st.nodes.length := by
      rw [← AbstractProtocol3.nodes2_spec, ← AbstractProtocol2Sum.nodes2_spec]
    have hlen' : (AbstractProtocol3.state2 (AbstractProtocol2Sum.state2 st)).nodes.length
        = st.nodes.length := hlen
    have hnr := hfh hps n lmsg _ hn hacc.2.1.2.1 (by
      first | (rw [hlen']; exact hfl) | (erw [hlen']; exact hfl) | (rw [hlen]; exact hfl))
    rw [honestNode_iff_get!] at hn
    obtain ⟨-, -, hn⟩ := hn
    have hld1 : AbstractRelayedVote.leaderOf st.extra.second.p.params
        (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 st.nodes)).length =
          leader st := by
      rw [hlen]; exact hld
    first | rw [hld1] at hn | erw [hld1] at hn
    change (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 st.nodes))[leader st]!.get!
      = n at hn
    rw [getElem!_nodes2, getElem!_sumNodes2] at hn
    rw [← hn] at hnr
    cases hx : st.nodes[leader st]! with
    | none => rw [hx] at hla; exact absurd hla.2 (by simp)
    | some v => rw [hx] at hnr; simpa [hx] using hnr

theorem certStep_c {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hs : Sane st) (hlatch : LatchStep st tr) (hnrs : ¬ RetiringStep st tr)
    (hla : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome)
    (hctx : st.extra.second.c.ctxok = true)
    (hcs : AbstractRelayedVote.ContextStepOk (cNodeAt st tr)
      (transition4 crypto codec tr ctx0 (some q)))
    (hq2 : AbstractRelayedVote.QueryValidHelper
        (pcall0.second.c (codecC codec)) (codecC codec)
        (AbstractProtocol3.state3 (AbstractProtocol2Sum.state2 st)) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.second.c)
    (hps : st.extra.second.c.pstable = true) :
    d ≠ leader st →
    (next (applyCodec pcall0 codec) crypto codec ctx0 st tr (some q)).nodes[d]!.get!.second.c.recv.isSome →
    st.nodes[d]!.get!.second.c.recv.isSome ∨
      st.nodes[leader st]!.get!.second.c.recv.isSome := by
  intro hne hr
  obtain ⟨hN, -, -⟩ := next_nodes_extra (applyCodec pcall0 codec) crypto codec ctx0 st tr (some q)
  replace hN : (next (applyCodec pcall0 codec) crypto codec ctx0 st tr (some q)).nodes =
      nextNodes crypto codec ctx0 (applyCodec pcall0 codec) st tr (some q) := hN
  obtain ⟨-, -, hk2⟩ :=
      not_broken_children crypto codec st tr ctx0 q d c l hs hlatch hb hd
  have hnr2 : ¬ AbstractRelayedVote.Retiring st.time
      (transition4 crypto codec tr ctx0 (some q)) := fun h' =>
      hnrs ((transition4_retiring crypto codec tr ctx0 q d c l st hb).1 h')
  have hcs' := hcs
  rw [cNodeAt_local st tr d c l hb hd] at hcs'
  have hld : AbstractRelayedVote.leaderOf st.extra.second.c.params st.nodes.length
      = leader st := by
    obtain ⟨-, -, -, -, -, -, -, hv, -, -, hl, -⟩ := hs
    unfold AbstractRelayedVote.leaderOf leader
    rw [← hv, ← hl]
  by_cases hr0 : st.nodes[d]!.get!.second.c.recv.isSome
  · exact Or.inl hr0
  right
  rcases nextNodes_getElem! (applyCodec pcall0 codec) crypto codec ctx0 st tr (some q)
      d with he | ⟨c', l', hb', -, -, he⟩
  · rw [hN, he] at hr; exact absurd hr hr0
  rw [hb] at hb'; cases hb'
  rw [hN, he, Option.get!_some] at hr
  dsimp only at hr
  have hok : (st.extra.second.c.ctxok &&
      ((st.extra.second.c.ctxok && decide (AbstractRelayedVote.ContextStepOk
        st.nodes[d]!.get!.second.c (transition4 crypto codec tr ctx0 (some q)))) ||
      (transition4 crypto codec tr ctx0 (some q)).abs.ctxok)) = true := by
    simp only [hctx, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl hcs'
  have hdd : ∀ d' ctx l'', (transition4 crypto codec tr ctx0 (some q)).base =
      .local_ d' ctx l'' → d' = d := by
    intro d' ctx l'' htb
    rw [transition4_local crypto codec tr ctx0 q d c l hb] at htb
    obtain ⟨l1, h1, -⟩ := sumLockstep2_local codec d
      (HotStuffRoundImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
    rw [h1] at htb
    obtain ⟨l2, h2, -⟩ := lockstep3_local (AbstractProtocol2Sum.codec2 codec) d _ l1
    rw [h2] at htb
    cases htb; rfl
  rcases vote_nextNodeLocal_recv_char (applyCodec pcall0 codec).second.c crypto
      (codecC codec) (computeCommitSend st.nodes) st.extra.second.c
      st.nodes.length st.time (transition4 crypto codec tr ctx0 (some q))
      st.nodes[d]!.get!.second.c hk2 hnr2 hok with
    h' | ⟨-, d', ctx, cr, src, lmsg, ps, htb, hacc, -⟩ |
      ⟨-, d', ctx, cr, src, lmsg, ps, htb, hacc, -⟩
  · rw [h'] at hr; exact absurd hr hr0
  · have h1 : d' = leader st := hld ▸ hacc.2.1.1
    exact absurd (hdd _ _ _ htb ▸ h1) hne
  · rcases hacc.2.1.2.2.1 with h1 | hfl
    · exact absurd (hdd _ _ _ htb ▸ (hld ▸ h1 : d' = leader st)) hne
    obtain ⟨n, hn⟩ := leaderHonest_state3 st hs hla
    have hfh : AbstractRelayedVote.FromLeaderHeld (pcall0.second.c (codecC codec))
        (AbstractProtocol3.state3 (AbstractProtocol2Sum.state2 st)) := by
      have h := hq2
      unfold AbstractRelayedVote.QueryValidHelper at h
      repeat (first | exact h.2 | replace h := h.2)
    have hlen : (AbstractProtocol3.nodes3
        (AbstractProtocol2Sum.nodes2 st.nodes)).length = st.nodes.length := by
      rw [← AbstractProtocol3.nodes3_spec, ← AbstractProtocol2Sum.nodes2_spec]
    have hlen' : (AbstractProtocol3.state3 (AbstractProtocol2Sum.state2 st)).nodes.length
        = st.nodes.length := hlen
    have hnr := hfh hps n lmsg _ hn hacc.2.1.2.1 (by
      first | (rw [hlen']; exact hfl) | (erw [hlen']; exact hfl) | (rw [hlen]; exact hfl))
    rw [honestNode_iff_get!] at hn
    obtain ⟨-, -, hn⟩ := hn
    have hld1 : AbstractRelayedVote.leaderOf st.extra.second.c.params
        (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st.nodes)).length =
          leader st := by
      rw [hlen]; exact hld
    first | rw [hld1] at hn | erw [hld1] at hn
    change (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st.nodes))[leader st]!.get!
      = n at hn
    rw [getElem!_nodes3, getElem!_sumNodes2] at hn
    rw [← hn] at hnr
    cases hx : st.nodes[leader st]! with
    | none => rw [hx] at hla; exact absurd hla.2 (by simp)
    | some v => rw [hx] at hnr; simpa [hx] using hnr

theorem childrenCertAtLeader_local {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce) (q : Query)
    (d : Nat) (c : HotStuffRoundAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hs : Sane st) (hlatch : LatchStep st tr) (hnrs : ¬ RetiringStep st tr)
    (hla : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome)
    (hctx : st.extra.second.pp.ctxok = true ∧ st.extra.second.p.ctxok = true ∧
      st.extra.second.c.ctxok = true)
    (hcs : AbstractRelayedVote.ContextStepOk (pNodeAt st tr)
        (transition2 crypto codec tr ctx0 (some q)) ∧
      AbstractRelayedVote.ContextStepOk (pcNodeAt st tr)
        (transition3 crypto codec tr ctx0 (some q)) ∧
      AbstractRelayedVote.ContextStepOk (cNodeAt st tr)
        (transition4 crypto codec tr ctx0 (some q)))
    (hC : CertAtLeaderPrepare st ∧ CertAtLeaderPrecommit st ∧
      CertAtLeaderCommit st)
    (hstep : d ≠ leader st →
      ((next pcall crypto codec ctx0 st tr (some q)).nodes[d]!.get!.second.pp.recv.isSome →
        st.nodes[d]!.get!.second.pp.recv.isSome ∨
          st.nodes[leader st]!.get!.second.pp.recv.isSome) ∧
      ((next pcall crypto codec ctx0 st tr (some q)).nodes[d]!.get!.second.p.recv.isSome →
        st.nodes[d]!.get!.second.p.recv.isSome ∨
          st.nodes[leader st]!.get!.second.p.recv.isSome) ∧
      ((next pcall crypto codec ctx0 st tr (some q)).nodes[d]!.get!.second.c.recv.isSome →
        st.nodes[d]!.get!.second.c.recv.isSome ∨
          st.nodes[leader st]!.get!.second.c.recv.isSome)) :
    ChildrenCertAtLeader st (next pcall crypto codec ctx0 st tr (some q)).nodes :=
  ⟨childCertAtLeader_pp_next pcall crypto codec ctx0 st tr q d c l hb hd hs hlatch
      hnrs hla hctx.1 hcs.1 hC.1 (fun h => (hstep h).1),
    childCertAtLeader_p_next pcall crypto codec ctx0 st tr q d c l hb hd hs hlatch
      hnrs hla hctx.2.1 hcs.2.1 hC.2.1 (fun h => (hstep h).2.1),
    childCertAtLeader_c_next pcall crypto codec ctx0 st tr q d c l hb hd hs hlatch
      hnrs hla hctx.2.2 hcs.2.2 hC.2.2 (fun h => (hstep h).2.2)⟩

theorem voteDeadlineReadyNext_holds {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) :
    VoteDeadlineReadyNext pcall0 crypto codec st tr qy := by
  intro d c l q hb hd hq hs hlatch hnrs hla hpp hp hc c2 c3 c4
    p2 p3 p4 h7l _ _
  subst hq
  exact ⟨voteDeadline_pp_next _ crypto codec _ st tr q d c l hb hd hs hlatch hnrs
      ⟨hla.1, hla.2.1⟩ hpp c2 h7l.2.2.2.2.2.1 p2,
    voteDeadline_p_next _ crypto codec _ st tr q d c l hb hd hs hlatch hnrs
      ⟨hla.1, hla.2.1⟩ hp c3 h7l.2.2.2.2.2.2.1 p3,
    voteDeadline_c_next _ crypto codec _ st tr q d c l hb hd hs hlatch hnrs
      ⟨hla.1, hla.2.1⟩ hc c4 h7l.2.2.2.2.2.2.2.1 p4⟩

theorem childrenCertNext_holds {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) :
    ChildrenCertNext pcall0 crypto codec st tr qy := by
  intro d c l q hb hd hq hs hlatch hnrs hla hpp hp hc c2 c3 c4
    hC1 hC2 hC3 hqv hps2 hps3 hps4
  subst hq
  obtain ⟨q', hq', -, hq2, hq3, hq4⟩ :=
    queryOk_dest pcall0 crypto [] codec st tr (some q) d c l hqv hb hd
  cases hq'
  exact childrenCertAtLeader_local _ crypto codec _ st tr q d c l hb hd hs hlatch
    hnrs ⟨hla.1, hla.2.1⟩ ⟨hpp, hp, hc⟩ ⟨c2, c3, c4⟩ ⟨hC1, hC2, hC3⟩
    (fun hne => ⟨certStep_pp pcall0 crypto codec _ st tr q d c l hb hd hs hlatch
        hnrs ⟨hla.1, hla.2.1⟩ hpp c2 hq2 hps2 hne,
      certStep_p pcall0 crypto codec _ st tr q d c l hb hd hs hlatch
        hnrs ⟨hla.1, hla.2.1⟩ hp c3 hq3 hps3 hne,
      certStep_c pcall0 crypto codec _ st tr q d c l hb hd hs hlatch
        hnrs ⟨hla.1, hla.2.1⟩ hc c4 hq4 hps4 hne⟩)

end HotStuffRoundRestriction
