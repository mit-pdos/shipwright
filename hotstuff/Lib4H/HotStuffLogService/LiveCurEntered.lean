import Lib4H.HotStuffLogService.LiveGap

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveCurEntered

open LiveInvarNoGap LiveGap

def GapClosedStepAbove {Private Nonce : Type}
    (pcall : AbstractChain.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : AbstractChain.State Private)
    (tr : AbstractChain.Transition Private Nonce) (id : NodeID)
    (node : AbstractChain.Node) (b : View) : Prop :=
  match tr.base with
  | .local_ dest ctx l =>
    dest = id → ∀ u, b ≤ u →
      ((((AbstractChain.nextNodeLocal pcall crypto st node tr).views u).commit).isSome
          = true ∨
        ((AbstractChain.nextNodeLocal pcall crypto st node tr).views u).changed
          = true) →
      ¬ (((node.views u).commit).isSome = true ∨ (node.views u).changed = true) →
      ∃ u', u < u' ∧ AbstractChain.SeesInterrupt pcall ctx l u' ∧
        (AbstractChain.interruptEntry (ctx.interrupt ()) u').isSome = true
  | .global _ => True

theorem nodeGapFrom_nextNode_above {Private Nonce : Type}
    (pcall : AbstractChain.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : AbstractChain.State Private)
    (tr : AbstractChain.Transition Private Nonce) (id : NodeID)
    (node : AbstractChain.Node) (b : View) (hpre : NodeGapFrom node b)
    (hgc : GapClosedStepAbove pcall crypto st tr id node b) :
    NodeGapFrom (AbstractChain.nextNode pcall crypto st tr id node) b := by
  unfold AbstractChain.nextNode
  cases hb : tr.base with
  | global g => exact hpre
  | local_ dest ctx l =>
    dsimp only
    split_ifs with hd
    · intro u hbu hu
      have hgc' := hgc
      unfold GapClosedStepAbove at hgc'
      simp only [hb] at hgc'
      have hviews : ∀ w,
          (AbstractChain.nextNodeLocal pcall crypto st node tr).views w =
            AbstractChain.nextViewNode pcall crypto st node.time tr w
              (node.views w) := by
        intro w
        simp only [AbstractChain.nextNodeLocal, hb]
      by_cases hp : (((node.views u).commit).isSome = true ∨
          (node.views u).changed = true)
      · obtain ⟨u', hlt, he⟩ := hpre u hbu hp
        exact ⟨u', hlt, by
          rw [hviews, nvn_entry_keep _ _ _ _ _ _ _ he]; exact he⟩
      · obtain ⟨u', hlt, hs, he⟩ := hgc' hd.1.symm u hbu hu hp
        exact ⟨u', hlt, by
          rw [hviews]
          exact nvn_entry_of_interrupt _ _ _ _ _ _ _ hb hs he⟩
    · exact hpre

theorem sees_of_msgView {Private Nonce : Type}
    (pcall : AbstractChain.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (tr : AbstractChain.Transition Private Nonce)
    {id : NodeID} {ctx : ChainAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ id ctx l) {msg : Runtime.Message}
    {sigs : List Signature} {u w : View}
    (hev : EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs)
    (hmv : AbstractChain.msgViewOf pcall (.message msg sigs) = some u)
    (hne : w ≠ u) (hw : w = u + 1 ∨ w = ctx.curView ()) :
    AbstractChain.SeesInterrupt pcall ctx l w := by
  rw [hb] at hev
  cases l with
  | interrupt => simp [EnumeratedNetwork.transitionEvent] at hev
  | timeout t => simp [EnumeratedNetwork.transitionEvent] at hev
  | message a src m ps =>
    simp only [EnumeratedNetwork.transitionEvent] at hev
    injection hev with h1 h2
    subst h1
    simp only [AbstractChain.msgViewOf] at hmv
    simp [AbstractChain.SeesInterrupt, hmv, hne, hw]

theorem readings_stay {M CS : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M CS CL)) (evt : Event) (q : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ) (u : View)
    (hc : ∀ v c val, q.first.first.nowCommit
      (HotStuffLogServiceImplementation.readings wf codec evt q
        chk).chainReads =
        some (v, c, val) → v = u)
    (hv : ∀ v p pl, q.first.first.nowViewChangeCertificate
      (HotStuffLogServiceImplementation.readings wf codec evt q
        chk).chainReads =
        some (v, p, pl) → v = u)
    (he : ∀ v p, q.first.first.nowEnterView
      (HotStuffLogServiceImplementation.readings wf codec evt q
        chk).chainReads =
        some (v, p) → v = u)
    (hcv : u + 1 ≤ q.first.second.curView ()) :
    (HotStuffLogServiceImplementation.readings wf codec evt q chk).pview =
        q.first.second.curView () ∧
    (HotStuffLogServiceImplementation.readings wf codec evt q chk).pentry =
        q.first.second.entryProof (q.first.second.curView ()) := by
  have h1 : ¬ (q.first.second.curView () < u + 1) := Nat.not_lt.mpr hcv
  have h2 : ¬ (q.first.second.curView () < u) :=
    Nat.not_lt.mpr (Nat.le_trans (Nat.le_succ u) hcv)
  simp only [HotStuffLogServiceImplementation.readings] at hc hv he ⊢
  generalize q.first.first.nowCommit _ = C at hc ⊢
  generalize q.first.first.nowViewChangeCertificate _ = V at hv ⊢
  generalize q.first.first.nowEnterView _ = E at he ⊢
  rcases C with _ | ⟨v, c, val⟩
  all_goals rcases V with _ | ⟨v', p, pl⟩
  all_goals rcases E with _ | ⟨v'', p'⟩
  all_goals (try obtain rfl := hc _ _ _ rfl)
  all_goals (try obtain rfl := hv _ _ _ rfl)
  all_goals (try obtain rfl := he _ _ rfl)
  all_goals simp [Option.filter, h1, h2]

theorem cs_entryProof_cur {P2 : Type} {S : AbstractChainState.State P2} {id : NodeID}
    {evt : Event} {q : ChainStateAPI.Query} {nd : AbstractChainState.Node}
    (hn : HonestNode S.nodes id nd) (h : AbstractChainState.QueryValid S id evt q) :
    (q.entryProof (q.curView ())).isSome = true := by
  unfold AbstractChainState.QueryValid ifHonest at h
  have e : S.nodes[id]? = some (some nd) := hn
  rw [e] at h
  rw [h.2.1, h.1]
  simp [AbstractChainState.entryProof]

def EdgeGapClosedAbove {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) (b : View) : Prop :=
  ∀ id node, HonestNode st.nodes id node →
    GapClosedStepAbove (chainPC pcall0 codec) crypto (chainSt st)
      (InvarCover.chainTr wf crypto codec st tr qy) id node.first.first b

theorem edgeGapClosedAbove_of_query {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) (b : View)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy) :
    EdgeGapClosedAbove wf pcall0 crypto codec st tr qy b := by
  intro id node hn
  unfold GapClosedStepAbove
  cases hb : (InvarCover.chainTr wf crypto codec st tr qy).base with
  | global g => trivial
  | local_ dest cctx lC =>
    dsimp only
    intro hd u hbu h1 h0
    subst hd
    obtain ⟨q, trctx, l0, hq, htb, hcc, hlC, -, hchq, hcsq⟩ :=
      InvarCover.chain_step_ctx wf pcall0 crypto codec st tr qy hqv hn hb
    have hsees := seesNext_of_new _ _ _ _ _ hb u h1 h0
    obtain ⟨msg, sigs, hev, hmv, hstep⟩ := step_of_new _ _ _ _ _ hb u h1 h0
    have hev0 := hev
    rw [hev] at hstep
    have hevJ : EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs := by
      rw [hb] at hev; rw [htb]; exact InvarCover.LStep.event' hlC dest dest _ trctx hev
    obtain ⟨hcom, -, -, hen, hvc, -⟩ :=
      hchq.1 node.first.first (honest_nodes1 (honest_nodes1 hn))
    rw [hevJ] at hcom hen hvc
    subst hcc
    have hmvu : ∀ v, AbstractChain.msgViewOf (chainPC pcall0 codec)
        (.message msg sigs) = some v → v = u := by
      intro v h
      simp only [AbstractChain.msgViewOf] at h
      rw [hmv] at h
      exact (Option.some.inj h).symm
    have hmv' : AbstractChain.msgViewOf (chainPC pcall0 codec)
        (.message msg sigs) = some u := hmv
    by_cases hcv : q.first.second.curView () < u + 1
    · obtain ⟨hpe, hent⟩ := readings_enter wf codec _ q _ u
        (fun v c val h => hmvu v ((hcom _).2 v c val h).1)
        (fun v p pl h => hmvu v ((hvc _).2 v p pl h).1)
        (by
          rcases hstep with h | h
          · exact Or.inl ((hcom _).1.mpr ⟨u, hmv', h⟩)
          · exact Or.inr ((hvc _).1.mpr ⟨u, hmv', h⟩))
        hcv
      refine ⟨u + 1, Nat.lt_succ_self u, hsees, ?_⟩
      have := interruptEntry_pview wf codec _ q _ hent
      rw [hpe] at this
      exact this
    · have hcv' : u + 1 ≤ q.first.second.curView () := Nat.not_lt.mp hcv
      obtain ⟨hpv, hpe⟩ := readings_stay wf codec _ q _ u
        (fun v c val h => hmvu v ((hcom _).2 v c val h).1)
        (fun v p pl h => hmvu v ((hvc _).2 v p pl h).1)
        (fun v p h => hmvu v ((hen _).2 v p h).1) hcv'
      have hent : (HotStuffLogServiceImplementation.readings wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q
          trctx.checkRequest).pentry.isSome = true := by
        rw [hpe]; exact cs_entryProof_cur (honest_nodes2 (honest_nodes1 hn)) hcsq
      have hlt : u < q.first.second.curView () :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self u) hcv'
      have hie := interruptEntry_pview wf codec _ q _ hent
      rw [hpv] at hie
      refine ⟨q.first.second.curView (), hlt, ?_, hie⟩
      exact sees_of_msgView _ crypto _ hb hev0 hmv' (Nat.ne_of_gt hlt) (Or.inr rfl)

theorem chainNoGapFrom_next_above {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) (b : View)
    (h : ChainNoGapFrom st b)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy) :
    ChainNoGapFrom (nextState wf pcall0 crypto codec st tr qy) b := by
  have hgc := edgeGapClosedAbove_of_query wf pcall0 crypto codec st tr qy b hqv
  intro id node' hn'
  obtain ⟨node, hn, e | ⟨e1, -⟩⟩ :=
    InvarCover.nextState_honest wf pcall0 crypto codec st tr qy hn'
  · subst e; exact h id _ hn
  · rw [e1]
    exact nodeGapFrom_nextNode_above _ _ _ _ id _ b (h id node hn) (hgc id node hn)

end LiveCurEntered

end HotStuffLogServiceRestriction
