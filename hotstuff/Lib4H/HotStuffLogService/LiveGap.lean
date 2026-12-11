import Lib4H.HotStuffLogService.LiveInvarNoGap

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveGap

open LiveInvarNoGap

def NodeGapFrom (node : AbstractChain.Node) (b : View) : Prop :=
  ∀ u, b ≤ u →
    (((node.views u).commit).isSome = true ∨ (node.views u).changed = true) →
    ∃ u', u < u' ∧ ((node.views u').entry).isSome = true

theorem seesNext_of_new {Private Nonce : Type}
    (pcall : AbstractChain.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : AbstractChain.State Private)
    (tr : AbstractChain.Transition Private Nonce) (node : AbstractChain.Node)
    {id : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ id ctx l) (u : View)
    (h1 : ((((AbstractChain.nextNodeLocal pcall crypto st node tr).views u).commit).isSome
          = true ∨
        ((AbstractChain.nextNodeLocal pcall crypto st node tr).views u).changed
          = true))
    (h0 : ¬ (((node.views u).commit).isSome = true ∨ (node.views u).changed = true)) :
    AbstractChain.SeesInterrupt pcall ctx l (u + 1) := by
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  simp only [not_or, Bool.not_eq_true, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none] at h0
  obtain ⟨hc0, hv0⟩ := h0
  cases l with
  | interrupt =>
    simp [AbstractChain.nextNodeLocal, AbstractChain.nextViewNode,
      EnumeratedNetwork.transitionEvent, AbstractChain.ViewChangeStep,
      AbstractChain.commitCert, hc0, hv0] at h1
  | timeout t =>
    simp [AbstractChain.nextNodeLocal, AbstractChain.nextViewNode,
      EnumeratedNetwork.transitionEvent, AbstractChain.ViewChangeStep,
      AbstractChain.commitCert, hc0, hv0] at h1
  | message a src msg presigs =>
    have hmv : pcall.msgView msg = some u := by
      rcases h1 with h1 | h1
      · simp only [AbstractChain.nextNodeLocal, AbstractChain.nextViewNode,
          EnumeratedNetwork.transitionEvent, hc0] at h1
        split_ifs at h1 with hcs
        · simp only [AbstractChain.commitCert] at h1
          split_ifs at h1 with hm
          · exact hm
          all_goals simp at h1
        · simp at h1
      · have h2 := viewChangeStep_of_changed pcall crypto st ⟨_, abs⟩ node rfl u
          h1 hv0
        simp only [AbstractChain.ViewChangeStep,
          EnumeratedNetwork.transitionEvent] at h2
        exact h2.1
    simp [AbstractChain.SeesInterrupt, hmv]

theorem interruptEntry_pview {M CS : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M CS CL)) (evt : Event) (q : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (hp : (HotStuffLogServiceImplementation.readings wf codec evt q
      chk).pentry.isSome = true) :
    (AbstractChain.interruptEntry
      (HotStuffLogServiceImplementation.chainInterrupt
        (HotStuffLogServiceImplementation.readings wf codec evt q chk))
      (HotStuffLogServiceImplementation.readings wf codec evt q
        chk).pview).isSome = true := by
  have hprop := @InvarCover.proposal_pview M CS wf codec evt q chk
  generalize HotStuffLogServiceImplementation.readings wf codec evt q chk = r
    at *
  unfold HotStuffLogServiceImplementation.chainInterrupt
  cases hpr : r.proposal with
  | some x =>
    obtain ⟨v, b, qc, e, k⟩ := x
    have hv := hprop hpr
    simp only at hv
    simp [AbstractChain.interruptEntry, hv]
  | none =>
    cases he : r.pentry with
    | none => rw [he] at hp; simp at hp
    | some e => simp [AbstractChain.interruptEntry]

def ChainNoGapFrom {P1 P2 : Type} (st : State P1 P2) (b : View) : Prop :=
  ∀ id node, HonestNode st.nodes id node → NodeGapFrom node.first.first b

theorem chainNoGapFrom_init {M CS P1 P2 : Type}
    {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) (b : View) : ChainNoGapFrom st b :=
  fun id node hn u _ hu => chainNoGap_init hi id node hn u hu

theorem readings_enter {M CS : Type} (wf : Runtime.Message → Bool)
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
    (hs : (q.first.first.nowCommit
      (HotStuffLogServiceImplementation.readings wf codec evt q
        chk).chainReads).isSome =
        true ∨
      (q.first.first.nowViewChangeCertificate
      (HotStuffLogServiceImplementation.readings wf codec evt q
        chk).chainReads).isSome =
        true)
    (hcv : q.first.second.curView () < u + 1) :
    (HotStuffLogServiceImplementation.readings wf codec evt q chk).pview =
      u + 1 ∧
    (HotStuffLogServiceImplementation.readings wf codec evt q
      chk).pentry.isSome =
      true := by
  simp only [HotStuffLogServiceImplementation.readings] at hc hv hs ⊢
  generalize q.first.first.nowCommit _ = C at hc hs ⊢
  generalize q.first.first.nowViewChangeCertificate _ = V at hv hs ⊢
  rcases C with _ | ⟨v, c, val⟩
  · rcases V with _ | ⟨v, p, pl⟩
    · simp at hs
    · obtain rfl := hv v p pl rfl
      simp [Option.filter, hcv]
  · obtain rfl := hc v c val rfl
    simp [Option.filter, hcv]
theorem step_of_new {Private Nonce : Type}
    (pcall : AbstractChain.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : AbstractChain.State Private)
    (tr : AbstractChain.Transition Private Nonce) (node : AbstractChain.Node)
    {id : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ id ctx l) (u : View)
    (h1 : ((((AbstractChain.nextNodeLocal pcall crypto st node tr).views u).commit).isSome
          = true ∨
        ((AbstractChain.nextNodeLocal pcall crypto st node tr).views u).changed
          = true))
    (h0 : ¬ (((node.views u).commit).isSome = true ∨ (node.views u).changed = true)) :
    ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs ∧
      pcall.msgView msg = some u ∧
      (AbstractChain.CommitStep pcall st.extra ctx.toReads (node.views u) id
          (EnumeratedNetwork.transitionEvent crypto tr.base) u ∨
        AbstractChain.ViewChangeStep pcall st.extra.priv ctx.toReads id
          (EnumeratedNetwork.transitionEvent crypto tr.base) u) := by
  have hstep : AbstractChain.CommitStep pcall st.extra ctx.toReads (node.views u) id
          (EnumeratedNetwork.transitionEvent crypto tr.base) u ∨
        AbstractChain.ViewChangeStep pcall st.extra.priv ctx.toReads id
          (EnumeratedNetwork.transitionEvent crypto tr.base) u := by
    have h0' := h0
    simp only [not_or, Bool.not_eq_true, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at h0'
    rcases h1 with h1 | h1
    · left
      by_contra hcs
      obtain ⟨base, abs⟩ := tr
      simp only at hb
      subst hb
      simp only [AbstractChain.nextNodeLocal, AbstractChain.nextViewNode, h0'.1,
        hcs] at h1
      simp at h1
    · right
      have := viewChangeStep_of_changed pcall crypto st tr node hb u h1 h0'.2
      rw [hb] at this ⊢
      exact this
  have hsees := seesNext_of_new pcall crypto st tr node hb u h1 h0
  rw [hb] at hstep ⊢
  cases l with
  | interrupt =>
    simp [AbstractChain.SeesInterrupt] at hsees
    rcases hstep with h | h
    · simp [AbstractChain.CommitStep, AbstractChain.commitCert,
        EnumeratedNetwork.transitionEvent] at h
    · simp [AbstractChain.ViewChangeStep, EnumeratedNetwork.transitionEvent] at h
  | timeout t => simp [AbstractChain.SeesInterrupt] at hsees
  | message a src msg presigs =>
    refine ⟨msg, _, rfl, ?_, hstep⟩
    rcases hstep with h | h
    · obtain ⟨-, -, ⟨qc, hqc, -⟩, -⟩ := h
      simp only [AbstractChain.commitCert, EnumeratedNetwork.transitionEvent] at hqc
      split_ifs at hqc with hm
      · exact hm
    · simp only [AbstractChain.ViewChangeStep, EnumeratedNetwork.transitionEvent] at h
      exact h.1
def CurEnteredFrom {P1 P2 : Type} (st : State P1 P2) (b : View) : Prop :=
  ∀ id node, HonestNode st.nodes id node → b < node.first.second.curView →
    ∃ u', node.first.second.curView ≤ u' ∧
      ((node.first.first.views u').entry).isSome = true

theorem noGapFrom_of_chainNoGapFrom {P1 P2 : Type} {st : State P1 P2}
    {b : View} (h : ChainNoGapFrom st b) :
    AbstractChain.NoGapFrom (chainSt st).nodes b := by
  intro id m u hm hbu hu
  obtain ⟨n1, hn1, e1⟩ :=
    honest_of_nodes1 (nodes := (AbstractProtocol2Sum.state1 st).nodes) hm
  obtain ⟨n, hn, e⟩ := honest_of_nodes1 (nodes := st.nodes) hn1
  subst e1; subst e
  exact h id n hn u hbu hu

end LiveGap

end HotStuffLogServiceRestriction
