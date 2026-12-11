import Lib4H.HotStuffLogService.EntryArms

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace EntryLearned2

open LiveRef LiveGlue LiveViews LiveTaskLS PhaseCover CoverFacts MeasureV3 InvarChain
open PhaseGhost EntryLearned CoverFacts4

variable {M CS P1 P2 Nonce : Type}

def PCacc (pcall0 : PrePrivateCall M CS CL P1 P2) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2) (cv : AbstractChainState.QC) : Prop :=
  commitAcc (chainPC pcall0 codec) (Ex st).priv cv.1 = some cv.2

section Step

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

theorem checkCommit_acc (hqv0 : StepQueryValid pcall0 crypto codec st tr qy)
    {id : NodeID} {n : Node} (hn : HonestNode st.nodes id n)
    {ctx : ChainStateAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : (InvarCover.csTr wf crypto codec st tr qy).base = .local_ id ctx l)
    (c : ValueCertificate) :
    ctx.checkCommit c () = commitAcc (chainPC pcall0 codec) (Ex st).priv c := by
  have hqv := hqv0
  replace hqv := hqv.1
  obtain ⟨C1, l1, hb1, hc1, -⟩ := transition2_ctx _ _ _ _ hb (honest_nodes1 hn)
  obtain ⟨C, l0, hb0, hc0, -⟩ := transition1_ctx _ _ _ _ hb1 hn
  have hloc : ∃ trctx l', tr.base = .local_ id trctx l' := by
    rcases htb : tr.base with ⟨g⟩ | ⟨d', trctx, l'⟩
    · simp [rTr, ProofBuilder.restrictTransition, htb] at hb0
    · simp only [rTr, ProofBuilder.restrictTransition, htb] at hb0
      cases hb0
      exact ⟨_, _, rfl⟩
  obtain ⟨trctx, l', htb⟩ := hloc
  obtain ⟨q, rfl⟩ : ∃ q, qy = some q := by
    have := hqv.1.1 (by rw [htb]; exact ⟨HonestNode.lt hn, HonestNode.isSome hn⟩)
    exact Option.isSome_iff_exists.1 this
  have hQ := hqv.2 q rfl
  rw [htb] at hQ
  obtain ⟨trctx', htb', hC⟩ := rTr_ctx wf crypto codec tr q hb0
  have hchq : AbstractChain.QueryValid (chainPC pcall0 codec) (chainSt st) id
      (EnumeratedNetwork.transitionEvent crypto tr.base) q.first.first := by
    rw [htb]; exact hQ.1.1
  rw [hc1, hc0, hC, checkCommit_eq wf codec (chainPC pcall0 codec) (chainSt st) id _ q trctx'
    hchq c]
  rfl

theorem commitCheckComplete_acc (hqv0 : StepQueryValid pcall0 crypto codec st tr qy)
    {id : NodeID} {n : Node} (hn : HonestNode st.nodes id n)
    {ctx : ChainStateAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : (InvarCover.csTr wf crypto codec st tr qy).base = .local_ id ctx l) :
    CommitCheckComplete (PCacc pcall0 codec st) ctx := by
  intro c v0 h
  rw [checkCommit_acc wf pcall0 crypto codec st tr qy hqv0 hn hb c]
  exact h

theorem honestEntryLearned_next (hinv : Invar wf pcall0 crypto codec st)
    (hqv0 : StepQueryValid pcall0 crypto codec st tr qy) (hE : HonestEntryLearned st)
    (hL' : HonestCommitLearned (nextState wf pcall0 crypto codec st tr qy))
    (hR : EnterReportsEntry (PCacc pcall0 codec st) wf pcall0 crypto codec st tr qy) :
    HonestEntryLearned (nextState wf pcall0 crypto codec st tr qy) :=
  honestEntryLearned_step _ wf pcall0 crypto codec st tr qy hinv hE hL' hR
    (fun _ _ _ _ hn hb => commitCheckComplete_acc wf pcall0 crypto codec st tr qy hqv0 hn hb)

end Step

def EntryProofLearned (st : State P1 P2) : Prop :=
  ∀ id n, HonestNode st.nodes id n → EntryArms.EntryProofLearnedNode n.first.second

theorem entryProofLearned_init {pcall0 : PrePrivateCall M CS CL P1 P2}
    {st : State P1 P2} (hi : ChildInit pcall0 st) : EntryProofLearned st := by
  intro id n hn c hc
  rw [(node_init hi hn).2.1] at hc
  simp [AbstractChainState.initNode, HotStuffBlock.decodeEntry_entryGenesis] at hc

def EntryProofLearnedStep (wf : Runtime.Message → Bool) : Prop :=
  ∀ (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query),
    Invar wf pcall0 crypto codec st → StepQueryValid pcall0 crypto codec st tr qy →
    MsgViewDecodes (chainPC pcall0 codec) (chainCodec codec) →
    EntryProofLearned st → EntryProofLearned (nextState wf pcall0 crypto codec st tr qy)

def EnterReportsStep (wf : Runtime.Message → Bool) : Prop :=
  ∀ (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query),
    Invar wf pcall0 crypto codec st → StepQueryValid pcall0 crypto codec st tr qy →
    MsgViewDecodes (chainPC pcall0 codec) (chainCodec codec) →
    EntryProofLearned st →
    EnterReportsEntry (PCacc pcall0 codec st) wf pcall0 crypto codec st tr qy

def MsgArm {Private : Type} (pc : AbstractChain.PrivateCall Private) (priv : Private)
    (vn : AbstractChain.ViewNode) (r : ChainAPI.Reads) (id : NodeID) (evt : Event) (w : View)
    (p : ViewProof) : Prop :=
  let pentry := (AbstractChain.acceptPay pc priv r id evt w).bind
    fun q => (HotStuffBlock.decodeProposal q).map (·.entry)
  (vn.accepted.isNone = true ∧ pentry = some p) ∨
  (¬ (vn.accepted.isNone = true ∧ pentry.isSome = true) ∧
    AbstractChain.voteEntry pc priv id evt w = some p)

theorem chain_new_entry {Private Nonce : Type} (pc : AbstractChain.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (S : AbstractChain.State Private)
    (T : AbstractChain.Transition Private Nonce) (id : NodeID) (nd : AbstractChain.Node)
    {w : View} {p : ViewProof} (hold : (nd.views w).entry ≠ some p)
    (hnew : ((AbstractChain.nextNode pc crypto S T id nd).views w).entry = some p) :
    (nd.views w).entry = none ∧ ∃ ctx l, T.base = .local_ id ctx l ∧
      ((AbstractChain.SeesInterrupt pc ctx l w ∧
        AbstractChain.interruptEntry (ctx.interrupt ()) w = some p) ∨
       MsgArm pc S.extra.priv (nd.views w) ctx.toReads id
        (EnumeratedNetwork.transitionEvent crypto T.base) w p) := by
  have hnone : (nd.views w).entry = none := by
    cases h : (nd.views w).entry with
    | none => rfl
    | some q =>
      have hk := MeasureV2.chain_nextNode_entry_keep pc crypto S T id nd (w := w) (by simp [h])
      rw [hk] at hnew; exact absurd hnew hold
  refine ⟨hnone, ?_⟩
  rcases hT : T.base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exfalso
    unfold AbstractChain.nextNode at hnew
    rw [hT] at hnew; rw [hnone] at hnew; cases hnew
  · by_cases hd : id = dest ∧ id < S.nodes.length
    · have e : (AbstractChain.nextNode pc crypto S T id nd).views w =
          AbstractChain.nextViewNode pc crypto S nd.time T w (nd.views w) := by
        unfold AbstractChain.nextNode AbstractChain.nextNodeLocal
        rw [hT]; simp only [if_pos hd]
      obtain ⟨rfl, -⟩ := hd
      refine ⟨ctx, l, rfl, ?_⟩
      rw [e] at hnew
      unfold AbstractChain.nextViewNode at hnew
      rw [hT] at hnew
      simp only [hnone, Option.isSome_none, Bool.false_eq_true, if_false] at hnew
      split_ifs at hnew with h1 h2 h3
      · exact Or.inl ⟨h1, hnew⟩
      · exact Or.inr (Or.inl ⟨h2.1, hnew⟩)
      · exact Or.inr (Or.inr ⟨h2, hnew⟩)
    · exfalso
      unfold AbstractChain.nextNode at hnew
      rw [hT] at hnew; simp only [if_neg hd] at hnew; rw [hnone] at hnew; cases hnew

def Reported (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (id : NodeID) (n n' : Node) (u : View) : Prop :=
  (∃ v, u ≤ v ∧ ((n'.first.first.views v).commit).isSome = true) ∨
  (∃ cv, n.first.second.commitQC = some cv ∧ u ≤ cv.1.view) ∨
    ∃ ctx l c v0, (InvarCover.csTr wf crypto codec st tr qy).base = .local_ id ctx l ∧
      (∀ t, l ≠ .timeout t) ∧
      AbstractChainState.ownMessage (csPC pcall0 codec)
        (EnumeratedNetwork.transitionEvent crypto
          (InvarCover.csTr wf crypto codec st tr qy).base) = false ∧
      ctx.enteredCommit () = some c ∧ u ≤ c.view ∧ PCacc pcall0 codec st (c, v0)

def MsgArmPremise (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (id : NodeID) (n n' : Node) (u : View) (p : ViewProof) (q : Query)
    (trctx : ReplicatedLogServiceAPI.Context) (l0 : EnumeratedNetwork.LocalTransition Nonce) : Prop :=
  HonestNode st.nodes id n ∧ HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id n' ∧
    (n.first.first.views (u + 1)).entry = none ∧
    (n'.first.first.views (u + 1)).entry = some p ∧ AbstractChain.CommitEntry p u ∧
    qy = some q ∧ tr.base = .local_ id trctx l0 ∧
    (∃ cr src msg presigs, (InvarCover.chainTr wf crypto codec st tr qy).base = .local_ id
      (HotStuffLogServiceImplementation.context wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first
      (.message cr src msg presigs)) ∧
    q.first.first.nowEnterView (HotStuffLogServiceImplementation.context wf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first.toReads =
        some (u + 1, p)

def EntryCheckGivesCert (wf : Runtime.Message → Bool) : Prop :=
  ∀ (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query),
    Invar wf pcall0 crypto codec st → StepQueryValid pcall0 crypto codec st tr qy →
    ∀ id n n' u p q trctx l0 c,
    MsgArmPremise wf pcall0 crypto codec st tr qy id n n' u p q trctx l0 →
    HotStuffBlock.decodeEntry p = some (.commit c) →
    ∃ v0, commitAcc (chainPC pcall0 codec) (Ex st).priv c = some v0

def MsgCommitView (wf : Runtime.Message → Bool) : Prop :=
  ∀ (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query),
    Invar wf pcall0 crypto codec st → StepQueryValid pcall0 crypto codec st tr qy →
    ∀ id n n' u p q trctx l0 x,
    MsgArmPremise wf pcall0 crypto codec st tr qy id n n' u p q trctx l0 →
    q.first.first.nowCommit (HotStuffLogServiceImplementation.context wf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first.toReads = some x →
    ∃ v, u ≤ v ∧ ((n'.first.first.views v).commit).isSome = true

def MsgArmReports (wf : Runtime.Message → Bool) : Prop :=
  ∀ (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query),
    Invar wf pcall0 crypto codec st → StepQueryValid pcall0 crypto codec st tr qy →
    ∀ id n n' u p q trctx l0,
    MsgArmPremise wf pcall0 crypto codec st tr qy id n n' u p q trctx l0 →
    Reported wf pcall0 crypto codec st tr qy id n n' u

theorem cs_interrupt_of_chain_message (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) {d d' : NodeID} {c1 : ChainAPI.Context} {c2 : ChainStateAPI.Context}
    {cr src msg presigs} {lS : EnumeratedNetwork.LocalTransition Nonce}
    (h1 : (InvarCover.chainTr wf crypto codec st tr qy).base = .local_ d c1
      (.message cr src msg presigs))
    (h2 : (InvarCover.csTr wf crypto codec st tr qy).base = .local_ d' c2 lS) :
    lS = .interrupt := by
  unfold InvarCover.chainTr AbstractProtocol2Sum.transition1 at h1
  unfold InvarCover.csTr AbstractProtocol2Sum.transition2 at h2
  simp only at h1 h2
  generalize AbstractProtocol2Sum.wrapTransition _ _ _ = b at h1 h2
  rcases b with ⟨g⟩ | ⟨d0, ctx, l⟩
  · simp [AbstractProtocol2Sum.lockstep1] at h1
  · cases l with
    | interrupt => simp [AbstractProtocol2Sum.lockstep1] at h1
    | timeout t => simp [AbstractProtocol2Sum.lockstep1] at h1
    | message cr' s' m' p' =>
      simp only [AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2] at h1 h2
      split at h1
      · rename_i x hx
        rw [hx] at h2
        simp only at h2
        exact (EnumeratedNetwork.Transition.local_.inj h2).2.2.symm
      · cases (EnumeratedNetwork.Transition.local_.inj h1).2.2

theorem msgArmReports_of (wf : Runtime.Message → Bool)
    (hV : MsgCommitView (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf)
    (hA : EntryCheckGivesCert (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf) :
    MsgArmReports (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf := by
  intro pcall0 crypto codec st tr qy hinv hqv id n n' u p q trctx l0 hP
  have hP0 := hP
  obtain ⟨hn, -, -, -, ⟨c, hdec, hcv⟩, rfl, htb, ⟨cr, src, msg, presigs, hbC⟩, hnow⟩ := hP0
  obtain ⟨q', trctx', l0', hq', htb', -, -, ⟨lS, hbS, -⟩, -⟩ :=
    InvarCover.chain_step_ctx wf pcall0 crypto codec st tr _ hqv.1 hn hbC
  cases hq'
  rw [htb] at htb'
  obtain ⟨-, rfl, rfl⟩ := EnumeratedNetwork.Transition.local_.inj htb'
  have hlS := cs_interrupt_of_chain_message wf crypto codec st tr _ hbC hbS
  subst hlS
  cases hcm : q.first.first.nowCommit (HotStuffLogServiceImplementation.context wf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first.toReads with
  | some x => exact Or.inl (hV pcall0 crypto codec st tr _ hinv hqv id n n' u p q trctx l0 x hP hcm)
  | none =>
    right; right
    obtain ⟨v0, hv0⟩ := hA pcall0 crypto codec st tr _ hinv hqv id n n' u p q trctx l0 c hP hdec
    refine ⟨_, _, c, v0, hbS, ?_, ?_, ?_, ?_, hv0⟩
    · intro t ht; cases ht
    · rw [hbS]; rfl
    · have e : (HotStuffLogServiceImplementation.context wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.second.enteredCommit () =
          HotStuffLogServiceImplementation.enteredCert
            (q.first.first.nowCommit (HotStuffLogServiceImplementation.context wf codec
              (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first.toReads)
            (q.first.first.nowEnterView (HotStuffLogServiceImplementation.context wf codec
              (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first.toReads) :=
        rfl
      rw [e, hcm, hnow]
      simp [HotStuffLogServiceImplementation.enteredCert, hdec]
    · rw [hcv]

def InterruptArmReports (wf : Runtime.Message → Bool) : Prop :=
  ∀ (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query),
    Invar wf pcall0 crypto codec st → StepQueryValid pcall0 crypto codec st tr qy →
    MsgViewDecodes (chainPC pcall0 codec) (chainCodec codec) →
    EntryProofLearned st →
    ∀ id n n' u p q trctx (l0 lC : EnumeratedNetwork.LocalTransition Nonce),
    HonestNode st.nodes id n → HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id n' →
    (n.first.first.views (u + 1)).entry = none →
    (n'.first.first.views (u + 1)).entry = some p → AbstractChain.CommitEntry p u →
    qy = some q → tr.base = .local_ id trctx l0 →
    (InvarCover.chainTr wf crypto codec st tr qy).base = .local_ id
      (HotStuffLogServiceImplementation.context wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first lC →
    AbstractChain.SeesInterrupt (chainPC pcall0 codec)
      (HotStuffLogServiceImplementation.context wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first lC (u + 1) →
    AbstractChain.interruptEntry ((HotStuffLogServiceImplementation.context wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first.interrupt ())
        (u + 1) = some p →
    Reported wf pcall0 crypto codec st tr qy id n n' u

theorem enterReportsStep_of (wf : Runtime.Message → Bool)
    (hM : MsgArmReports (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf)
    (hI : InterruptArmReports (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf) :
    EnterReportsStep (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf := by
  intro pcall0 crypto codec st tr qy hinv hqv hMV hepl id n n' u p hn hn' he hce hold
  obtain ⟨n0, hn0, hc⟩ := InvarCover.nextState_honest wf pcall0 crypto codec st tr qy hn'
  have e0 : n0 = n := LogFacts.honest_unique hn0 hn
  subst e0
  rcases hc with rfl | ⟨e1, -⟩
  · exact absurd he hold
  have he1 := he
  rw [e1] at he1
  obtain ⟨hnone, cctx, lC, hbC, harm⟩ := chain_new_entry _ crypto _ _ id _ hold he1
  have hbC0 := hbC
  obtain ⟨q, trctx, l0, rfl, htb, hcc, hlC, -, hchq, -⟩ :=
    InvarCover.chain_step_ctx wf pcall0 crypto codec st tr qy hqv.1 hn hbC
  subst hcc
  rcases harm with hi | hm
  · exact hI pcall0 crypto codec st tr _ hinv hqv hMV hepl id n0 n' u p q trctx l0 lC hn hn' hnone he
      hce rfl htb hbC hi.1 hi.2
  · have hX := (hchq.1 n0.first.first (honest_nodes1 (honest_nodes1 hn))).2.2.2.2.2.2.1
    obtain ⟨msg, sigs, hev⟩ : ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto
        (InvarCover.chainTr wf crypto codec st tr (some q)).base = .message msg sigs := by
      cases hevc : EnumeratedNetwork.transitionEvent crypto
          (InvarCover.chainTr wf crypto codec st tr (some q)).base with
      | message msg sigs => exact ⟨msg, sigs, rfl⟩
      | _ =>
        exfalso; rw [hevc] at hm
        simp [MsgArm, AbstractChain.acceptPay, AbstractChain.voteEntry] at hm
    rw [hev] at hm
    rw [hbC] at hev
    have hmsgC : ∃ cr src msg presigs, lC = .message cr src msg presigs := by
      cases lC with
      | message cr src msg presigs => exact ⟨cr, src, msg, presigs, rfl⟩
      | _ => simp [EnumeratedNetwork.transitionEvent] at hev
    obtain ⟨cr, src, msg', presigs, rfl⟩ := hmsgC
    have hevJ : EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs := by
      rw [htb]; exact InvarCover.LStep.event' hlC id id _ trctx hev
    exact hM pcall0 crypto codec st tr _ hinv hqv id n0 n' u p q trctx l0
      ⟨hn, hn', hnone, he, hce, rfl, htb, ⟨cr, src, msg', presigs, hbC⟩,
        hX _ (u + 1) p hnone (by rw [hevJ]; exact hm)⟩

end EntryLearned2

end HotStuffLogServiceRestriction
