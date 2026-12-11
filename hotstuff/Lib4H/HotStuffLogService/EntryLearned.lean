import Lib4H.HotStuffLogService.PhaseGhost

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace EntryLearned

open PhaseGhost PhaseCover CoverFacts

variable {M CS P1 P2 Nonce : Type}

theorem entered_commitQC (m : AbstractChainState.Node) (ctx : ChainStateAPI.Context)
    {c : ValueCertificate} {val : ViewValue} (he : ctx.enteredCommit () = some c)
    (hck : ctx.checkCommit c () = some val) :
    ∃ cv, (AbstractChainState.applyOpt AbstractChainState.applyLearned m
      (AbstractChainState.acceptEntered ctx m)).commitQC = some cv ∧ c.view ≤ cv.1.view := by
  unfold AbstractChainState.acceptEntered
  rw [he]
  simp only [Option.bind_some, hck]
  cases hab : AbstractChainState.commitAbove m c with
  | true =>
    simp only [if_true]
    show ∃ cv, (AbstractChainState.applyLearned m (c.view, c, val)).commitQC = some cv ∧ _
    unfold AbstractChainState.applyLearned
    rw [AbstractChainState.learnCommit_eq]
    exact (AbstractChainState.raise_spec _ _).2.2 (c, val) rfl
  | false =>
    simp only [Bool.false_eq_true, if_false]
    unfold AbstractChainState.commitAbove at hab
    cases hq : m.commitQC with
    | none => rw [hq] at hab; cases hab
    | some x =>
      rw [hq] at hab
      simp only [decide_eq_false_iff_not, Nat.not_lt] at hab
      exact ⟨x, hq, hab⟩

theorem cs_entered_commitQC {P2 : Type} (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractChainState.State P2)
    (T : AbstractChainState.Transition P2 Nonce) (id : NodeID)
    (nd : AbstractChainState.Node) {ctx : ChainStateAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : T.base = .local_ id ctx l) (hnt : ∀ t, l ≠ .timeout t)
    (hown : AbstractChainState.ownMessage pcall
      (EnumeratedNetwork.transitionEvent crypto T.base) = false)
    {c : ValueCertificate} {val : ViewValue} (he : ctx.enteredCommit () = some c)
    (hck : ctx.checkCommit c () = some val) :
    ∃ cv, (AbstractChainState.nextNode pcall crypto S T id nd).commitQC = some cv ∧
      c.view ≤ cv.1.view := by
  rcases T with ⟨base, abs⟩
  simp only at hb
  subst hb
  have e : AbstractChainState.nextNode pcall crypto S ⟨.local_ id ctx l, abs⟩ id nd =
      AbstractChainState.nextNodeLocal pcall crypto S ⟨.local_ id ctx l, abs⟩ nd := by
    simp [AbstractChainState.nextNode]
  rw [e]
  unfold AbstractChainState.nextNodeLocal
  cases l with
  | timeout t => exact absurd rfl (hnt t)
  | interrupt =>
    dsimp only
    split
    · rename_i hh; exact absurd (hown.symm.trans hh) (by simp)
    · rw [AbstractChainState.retargetF_commitQC]; exact entered_commitQC _ ctx he hck
  | message cr src msg presigs =>
    dsimp only
    split
    · rename_i hh; exact absurd (hown.symm.trans hh) (by simp)
    · rw [AbstractChainState.retargetF_commitQC]; exact entered_commitQC _ ctx he hck

def EnterReportsEntry (PC : AbstractChainState.QC → Prop) (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) : Prop :=
  ∀ id n n' u p, HonestNode st.nodes id n →
    HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id n' →
    (n'.first.first.views (u + 1)).entry = some p → AbstractChain.CommitEntry p u →
    (n.first.first.views (u + 1)).entry ≠ some p →
    (∃ v, u ≤ v ∧ ((n'.first.first.views v).commit).isSome = true) ∨
    (∃ cv, n.first.second.commitQC = some cv ∧ u ≤ cv.1.view) ∨
    ∃ ctx l c v0, (InvarCover.csTr wf crypto codec st tr qy).base = .local_ id ctx l ∧
      (∀ t, l ≠ .timeout t) ∧
      AbstractChainState.ownMessage (csPC pcall0 codec)
        (EnumeratedNetwork.transitionEvent crypto
          (InvarCover.csTr wf crypto codec st tr qy).base) = false ∧
      ctx.enteredCommit () = some c ∧ u ≤ c.view ∧ PC (c, v0)

theorem honestEntryLearned_init {pcall0 : PrePrivateCall M CS CL P1 P2}
    {st : State P1 P2} (hi : ChildInit pcall0 st) : HonestEntryLearned st := by
  intro id node u p hn he _
  rw [(node_init hi hn).1] at he
  simp [AbstractChain.initNode, AbstractChain.initViewNode] at he

theorem honestEntryLearned_step (PC : AbstractChainState.QC → Prop)
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st) (hE : HonestEntryLearned st)
    (hL' : HonestCommitLearned (nextState wf pcall0 crypto codec st tr qy))
    (hR : EnterReportsEntry PC wf pcall0 crypto codec st tr qy)
    (hCC : ∀ id n ctx l, HonestNode st.nodes id n →
      (InvarCover.csTr wf crypto codec st tr qy).base = .local_ id ctx l →
      CommitCheckComplete PC ctx) :
    HonestEntryLearned (nextState wf pcall0 crypto codec st tr qy) := by
  intro id n' u p hn' he hce
  obtain ⟨n, hn, hc⟩ := InvarCover.nextState_honest wf pcall0 crypto codec st tr qy hn'
  rcases hc with rfl | ⟨_, e2⟩
  · exact hE id n' u p hn he hce
  by_cases hold : (n.first.first.views (u + 1)).entry = some p
  · obtain ⟨cv, hcv, hle⟩ := hE id n u p hn hold hce
    have hg := StoreFacts.grows_of_inv (csPC pcall0 codec) crypto (csSt st)
      (InvarCover.csTr wf crypto codec st tr qy) id n.first.second (hinv.2.2.2 id n hn).1
    obtain ⟨y, hy, hxy⟩ := hg.commitQC cv hcv
    exact ⟨y, e2 ▸ hy, Nat.le_trans hle hxy⟩
  rcases hR id n n' u p hn hn' he hce hold with ⟨v, huv, hcm⟩ | ⟨cv, hcv, hle⟩ |
      ⟨ctx, l, c, v0, hb, hnt, hown, hec, hu, hpc⟩
  · obtain ⟨cv, hcv, hle⟩ := hL' id n' v hn' hcm
    exact ⟨cv, hcv, Nat.le_trans huv hle⟩
  · have hg := StoreFacts.grows_of_inv (csPC pcall0 codec) crypto (csSt st)
      (InvarCover.csTr wf crypto codec st tr qy) id n.first.second (hinv.2.2.2 id n hn).1
    obtain ⟨y, hy, hxy⟩ := hg.commitQC cv hcv
    exact ⟨y, e2 ▸ hy, Nat.le_trans hle hxy⟩
  · have hck := hCC id n ctx l hn hb c v0 hpc
    obtain ⟨cv, hcv, hle⟩ := cs_entered_commitQC (csPC pcall0 codec) crypto (csSt st)
      (InvarCover.csTr wf crypto codec st tr qy) id n.first.second hb hnt hown hec hck
    exact ⟨cv, e2 ▸ hcv, Nat.le_trans hu hle⟩

end EntryLearned

end HotStuffLogServiceRestriction
