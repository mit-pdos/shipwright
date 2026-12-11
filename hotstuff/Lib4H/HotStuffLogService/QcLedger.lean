import Lib4H.HotStuffLogService.SrcProposes
import Lib4H.HotStuffLogService.SrcGuardFacts
import Lib4H.HotStuffLogService.DecidedSome

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace QcLedger

open LiveRef LiveGlue

section PerNode
open AbstractChainState

def PrepGeCommitN (n : AbstractChainState.Node) : Prop :=
  ∀ c, n.commitQC = some c → ∃ p, n.prepareQC = some p ∧ c.1.view ≤ p.1.view

theorem learnQC_prepEq (n : AbstractChainState.Node) (cv : QC) :
    (learnQC n cv).prepareQC = (match n.prepareQC with
      | none => some cv
      | some (p, _) => if cv.1.view > p.view then some cv else n.prepareQC) := by
  unfold learnQC
  cases HotStuffBlock.blockOfValue cv.2 <;> rfl

theorem learnQC_prep (n : AbstractChainState.Node) (cv : QC) :
    ∃ p', (learnQC n cv).prepareQC = some p' ∧ cv.1.view ≤ p'.1.view ∧
      ∀ p, n.prepareQC = some p → p.1.view ≤ p'.1.view := by
  rw [learnQC_prepEq]
  cases hp : n.prepareQC with
  | none => exact ⟨cv, rfl, Nat.le_refl _, fun p h => by cases h⟩
  | some p0 =>
    obtain ⟨p0v, p0x⟩ := p0
    by_cases hgt : cv.1.view > p0v.view
    · refine ⟨cv, by simp [hgt], Nat.le_refl _, fun p h => ?_⟩
      cases h; exact Nat.le_of_lt hgt
    · refine ⟨(p0v, p0x), by simp [hgt], Nat.le_of_not_lt hgt, fun p h => ?_⟩
      cases h; exact Nat.le_refl _

theorem learnQC_commit (n : AbstractChainState.Node) (cv : QC) :
    (learnQC n cv).commitQC = n.commitQC := by
  unfold learnQC
  cases HotStuffBlock.blockOfValue cv.2 <;> rfl

theorem learnQC_pg (n : AbstractChainState.Node) (cv : QC) (h : PrepGeCommitN n) :
    PrepGeCommitN (learnQC n cv) := by
  intro c hc
  rw [learnQC_commit] at hc
  obtain ⟨p, hp, hle⟩ := h c hc
  obtain ⟨p', hp', -, hm⟩ := learnQC_prep n cv
  exact ⟨p', hp', le_trans hle (hm p hp)⟩

theorem learnLock_fields (n : AbstractChainState.Node) (cv : QC) :
    (learnLock n cv).prepareQC = n.prepareQC ∧ (learnLock n cv).commitQC = n.commitQC := by
  unfold learnLock; split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

theorem learnLock_pg (n : AbstractChainState.Node) (cv : QC) (h : PrepGeCommitN n) :
    PrepGeCommitN (learnLock n cv) := by
  intro c hc
  rw [(learnLock_fields n cv).2] at hc
  rw [(learnLock_fields n cv).1]
  exact h c hc

theorem learnCommit_pg (n : AbstractChainState.Node) (cv : QC) (h : PrepGeCommitN n)
    (hcv : ∃ p, n.prepareQC = some p ∧ cv.1.view ≤ p.1.view) :
    PrepGeCommitN (learnCommit n cv) := by
  have hf : (learnCommit n cv).prepareQC = n.prepareQC ∧
      ((learnCommit n cv).commitQC = some cv ∨ (learnCommit n cv).commitQC = n.commitQC) := by
    unfold learnCommit
    split
    · exact ⟨rfl, Or.inl rfl⟩
    · split
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inr rfl⟩
  intro c hc
  rw [hf.1]
  rcases hf.2 with e | e <;> rw [e] at hc
  · cases hc; exact hcv
  · exact h c hc

theorem applyLearned_pg (n : AbstractChainState.Node) (c : View × QC) (h : PrepGeCommitN n) :
    PrepGeCommitN (applyLearned n c) := by
  unfold applyLearned
  obtain ⟨p', hp', hle, -⟩ := learnQC_prep n c.2
  exact learnCommit_pg _ _ (learnQC_pg n c.2 h) ⟨p', hp', hle⟩

theorem applyCommitted_pg (n : AbstractChainState.Node) (c : View × QC) (h : PrepGeCommitN n) :
    PrepGeCommitN (applyCommitted n c) := by
  unfold applyCommitted
  obtain ⟨p', hp', hle, -⟩ := learnQC_prep n c.2
  refine learnCommit_pg _ _ (learnLock_pg _ _ (learnQC_pg n c.2 h)) ⟨p', ?_, hle⟩
  rw [(learnLock_fields _ _).1, hp']

theorem enter_fields (n : AbstractChainState.Node) (wp : View × ViewProof) :
    (enter n wp).prepareQC = n.prepareQC ∧ (enter n wp).commitQC = n.commitQC := by
  unfold enter; split <;> exact ⟨rfl, rfl⟩

theorem enter_pg (n : AbstractChainState.Node) (wp : View × ViewProof) (h : PrepGeCommitN n) :
    PrepGeCommitN (enter n wp) := by
  intro c hc
  rw [(enter_fields n wp).2] at hc
  rw [(enter_fields n wp).1]
  exact h c hc

theorem applyOpt_pg {α : Type} (f : AbstractChainState.Node → α → AbstractChainState.Node)
    (hf : ∀ n a, PrepGeCommitN n → PrepGeCommitN (f n a)) (n : AbstractChainState.Node)
    (o : Option α) (h : PrepGeCommitN n) : PrepGeCommitN (applyOpt f n o) := by
  cases o with
  | none => exact h
  | some a => exact hf n a h

theorem applyContext_pg (n : AbstractChainState.Node) (ctx : ChainStateAPI.Context)
    (h : PrepGeCommitN n) : PrepGeCommitN (applyContext n ctx) := by
  unfold applyContext
  dsimp only
  refine applyOpt_pg _ enter_pg _ _ (applyOpt_pg _ learnQC_pg _ _ ?_)
  refine applyOpt_pg _ applyCommitted_pg _ _ ?_
  refine applyOpt_pg _ (fun n a h => learnLock_pg _ _ (learnQC_pg _ _ h)) _ _ ?_
  exact applyOpt_pg _ (fun n a h => learnQC_pg _ _ h) _ _ (applyOpt_pg _ learnQC_pg _ _ h)

theorem pg_of_fields {n n' : AbstractChainState.Node} (h1 : n'.prepareQC = n.prepareQC)
    (h2 : n'.commitQC = n.commitQC) (h : PrepGeCommitN n) : PrepGeCommitN n' := by
  intro c hc; rw [h2] at hc; rw [h1]; exact h c hc

theorem retarget_pg (n : AbstractChainState.Node) (h : PrepGeCommitN n) :
    PrepGeCommitN (retarget n) := by
  have hO : ∀ m : AbstractChainState.Node, PrepGeCommitN m → PrepGeCommitN (retargetOnce m) := by
    intro m hm
    unfold retargetOnce
    split
    · exact hm
    · exact pg_of_fields rfl rfl hm
  exact hO _ (hO _ h)

theorem stepNode_pg (n : AbstractChainState.Node) (ctx : ChainStateAPI.Context) (evt : Event)
    (now : Time) (h : PrepGeCommitN n) : PrepGeCommitN (stepNode n ctx evt now) := by
  unfold stepNode
  exact pg_of_fields rfl rfl (applyContext_pg n ctx h)

theorem timeoutNode_pg (n : AbstractChainState.Node) (ctx : ChainStateAPI.Context) (time : Time)
    (h : PrepGeCommitN n) : PrepGeCommitN (timeoutNode n ctx time) := by
  unfold timeoutNode
  exact retarget_pg _ (pg_of_fields rfl rfl (applyContext_pg n ctx h))

theorem fetchedNode_pg (d : Time) (n : AbstractChainState.Node) (time : Time)
    (h : PrepGeCommitN n) : PrepGeCommitN (fetchedNode d n time) := by
  unfold fetchedNode
  split
  · exact pg_of_fields rfl rfl h
  · exact h

theorem nextNode_pg {Private Nonce : Type} (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractChainState.State Private)
    (tr : AbstractChainState.Transition Private Nonce) (id : NodeID)
    (n : AbstractChainState.Node) (h : PrepGeCommitN n) :
    PrepGeCommitN (AbstractChainState.nextNode pcall crypto st tr id n) := by
  unfold AbstractChainState.nextNode
  split
  · split
    · unfold nextNodeLocal
      split
      · split
        · split
          · exact h
          · dsimp only
            split <;> (split <;> first
              | exact pg_of_fields rfl rfl (fetchedNode_pg _ _ _ (timeoutNode_pg _ _ _ h))
              | exact fetchedNode_pg _ _ _ (timeoutNode_pg _ _ _ h))
        all_goals
          dsimp only
          split <;> first
            | exact retarget_pg _ (applyOpt_pg _ applyLearned_pg _ _
                (applyOpt_pg _ learnQC_pg _ _ (stepNode_pg _ _ _ _ h)))
            | exact retarget_pg _ (applyOpt_pg _ applyLearned_pg _ _ (applyOpt_pg _ applyLearned_pg _ _
                (applyOpt_pg _ learnQC_pg _ _ (stepNode_pg _ _ _ _ h))))
      · exact h
    · exact h
  · exact h

end PerNode

section Edge
variable {M CS P1 P2 Nonce : Type}

open SrcGuardFacts (qcNext)

def PrepGeCommit (st : State P1 P2) : Prop :=
  ∀ src node, HonestNode st.nodes src node → PrepGeCommitN node.first.second

theorem prepGeCommit_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : PrepGeCommit st := by
  intro src node hn c hc
  rw [(node_init hi hn).2.1] at hc
  simp [AbstractChainState.initNode] at hc

theorem prepGeCommit_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hP : PrepGeCommit st) :
    PrepGeCommit (nextState wf pcall0 crypto codec st tr qy) := by
  intro src node' hn'
  obtain ⟨n, hn0, -, e2, -⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  rw [e2]
  exact nextNode_pg _ _ _ _ _ _ (hP src n hn0)

theorem qcNext_mono {chpc : AbstractChain.PrivateCall P1} {ex : AbstractChain.ExtraState P1}
    (hs : ChainSafe ex) {cv c : AbstractChainState.QC}
    (hcv : CertP chpc ex cv ∧ CertPC ex cv) (hc : CertP chpc ex c) (hle : cv.1.view ≤ c.1.view) :
    qcNext (some cv) ≤ qcNext (some c) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hcv.1.2.1
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hc.2.1
  have hm := CoverFacts.commitHeight_mono_at hs hcv.2 (hcv.1.2.2.trans hb) (hc.2.2.trans hb') hle
  obtain ⟨_, v1⟩ := cv
  obtain ⟨_, v2⟩ := c
  simp only [AbstractChain.blockOf] at hb hb'
  simp [qcNext, hb, hb', hm]

def FrontierWitN (chpc : AbstractChain.PrivateCall P1) (ex : AbstractChain.ExtraState P1)
    (n : AbstractChainState.Node) : Prop :=
  n.frontier = 0 ∨ ∃ cv b, (CertP chpc ex cv ∧ CertPC ex cv) ∧
    HotStuffBlock.blockOfValue cv.2 = some b ∧ n.frontier ≤ b.height + 1 ∧
    AbstractChainState.QCLe (some cv) n.commitQC

def FrontierLeCommit (pcall0 : PrePrivateCall M CS CL P1 P2)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2) : Prop :=
  ∀ src node, HonestNode st.nodes src node →
    FrontierWitN (chainPC pcall0 codec) st.extra.first.first node.first.second

theorem frontier_le_commitNext {wf : Runtime.Message → Bool} {pcall0 : PrePrivateCall M CS CL P1 P2}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (Message M CS CL)} {st : State P1 P2}
    (hinv : Invar wf pcall0 crypto codec st) (hF : FrontierLeCommit pcall0 codec st)
    {src : NodeID} {node : Node} (hn : HonestNode st.nodes src node) :
    node.first.second.frontier ≤ qcNext node.first.second.commitQC := by
  rcases hF src node hn with h0 | ⟨cv, b, hcv, hb, hle, hq⟩
  · rw [h0]; exact Nat.zero_le _
  · obtain ⟨c, hc, hv⟩ := hq cv rfl
    have L := (hinv.2.2.2 src node hn).1.2
    have hm := qcNext_mono hinv.1 hcv (L.commitQC c hc).1 hv
    rw [hc]
    have e : qcNext (some cv) = b.height + 1 := by
      obtain ⟨_, v⟩ := cv
      simp [qcNext, hb]
    omega

theorem frontierLeCommit_init {pcall0 : PrePrivateCall M CS CL P1 P2}
    {codec : Codec.Bytes (Message M CS CL)} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : FrontierLeCommit pcall0 codec st := by
  intro src node hn
  left
  rw [(node_init hi hn).2.1]
  rfl

theorem certTransport {chpc : AbstractChain.PrivateCall P1} {ex ex' : AbstractChain.ExtraState P1}
    (hg : InvarChain.ChainGrows chpc ex ex') {cv : AbstractChainState.QC}
    (h : CertP chpc ex cv ∧ CertPC ex cv) : CertP chpc ex' cv ∧ CertPC ex' cv := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h2
  refine ⟨⟨hg.1 _ _ h1, h2, ?_⟩, hg.2.2.2 _ h4⟩
  rw [hb] at h3 ⊢
  exact hg.2.1 _ _ h3

theorem qcle_trans {a b c : Option AbstractChainState.QC} (h1 : AbstractChainState.QCLe a b)
    (h2 : AbstractChainState.QCLe b c) : AbstractChainState.QCLe a c := by
  intro x hx
  obtain ⟨y, hy, l1⟩ := h1 x hx
  obtain ⟨z, hz, l2⟩ := h2 y hy
  exact ⟨z, hz, le_trans l1 l2⟩

theorem applyCommittedOpt_decidedQC (n : AbstractChainState.Node)
    (o : Option (View × AbstractChainState.QC)) :
    (AbstractChainState.applyOpt AbstractChainState.applyCommitted n o).decidedQC = n.decidedQC := by
  cases o with
  | none => rfl
  | some c =>
    have hq : ∀ m cv, (AbstractChainState.learnQC m cv).decidedQC = m.decidedQC := by
      intro m cv; unfold AbstractChainState.learnQC
      cases HotStuffBlock.blockOfValue cv.2 <;> rfl
    have hl : ∀ m cv, (AbstractChainState.learnLock m cv).decidedQC = m.decidedQC := by
      intro m cv; unfold AbstractChainState.learnLock
      split
      · rfl
      · split <;> rfl
    have hc : ∀ m cv, (AbstractChainState.learnCommit m cv).decidedQC = m.decidedQC := by
      intro m cv; unfold AbstractChainState.learnCommit
      split
      · rfl
      · split <;> rfl
    show (AbstractChainState.applyCommitted n c).decidedQC = n.decidedQC
    unfold AbstractChainState.applyCommitted
    rw [hc, hl, hq]

theorem applyCommittedOpt_frontier (n : AbstractChainState.Node)
    (o : Option (View × AbstractChainState.QC)) :
    (AbstractChainState.applyOpt AbstractChainState.applyCommitted n o).frontier = n.frontier := by
  cases o with
  | none => rfl
  | some c =>
    show (AbstractChainState.applyCommitted n c).frontier = n.frontier
    unfold AbstractChainState.applyCommitted AbstractChainState.learnCommit
      AbstractChainState.learnLock AbstractChainState.learnQC
    repeat' split
    all_goals rfl

theorem decidedAt_some {n : AbstractChainState.Node} {x : Nat × HotStuffBlock.Block}
    (h : AbstractChainState.decidedAt n = some x) :
    ∃ cv b, n.decidedQC = some cv ∧ HotStuffBlock.blockOfValue cv.2 = some b ∧
      n.frontier ≤ b.height := by
  cases hq : n.decidedQC with
  | none => simp [AbstractChainState.decidedAt, hq] at h
  | some q =>
    obtain ⟨v, val⟩ := q
    cases hcb : HotStuffBlock.blockOfValue val with
    | none => simp [AbstractChainState.decidedAt, hq, hcb] at h
    | some cb =>
      refine ⟨(v, val), cb, rfl, hcb, ?_⟩
      by_contra hlt
      simp [AbstractChainState.decidedAt, hq, hcb, hlt] at h

theorem frontierLeCommit_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hI : InvarLive wf pcall0 crypto codec st)
    (hF : FrontierLeCommit pcall0 codec st) :
    FrontierLeCommit pcall0 codec (nextState wf pcall0 crypto codec st tr qy) := by
  intro src node' hn'
  obtain ⟨n, hn0, -, e2, -⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  have hinv := hI.1.1
  have hg := InvarChain.chainGrows_next wf pcall0 crypto codec st tr qy
  have hInv := (hinv.2.2.2 src n hn0).1
  have hG : AbstractChainState.Grows n.first.second node'.first.second := by
    rw [e2]; exact StoreFacts.grows_of_inv _ _ _ _ _ _ hInv
  have same : node'.first.second.frontier = n.first.second.frontier →
      FrontierWitN (chainPC pcall0 codec) (nextState wf pcall0 crypto codec st tr qy).extra.first.first
        node'.first.second := by
    intro e
    rcases hF src n hn0 with h0 | ⟨cv, b, hcv, hb, hle, hq⟩
    · left; rw [e, h0]
    · right
      exact ⟨cv, b, certTransport hg hcv, hb, e ▸ hle, qcle_trans hq hG.commitQC⟩
  rcases LogFacts.cs_nextNode_frontier _ crypto _ (JoinStep.csTr wf crypto codec st tr qy) src
    n.first.second with e | ⟨ctx, l, hb, e⟩
  · rw [← e2] at e; exact same e
  · rw [← e2] at e
    split at e
    · split at e
      · rename_i hs
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
        unfold AbstractChainState.nowDecided at hx
        split at hx
        · cases hx
        · obtain ⟨cv, b, hq, hb, hle⟩ := decidedAt_some hx
          rw [applyCommittedOpt_decidedQC] at hq
          rw [applyCommittedOpt_frontier] at hle
          have hD := hInv.2.decided
          right
          refine ⟨cv, b, certTransport hg ?_, hb, by omega, ?_⟩
          · have h3 := hD.2.1 cv hq
            exact ⟨h3.1, h3.2.2⟩
          · exact qcle_trans (qcle_trans (qcle_trans (fun y hy => ⟨y, hq ▸ hy, Nat.le_refl _⟩)
              hD.2.2.1) hD.2.2.2) hG.commitQC
      · exact same e
    · simp at e
      exact same e

end Edge

section Guard
variable {M CS P1 P2 Nonce : Type}

open SrcGuardFacts (qcNext)

def ExecLeFrontier (st : State P1 P2) : Prop :=
  ∀ src node, HonestNode st.nodes src node →
    node.second.ledger.exec ≤ node.first.second.frontier

theorem execLeFrontier_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : ExecLeFrontier st := by
  intro src node hn
  rw [(node_init hi hn).2.1, (node_init hi hn).2.2]
  simp [AbstractRClients.initNode, ExecutionLedger.init, AbstractChainState.initNode]

theorem pickGood_of {chpc : AbstractChain.PrivateCall P1} {ex : AbstractChain.ExtraState P1}
    (hs : ChainSafe ex) (wf : Runtime.Message → Bool) (cl : RClientsAPI.Query)
    (r : HotStuffLogServiceImplementation.Readings) (cvc : AbstractChainState.QC)
    (hcvc : CertP chpc ex cvc ∧ CertPC ex cvc)
    (hhigh : ∃ h, r.highQC = some h ∧ CertP chpc ex h ∧ cvc.1.view ≤ h.1.view)
    (hfr : HotStuffLogServiceImplementation.frontier wf cl r.run r.decision ≤ qcNext (some cvc)) :
    LiveClosedLS.PickGood wf cl r := by
  intro val proof key _
  obtain ⟨h, hh, hP, hv⟩ := hhigh
  have hm := qcNext_mono hs hcvc hP hv
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hP.2.1
  rw [hh]
  obtain ⟨c, hval⟩ := h
  simp only [AbstractChain.blockOf] at hb'
  have e : qcNext (some (c, hval)) = b'.height + 1 := by simp [qcNext, hb']
  let rq := RClientsImplementation.packRequest proof val
  refine ⟨{ parentView := some c.view, height := b'.height + 1, request := some rq },
    by simp [HotStuffLogServiceImplementation.blockOn, hb', rq], ?_⟩
  exact le_trans hfr (le_trans hm (le_of_eq e))

end Guard

section Named
variable {M CS P1 P2 Nonce : Type}

def LogBelowFrontier (st : State P1 P2) : Prop :=
  ∀ src node, HonestNode st.nodes src node → ∀ k v,
    node.second.ledger.log.get? k = some v → k < node.first.second.frontier

def SrcQcBelow (r : HotStuffLogServiceImplementation.Readings)
    (cs : AbstractChainState.Node) : Prop :=
  ∀ p, cs.prepareQC = some p → p.1.view < r.pview

end Named

end QcLedger

end HotStuffLogServiceRestriction
