import Lib4H.HotStuffLogService.EntryFresh

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace EntryFresh

open QcLedger

section PerNode
open AbstractChainState

def PrepAt (v : View) (n : AbstractChainState.Node) : Prop :=
  ∃ p, n.prepareQC = some p ∧ v ≤ p.1.view

variable {v : View}

theorem pa_of_prep {n n' : AbstractChainState.Node} (h1 : n'.prepareQC = n.prepareQC)
    (h : PrepAt v n) : PrepAt v n' := by
  obtain ⟨p, hp, hle⟩ := h; exact ⟨p, by rw [h1, hp], hle⟩

theorem learnQC_pa (n : AbstractChainState.Node) (cv : QC) (h : PrepAt v n) :
    PrepAt v (learnQC n cv) := by
  obtain ⟨p, hp, hle⟩ := h
  obtain ⟨p', hp', -, hge⟩ := learnQC_prep n cv
  exact ⟨p', hp', Nat.le_trans hle (hge p hp)⟩

theorem learnLock_pa (n : AbstractChainState.Node) (cv : QC) (h : PrepAt v n) :
    PrepAt v (learnLock n cv) := pa_of_prep (learnLock_fields n cv).1 h

theorem learnCommit_prepEq (n : AbstractChainState.Node) (cv : QC) :
    (learnCommit n cv).prepareQC = n.prepareQC := by
  unfold learnCommit
  split
  · rfl
  · split <;> rfl

theorem learnCommit_pa (n : AbstractChainState.Node) (cv : QC) (h : PrepAt v n) :
    PrepAt v (learnCommit n cv) := pa_of_prep (learnCommit_prepEq n cv) h

theorem applyLearned_pa (n : AbstractChainState.Node) (c : View × QC) (h : PrepAt v n) :
    PrepAt v (applyLearned n c) := by
  unfold applyLearned
  exact learnCommit_pa _ _ (learnQC_pa n c.2 h)

theorem applyCommitted_pa (n : AbstractChainState.Node) (c : View × QC) (h : PrepAt v n) :
    PrepAt v (applyCommitted n c) := by
  unfold applyCommitted
  exact learnCommit_pa _ _ (learnLock_pa _ _ (learnQC_pa n c.2 h))

theorem enter_pa (n : AbstractChainState.Node) (wp : View × ViewProof) (h : PrepAt v n) :
    PrepAt v (enter n wp) := pa_of_prep (enter_fields n wp).1 h

theorem applyOpt_pa {α : Type} (f : AbstractChainState.Node → α → AbstractChainState.Node)
    (hf : ∀ n a, PrepAt v n → PrepAt v (f n a)) (n : AbstractChainState.Node)
    (o : Option α) (h : PrepAt v n) : PrepAt v (applyOpt f n o) := by
  cases o with
  | none => exact h
  | some a => exact hf n a h

theorem applyContext_pa (n : AbstractChainState.Node) (ctx : ChainStateAPI.Context)
    (h : PrepAt v n) : PrepAt v (applyContext n ctx) := by
  unfold applyContext
  dsimp only
  refine applyOpt_pa _ enter_pa _ _ (applyOpt_pa _ learnQC_pa _ _ ?_)
  refine applyOpt_pa _ applyCommitted_pa _ _ ?_
  refine applyOpt_pa _ (fun n a h => learnLock_pa _ _ (learnQC_pa _ _ h)) _ _ ?_
  exact applyOpt_pa _ (fun n a h => learnQC_pa _ _ h) _ _ (applyOpt_pa _ learnQC_pa _ _ h)

theorem retarget_pa (n : AbstractChainState.Node) (h : PrepAt v n) :
    PrepAt v (retarget n) := by
  have hO : ∀ m : AbstractChainState.Node, PrepAt v m → PrepAt v (retargetOnce m) := by
    intro m hm
    unfold retargetOnce
    split
    · exact hm
    · exact pa_of_prep rfl hm
  exact hO _ (hO _ h)

theorem stepNode_pa (n : AbstractChainState.Node) (ctx : ChainStateAPI.Context) (evt : Event)
    (now : Time) (h : PrepAt v n) : PrepAt v (stepNode n ctx evt now) := by
  unfold stepNode
  exact pa_of_prep rfl (applyContext_pa n ctx h)

theorem timeoutNode_pa (n : AbstractChainState.Node) (ctx : ChainStateAPI.Context) (time : Time)
    (h : PrepAt v n) : PrepAt v (timeoutNode n ctx time) := by
  unfold timeoutNode
  exact retarget_pa _ (pa_of_prep rfl (applyContext_pa n ctx h))

theorem fetchedNode_pa (d : Time) (n : AbstractChainState.Node) (time : Time)
    (h : PrepAt v n) : PrepAt v (fetchedNode d n time) := by
  unfold fetchedNode
  split
  · exact pa_of_prep rfl h
  · exact h

theorem nextNode_pa {Private Nonce : Type} (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractChainState.State Private)
    (tr : AbstractChainState.Transition Private Nonce) (id : NodeID)
    (n : AbstractChainState.Node) (h : PrepAt v n) :
    PrepAt v (AbstractChainState.nextNode pcall crypto st tr id n) := by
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
              | exact pa_of_prep rfl (fetchedNode_pa _ _ _ (timeoutNode_pa _ _ _ h))
              | exact fetchedNode_pa _ _ _ (timeoutNode_pa _ _ _ h))
        all_goals
          dsimp only
          split <;> first
            | exact retarget_pa _ (applyOpt_pa _ applyLearned_pa _ _
                (applyOpt_pa _ learnQC_pa _ _ (stepNode_pa _ _ _ _ h)))
            | exact retarget_pa _ (applyOpt_pa _ applyLearned_pa _ _ (applyOpt_pa _ applyLearned_pa _ _
                (applyOpt_pa _ learnQC_pa _ _ (stepNode_pa _ _ _ _ h))))
      · exact h
    · exact h
  · exact h

end PerNode

variable {M CS P1 P2 Nonce : Type}

section step

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

def EntryFreshEnter : Prop :=
  ∀ id (N N' : Node), HonestNode st.nodes id N →
    HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id N' →
    N'.first.second = AbstractChainState.nextNode (csPC pcall0 codec) crypto
      (csSt st) (JoinStep.csTr wf crypto codec st tr qy) id N.first.second →
    N'.first.second.curView ≠ N.first.second.curView → 1 ≤ N'.first.second.curView →
    PrepAt (N'.first.second.curView - 1) N'.first.second ∨
    ∃ c, AbstractChain.FreshPayload (chainSt (nextState wf pcall0 crypto codec st tr qy)).nodes
      (N'.first.second.curView - 1) c ∧ ∀ cv, c = some cv → PrepAt cv.view N'.first.second

theorem entryFreshLS_next (h : EntryFreshLS st)
    (hE : EntryFreshEnter wf pcall0 crypto codec st tr qy) :
    EntryFreshLS (nextState wf pcall0 crypto codec st tr qy) := by
  intro id N' hN' u hu hcur
  obtain ⟨N, hN, -, e2, -⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hN'
  by_cases hc : N'.first.second.curView = N.first.second.curView
  · have hpa : ∀ w, PrepAt w N.first.second → PrepAt w N'.first.second := fun w hw => by
      rw [e2]; exact nextNode_pa _ _ _ _ _ _ hw
    rcases h id N hN u hu (by rw [← hc]; exact hcur) with hp | ⟨c, hf, hcv⟩
    · exact Or.inl (hpa _ hp)
    · exact Or.inr ⟨c, freshPayload_next wf pcall0 crypto codec st tr qy _ _ hf,
        fun cv e => hpa _ (hcv cv e)⟩
  · rcases hE id N N' hN hN' e2 hc (by rw [hcur]; exact hu) with hp | ⟨c, hf, hcv⟩
    · rw [hcur] at hp; exact Or.inl hp
    · rw [hcur] at hf; exact Or.inr ⟨c, hf, hcv⟩

end step

theorem entryFreshLS_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : EntryFreshLS st := by
  intro id N hN u hu hcur
  have h0 : u = 0 := by rw [← hcur, (node_init hi hN).2.1]; rfl
  subst h0; exact absurd hu (by decide)

end EntryFresh

end HotStuffLogServiceRestriction
