import Lib4H.HotStuffLogService.EntryArms2
import Lib4H.HotStuffLogService.LiveCommitHit

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace FailureBound

open LiveRef LiveGlue LiveViews LiveTaskLS PhaseCover CoverFacts MeasureV3 InvarChain
open PhaseGhost EntryLearned CoverFacts4 EntryLearned2 EntryArms EntryArms2

def cvce (m : AbstractChainState.Node) : View × Nat := (m.curView, m.commitEntries)

def ceStep (k : Nat) (p : ViewProof) : Nat :=
  match HotStuffBlock.decodeEntry p with
  | some (.commit _) => k + 1
  | _ => k

theorem ceStep_of_not (k : Nat) (p : ViewProof)
    (h : ∀ c, HotStuffBlock.decodeEntry p ≠ some (.commit c)) : ceStep k p = k := by
  unfold ceStep; split
  · rename_i c hc; exact absurd hc (h c)
  · rfl

theorem enter_cvce (m : AbstractChainState.Node) (wp : View × ViewProof) :
    cvce (AbstractChainState.enter m wp) =
      if wp.1 > m.curView then (wp.1, ceStep m.commitEntries wp.2) else cvce m := by
  unfold AbstractChainState.enter cvce ceStep
  split_ifs <;> rfl

theorem learnQC_cvce (m : AbstractChainState.Node) (cv : AbstractChainState.QC) :
    cvce (AbstractChainState.learnQC m cv) = cvce m := by
  unfold cvce
  rw [AbstractChainState.learnQC_eq]; cases HotStuffBlock.blockOfValue cv.2 <;> rfl

theorem applyCommitted_cvce (m : AbstractChainState.Node) (c : View × AbstractChainState.QC) :
    cvce (AbstractChainState.applyCommitted m c) = cvce m := by
  unfold AbstractChainState.applyCommitted
  rw [AbstractChainState.learnCommit_eq, AbstractChainState.learnLock_eq]
  exact learnQC_cvce m c.2

theorem applyLearned_cvce (m : AbstractChainState.Node) (c : View × AbstractChainState.QC) :
    cvce (AbstractChainState.applyLearned m c) = cvce m := by
  unfold AbstractChainState.applyLearned
  rw [AbstractChainState.learnCommit_eq]
  exact learnQC_cvce m c.2

theorem applyPrecommitted_cvce (m : AbstractChainState.Node) (c : View × AbstractChainState.QC) :
    cvce (AbstractChainState.applyPrecommitted m c) = cvce m := by
  unfold AbstractChainState.applyPrecommitted
  rw [AbstractChainState.learnLock_eq]
  exact learnQC_cvce m c.2

theorem retarget_cvce (m : AbstractChainState.Node) :
    cvce (AbstractChainState.retarget m) = cvce m :=
  AbstractChainState.retarget_pres cvce (fun _ _ _ => rfl) m

theorem fetchedNode_cvce (d : Time) (m : AbstractChainState.Node) (t : Time) :
    cvce (AbstractChainState.fetchedNode d m t) = cvce m := by
  unfold AbstractChainState.fetchedNode; split <;> rfl

theorem aoQ (m : AbstractChainState.Node) (o : Option AbstractChainState.QC) :
    cvce (AbstractChainState.applyOpt AbstractChainState.learnQC m o) = cvce m :=
  AbstractChainState.applyOpt_pres cvce learnQC_cvce m o

theorem aoL (m : AbstractChainState.Node) (o : Option (View × AbstractChainState.QC)) :
    cvce (AbstractChainState.applyOpt AbstractChainState.applyLearned m o) = cvce m :=
  AbstractChainState.applyOpt_pres cvce applyLearned_cvce m o

theorem aoC (m : AbstractChainState.Node) (o : Option (View × AbstractChainState.QC)) :
    cvce (AbstractChainState.applyOpt AbstractChainState.applyCommitted m o) = cvce m :=
  AbstractChainState.applyOpt_pres cvce applyCommitted_cvce m o

theorem aoPC (m : AbstractChainState.Node) (o : Option (View × AbstractChainState.QC)) :
    cvce (AbstractChainState.applyOpt AbstractChainState.applyPrecommitted m o) = cvce m :=
  AbstractChainState.applyOpt_pres cvce applyPrecommitted_cvce m o

theorem aoP (m : AbstractChainState.Node) (o : Option (View × AbstractChainState.QC)) :
    cvce (AbstractChainState.applyOpt AbstractChainState.applyPrepared m o) = cvce m :=
  AbstractChainState.applyOpt_pres cvce
    (fun m c => by unfold AbstractChainState.applyPrepared; exact learnQC_cvce m c.2) m o

theorem applyContext_cvce (n : AbstractChainState.Node) (ctx : ChainStateAPI.Context) :
    cvce (AbstractChainState.applyContext n ctx) =
      cvce (AbstractChainState.applyOpt AbstractChainState.enter n (ctx.entered ())) := by
  unfold AbstractChainState.applyContext
  dsimp only
  generalize ctx.entered () = o
  have h : cvce (AbstractChainState.applyOpt AbstractChainState.learnQC
    (AbstractChainState.applyOpt AbstractChainState.applyCommitted
      (AbstractChainState.applyOpt AbstractChainState.applyPrecommitted
        (AbstractChainState.applyOpt AbstractChainState.applyPrepared
          (AbstractChainState.applyOpt AbstractChainState.learnQC n
            (ctx.proposalQC ())) (ctx.prepared ())) (ctx.precommitted ()))
      (ctx.committed ())) (ctx.enteredQC ())) = cvce n := by
    rw [aoQ, aoC, aoPC, aoP, aoQ]
  cases o with
  | none => exact h
  | some wp =>
    show cvce (AbstractChainState.enter _ wp) = cvce (AbstractChainState.enter n wp)
    rw [enter_cvce, enter_cvce]
    simp only [cvce, Prod.mk.injEq] at h
    simp only [cvce, h.1, h.2]

theorem nextNode_cvce {P2 Nonce : Type} (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractChainState.State P2)
    (T : AbstractChainState.Transition P2 Nonce) (id : NodeID)
    (nd : AbstractChainState.Node) :
    cvce (AbstractChainState.nextNode pcall crypto S T id nd) = cvce nd ∨
    ∃ ctx l, T.base = .local_ id ctx l ∧
      cvce (AbstractChainState.nextNode pcall crypto S T id nd) =
        cvce (AbstractChainState.applyOpt AbstractChainState.enter nd (ctx.entered ())) := by
  rcases T with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨d, c, l⟩
  · left; simp [AbstractChainState.nextNode]
  · by_cases hid : id = d
    · subst hid
      have e : AbstractChainState.nextNode pcall crypto S ⟨.local_ id c l, abs⟩ id nd =
          AbstractChainState.nextNodeLocal pcall crypto S ⟨.local_ id c l, abs⟩ nd := by
        simp [AbstractChainState.nextNode]
      rw [e]
      unfold AbstractChainState.nextNodeLocal
      cases l
      case timeout t =>
        dsimp only
        split_ifs <;> first
          | (left; rfl)
          | (right
             refine ⟨c, _, rfl, ?_⟩
             rw [← applyContext_cvce]
             split <;>
             (show cvce (AbstractChainState.fetchedNode _ _ _) = _
              rw [fetchedNode_cvce]
              unfold AbstractChainState.timeoutNode
              rw [retarget_cvce]; rfl))
      all_goals
        right
        refine ⟨c, _, rfl, ?_⟩
        rw [← applyContext_cvce]
        dsimp only
        split <;> simp only [retarget_cvce, aoL, aoQ] <;> rfl
    · left
      simp [AbstractChainState.nextNode, hid]

theorem applyOpt_enter_cases (n : AbstractChainState.Node) (o : Option (View × ViewProof)) :
    cvce (AbstractChainState.applyOpt AbstractChainState.enter n o) = cvce n ∨
    ∃ w p, o = some (w, p) ∧ n.curView < w ∧
      cvce (AbstractChainState.applyOpt AbstractChainState.enter n o) =
        (w, ceStep n.commitEntries p) := by
  cases o with
  | none => left; rfl
  | some wp =>
    rcases wp with ⟨w, p⟩
    show cvce (AbstractChainState.enter n (w, p)) = _ ∨ _
    rw [enter_cvce]
    split_ifs with h
    · right
      exact ⟨w, p, rfl, h, by
        show cvce (AbstractChainState.enter n (w, p)) = _
        rw [enter_cvce, if_pos h]⟩
    · left; rfl

variable {M CS P1 P2 Nonce : Type}

section Step

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

theorem honest_step {id : NodeID} {n' : Node}
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id n') :
    ∃ n, HonestNode st.nodes id n ∧
      (cvce n'.first.second = cvce n.first.second ∨
       ∃ ctx l w p, (InvarCover.csTr wf crypto codec st tr qy).base = .local_ id ctx l ∧
         ctx.entered () = some (w, p) ∧ n.first.second.curView < w ∧
         cvce n'.first.second = (w, ceStep n.first.second.commitEntries p)) := by
  obtain ⟨n, hn, hor⟩ := InvarCover.nextState_honest wf pcall0 crypto codec st tr qy hn'
  refine ⟨n, hn, ?_⟩
  rcases hor with rfl | ⟨-, e⟩
  · left; rfl
  · rw [e]
    rcases nextNode_cvce (csPC pcall0 codec) crypto (csSt st)
        (InvarCover.csTr wf crypto codec st tr qy) id n.first.second with h | ⟨ctx, l, hb, h⟩
    · left; exact h
    · rw [h]
      rcases applyOpt_enter_cases n.first.second (ctx.entered ()) with h2 | ⟨w, p, ho, hlt, h2⟩
      · left; exact h2
      · right; exact ⟨ctx, l, w, p, hb, ho, hlt, h2⟩

end Step

end FailureBound

end HotStuffLogServiceRestriction
