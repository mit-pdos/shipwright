import Lib4H.HotStuffLogService.SendCovers
import Lib4H.HotStuffLogService.EntryFresh

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace PrecommitCovers

open SendCovers

variable {M CS P1 P2 : Type}

def PrecommitQ (st : State P1 P2) : Prop :=
  ∀ w, (chainSt st).extra.precommitted w = true →
    AbstractChain.PrecommitVotersOk (chainSt st).nodes w

theorem coversAt_of (node : AbstractChain.Node) (w x : View) (hwx : w ≤ x)
    (h : AbstractChain.CoversFrom node w) :
    (!(node.views x).left ||
      match (node.views x).payload with
      | some q => decide (w ≤ q.1.view)
      | none => false) = true := by
  cases hl : (node.views x).left with
  | false => simp
  | true =>
    obtain ⟨q, hq, hle⟩ := h.2 x hwx hl
    simp [hq, hle]

theorem precommitQuorumCovers_of (st : State P1 P2) (h : PrecommitQ st) :
    PrecommitQuorumCovers st := by
  intro w x hwx hp
  have hm := h w hp
  unfold AbstractChain.PrecommitVotersOk at hm
  unfold MajorityCoversAt
  refine majority_gen_mono _ _ rfl rfl _ _ ?_ hm
  intro i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨hs, hc⟩ := hi
  simp only [Bool.and_eq_true]
  exact ⟨hs, coversAt_of _ w x hwx hc⟩

section node

variable {Nonce Pr : Type} (pcall : AbstractChain.PrivateCall Pr) (crypto : Cryptosystem Nonce)
  (S : AbstractChain.State Pr) (T : AbstractChain.Transition Pr Nonce)

theorem ite_cast {α : Type} (C : Prop) [Decidable C] (lft : Bool) (a b : Option α)
    (f : α → Prop) (hl : (lft || decide C) = true) (hf : lft = false)
    (ha : ∃ q, a = some q ∧ f q) : ∃ q, (if C then a else b) = some q ∧ f q := by
  rw [hf, Bool.false_or, decide_eq_true_eq] at hl
  rw [if_pos hl]; exact ha

theorem ite_left {α : Type} (lv : Bool) (D : Prop) [Decidable (¬ lv = true ∧ D)] (a b : α)
    (h : lv = true) : (if (¬ lv = true ∧ D) then a else b) = b :=
  if_neg (fun hc => hc.1 h)

theorem coversFrom_nextNode (id : NodeID) (nd : AbstractChain.Node) (w : View)
    (hpc : ∀ dest ctx l, T.base = .local_ dest ctx l → id = dest →
      AbstractChain.PrepareCovers nd ctx.toReads)
    (h : AbstractChain.CoversFrom nd w) :
    AbstractChain.CoversFrom (AbstractChain.nextNode pcall crypto S T id nd) w := by
  rcases T with ⟨base, abs⟩
  rcases base with g | ⟨dest, ctx, l⟩
  · exact h
  · by_cases hd : id = dest ∧ id < S.nodes.length
    · have hP := hpc dest ctx l rfl hd.1
      simp only [AbstractChain.nextNode, if_pos hd, AbstractChain.nextNodeLocal]
      refine ⟨?_, ?_⟩
      · simp only [AbstractChain.nextViewNode]
        split_ifs with hs
        · exact hs.1.2
        · exact h.1
      · intro x hx hl
        simp only [AbstractChain.nextViewNode] at hl ⊢
        by_cases hvl : (nd.views x).left = true
        · rw [ite_left _ _ _ _ hvl]
          exact h.2 x hx hvl
        · exact ite_cast _ _ _ _ _ hl (Bool.eq_false_iff.mpr hvl) (hP w (Or.inl h.1))
    · simp only [AbstractChain.nextNode, if_neg hd]
      exact h

end node

theorem precommitQ_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : PrecommitQ st := by
  obtain ⟨⟨_, _, _, _, hp, _⟩, _, _⟩ := hi
  intro w hw
  rw [hp w] at hw
  cases hw

section step

variable {Nonce : Type} (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

def PrepareCoversStep : Prop :=
  ∀ dest ctx l, (JoinStep.chainTr wf crypto codec st tr qy).base = .local_ dest ctx l →
    ∀ nd, HonestNode (chainSt st).nodes dest nd → AbstractChain.PrepareCovers nd ctx.toReads

def NewPrecommitVoters : Prop :=
  ∀ w, (chainSt st).extra.precommitted w = false →
    (chainSt (nextState wf pcall0 crypto codec st tr qy)).extra.precommitted w = true →
    AbstractChain.PrecommitVotersOk (chainSt (nextState wf pcall0 crypto codec st tr qy)).nodes w

theorem precommitVotersOk_next (hpc : PrepareCoversStep wf crypto codec st tr qy)
    (w : View) (h : AbstractChain.PrecommitVotersOk (chainSt st).nodes w) :
    AbstractChain.PrecommitVotersOk (chainSt (nextState wf pcall0 crypto codec st tr qy)).nodes w := by
  unfold AbstractChain.PrecommitVotersOk at h ⊢
  refine majority_gen_mono _ _ (EntryFresh.chainLen_next wf pcall0 crypto codec st tr qy)
    (EntryFresh.honestCount_next wf pcall0 crypto codec st tr qy) _ _ ?_ h
  intro i hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf ⊢
  obtain ⟨hs, hcov⟩ := hf
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
  have hi : (i : Nat) < (chainSt st).nodes.length := i.2
  have hx! : (chainSt st).nodes[(i : Nat)]! = some x := by
    rw [getElem!_pos (chainSt st).nodes (i : Nat) hi]; exact hx
  have hxh : HonestNode (chainSt st).nodes (i : Nat) x := honestNode_iff_getElem!.2 hx!
  have hfw := honestNode_iff_getElem!.1
    (VotedStored.honest_chain_fwd wf pcall0 crypto codec st tr qy hxh)
  have hi' : (i : Nat) < (chainSt (nextState wf pcall0 crypto codec st tr qy)).nodes.length := by
    rw [EntryFresh.chainLen_next]; exact hi
  rw [getElem!_pos (chainSt (nextState wf pcall0 crypto codec st tr qy)).nodes (i : Nat) hi'] at hfw
  simp only [hx, Option.get!_some] at hcov
  simp only [Fin.getElem_fin, hfw, Option.get!_some, Option.isSome_some, true_and]
  refine coversFrom_nextNode _ crypto _ _ (i : Nat) x w ?_ hcov
  intro dest ctx l hb hid
  subst hid
  exact hpc _ ctx l hb x hxh

theorem precommitQ_next (hpc : PrepareCoversStep wf crypto codec st tr qy)
    (hnew : NewPrecommitVoters wf pcall0 crypto codec st tr qy) (h : PrecommitQ st) :
    PrecommitQ (nextState wf pcall0 crypto codec st tr qy) := by
  intro w hw
  cases hold : (chainSt st).extra.precommitted w with
  | true => exact precommitVotersOk_next wf pcall0 crypto codec st tr qy hpc w (h w hold)
  | false => exact hnew w hold hw

end step

end PrecommitCovers

end HotStuffLogServiceRestriction
