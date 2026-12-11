import Lib4H.Chain.RefNodeMore

open Runtime (NodeID Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace RefNodeSame

variable {P M Nonce : Type}

open RefStep

end RefNodeSame

end ChainRestriction

namespace AbstractChain
open ProtocolDefinitions (View ViewProof)
theorem nextViewNode_unreached' {Pr Nonce : Type} (pcall : PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (st : State Pr) (time : Runtime.Time)
    (tr : Transition Pr Nonce) (w : View) (vn : ViewNode)
    {id : NodeID} {ctx : ChainAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ id ctx l) (hr : ¬ ReachesView pcall ctx l w) :
    nextViewNode pcall crypto st time tr w vn = vn := by
  have hown : ownProposal pcall crypto st.extra.priv vn tr w = none := by
    unfold ownProposal; rw [hb]
    cases l with
    | timeout t => exact absurd trivial hr
    | interrupt =>
      simp [ProposeSeen, show ¬ SeesInterrupt pcall ctx .interrupt w from hr,
        EntryVoteStep, voteEntry, EnumeratedNetwork.transitionEvent]
    | message cr src msg ps =>
      have hmv : ¬ pcall.msgView msg = some w := fun h => hr (Or.inl h)
      simp [ProposeSeen, show ¬ SeesInterrupt pcall ctx (.message cr src msg ps) w from
        fun h => hr (Or.inr h), EntryVoteStep, voteEntry,
        EnumeratedNetwork.transitionEvent, hmv]
  unfold nextViewNode
  dsimp only
  rw [hown]
  cases l with
  | timeout t => exact absurd trivial hr
  | interrupt =>
    have hs : ¬ SeesInterrupt pcall ctx (.interrupt : EnumeratedNetwork.LocalTransition Nonce) w := hr
    cases vn
    simp [hb, EnumeratedNetwork.transitionEvent, hs, acceptPay, votePay, phaseCert, commitCert,
      voteEntry, EntryVoteStep, AdoptStep, AcceptStep, PrepareStep, PrecommitStep, CommitStep,
      VoteStep, msgViewOf, ViewChangeStep]
    all_goals (try (intro h; exact absurd h hr))
  | message cr src msg ps =>
    have hm : ¬ pcall.msgView msg = some w := fun h => hr (Or.inl h)
    have hs : ¬ SeesInterrupt pcall ctx (.message cr src msg ps) w := fun h => hr (Or.inr h)
    cases vn
    simp [hb, EnumeratedNetwork.transitionEvent, hs, hm, hr, acceptPay, votePay, phaseCert, commitCert,
      voteEntry, EntryVoteStep, AdoptStep, AcceptStep, PrepareStep, PrecommitStep, CommitStep,
      VoteStep, msgViewOf, ViewChangeStep]
    all_goals (try (intro h; exact absurd h hr))
end AbstractChain

namespace ChainRestriction
namespace RefNodeSame
variable {P M Nonce : Type}
open RefStep

theorem iter_card (xs : List View) (h : xs.Nodup) :
    xs.length = (JoinProgram.setOf_ xs).card := by
  simp [JoinProgram.setOf_, Dafny.Seq.set_, List.toFinset_card_of_nodup h]

theorem notReaches_of_noop (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (evt : Runtime.Event)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) (ctx : ChainAPI.Context)
    (d : NodeID) (l : EnumeratedNetwork.LocalTransition Nonce) (w : View)
    (hevi : l = .interrupt → evt = .interrupt)
    (hevm : ∀ cr src msg ps, l = .message cr src msg ps → ∃ sigs, evt = .message msg sigs)
    (hno : JoinNetwork.baseTransitionAt codec
      (.local_ d (ChainImplementation.context codec evt qy ctx) l) w = .global .noop) :
    ¬ AbstractChain.ReachesView (interpretPrivateCall pcall0 codec) ctx l w := by
  intro hr
  cases l with
  | timeout t => simp [JoinNetwork.baseTransitionAt] at hno
  | interrupt =>
    have he := hevi rfl
    have hs : w = ctx.curView () := hr
    subst he
    simp [JoinNetwork.baseTransitionAt, ChainImplementation.context, hs, JoinProgram.setOf_, Dafny.Seq.set_] at hno
  | message cr src msg ps =>
    obtain ⟨sigs, he⟩ := hevm cr src msg ps rfl
    subst he
    rcases hr with hm | hs
    · simp only [interpretPrivateCall, Option.map_eq_some_iff] at hm
      obtain ⟨⟨v, m⟩, hd, rfl⟩ := hm
      simp [JoinNetwork.baseTransitionAt, hd] at hno
    · cases hd : codec.dec msg with
      | none =>
        simp [AbstractChain.SeesInterrupt, interpretPrivateCall, hd] at hs
      | some vm =>
        obtain ⟨v, m⟩ := vm
        have hs' : w ≠ v ∧ (w = v + 1 ∨ w = ctx.curView ()) := by
          simpa [AbstractChain.SeesInterrupt, interpretPrivateCall, hd] using hs
        have hnd : ([v, v+1] ++ (if (ctx.curView () = v || ctx.curView () = v+1) then []
            else [ctx.curView ()])).Nodup := by
          by_cases hc : (ctx.curView () = v || ctx.curView () = v+1)
          · simp [hc]
          · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
            simp [hc, fun h : v = ctx.curView () => hc.1 h.symm,
              fun h : v + 1 = ctx.curView () => hc.2 h.symm]
            exact ⟨fun h => hc.1 h.symm, fun h => hc.2 h.symm⟩
        have hmem : w ∈ ([v, v+1] ++ (if (ctx.curView () = v || ctx.curView () = v+1) then []
            else [ctx.curView ()])) := by
          by_cases hc : (ctx.curView () = v || ctx.curView () = v+1)
          · simp only [hc, ite_true, List.append_nil, List.mem_cons, List.mem_nil_iff, or_false]
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
            rcases hs'.2 with h | h
            · exact Or.inr h
            · rcases hc with h' | h'
              · exact absurd (h.trans h') hs'.1
              · exact Or.inr (h.trans h')
          · simp only [hc, Bool.false_eq_true, ite_false, List.mem_append, List.mem_cons,
              List.mem_nil_iff, or_false]
            rcases hs'.2 with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
        have hne : ¬ v = w := fun h => hs'.1 h.symm
        simp only [JoinNetwork.baseTransitionAt, ChainImplementation.context, hd,
          hne, ite_false] at hno
        rw [if_pos (iter_card _ hnd), if_pos hmem] at hno
        cases hno

theorem viewStep_unreached (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) (ctr : ChildTr M P Nonce) (cst : AbstractChain.State (Private P))
    (T : AbstractChain.Transition (Private P) Nonce)
    (d : NodeID) (n : Node) (w : View) (x : AbstractHotStuffView.Node)
    {ctx : ChainAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hT : T.base = .local_ d ctx l)
    (hr : ¬ AbstractChain.ReachesView (interpretPrivateCall pcall0 codec) ctx l w)
    (hx : n w = some x) (hj : joinNode pcall0 crypto codec st ctr d n w = some x) :
    interpretViewNode (viewNode (joinNode pcall0 crypto codec st ctr d n) w) =
      AbstractChain.nextViewNode (interpretPrivateCall pcall0 codec) crypto cst
        (interpretNode n).time T w ((interpretNode n).views w) := by
  rw [AbstractChain.nextViewNode_unreached' _ _ _ _ _ _ _ hT hr]
  simp only [interpretNode, viewNode, hx, hj]

theorem hsame_of (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) (ctr : ChildTr M P Nonce) (cst : AbstractChain.State (Private P))
    (T : AbstractChain.Transition (Private P) Nonce)
    (d : NodeID) (n : Node) (w : View) (x : AbstractHotStuffView.Node)
    (evt : Runtime.Event) (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    {ctx : ChainAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : ctr.base = .local_ d (ChainImplementation.context codec evt qy ctx) l)
    (hT : T.base = .local_ d ctx l)
    (hevi : l = .interrupt → evt = .interrupt)
    (hevm : ∀ cr src msg ps, l = .message cr src msg ps → ∃ sigs, evt = .message msg sigs)
    (hno : JoinNetwork.baseTransitionAt codec ctr.base w = .global .noop)
    (hx : n w = some x) (hj : joinNode pcall0 crypto codec st ctr d n w = some x) :
    interpretViewNode (viewNode (joinNode pcall0 crypto codec st ctr d n) w) =
      AbstractChain.nextViewNode (interpretPrivateCall pcall0 codec) crypto cst
        (interpretNode n).time T w ((interpretNode n).views w) := by
  rw [hb] at hno
  exact viewStep_unreached pcall0 crypto codec st ctr cst T d n w x hT
    (notReaches_of_noop pcall0 codec evt qy ctx d l w hevi hevm hno) hx hj

end RefNodeSame

end ChainRestriction
