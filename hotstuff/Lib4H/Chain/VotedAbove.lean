import Lib4H.Chain.ContextLink
import Lib4H.HotStuff.BlockCodec

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open Classical

namespace ChainRestriction

theorem votedAbove_step (n n' : Node) (r : ChainAPI.Reads)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (hold : VotedAboveAt n) (hcl : CommitVoteLockedAt n)
    (hS1 : ∀ w c, (viewNode n w).lock = some c →
      ∃ l, r.lockedQC () = some l ∧ w ≤ l.view)
    (hcov : VoteCovered (viewNode n) r)
    (hc : ∀ v, (viewNode n' v).cvote = true →
      (viewNode n v).cvote = true ∨ ¬ r.curView () > v)
    (hp : ∀ u val pay, (viewNode n' u).pvote = some (val, pay) →
      (viewNode n u).pvote = some (val, pay) ∨
      ((ChainImplementation.viewReads r qy u).mayVote pay = true ∧
        (u ≤ r.curView () ∨
          ∀ v, v < u → (viewNode n' v).cvote = true →
            (viewNode n v).cvote = true))) :
    VotedAboveAt n' := by
  intro v u val pay hvu hcv hpv
  rcases hp u val pay hpv with hold_p | ⟨hmay, hord⟩
  ·
    rcases hc v hcv with hcold | hnot
    · exact hold v u val pay hvu hcold hold_p
    · exfalso
      have := hcov u (by rw [hold_p]; rfl)
      exact hnot (lt_of_lt_of_le hvu this)
  ·
    have hcold : (viewNode n v).cvote = true := by
      rcases hord with hu | hno
      · rcases hc v hcv with hcold | hnot
        · exact hcold
        · exact absurd (lt_of_lt_of_le hvu hu) hnot
      · exact hno v hvu hcv
    have hl := hcl v hcold
    obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp hl
    exact votedAbove_prepare_after_commit r qy u v pay hmay (hS1 v c hc')

def ProofDecodes (x : AbstractHotStuffView.Node) : Prop :=
  ∀ p, x.vproof = some p → (AbstractChain.proposalBlock p.1).isSome = true

theorem voteCovered_of_acceptCovered (n : Node) (r : ChainAPI.Reads)
    (hheld : ∀ u, (viewNode n u).pvote.isSome = true →
      (viewNode n u).vproof.isSome = true)
    (hdec : ∀ u, ProofDecodes (viewNode n u))
    (hS2 : AbstractChain.AcceptCovered (interpretNode n) r) :
    VoteCovered (viewNode n) r := by
  intro u hu
  apply hS2 u
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hheld u hu)
  have := hdec u p hp
  simp only [interpretNode, interpretViewNode, hp, Option.bind_some]
  exact this

end ChainRestriction

namespace ChainRestriction

open AbstractHotStuffView in
theorem messageViewProof_unseals {P : Type} (pcall : PrivateCall P)
    (unseal_ : PreprepareAPI.UnsealQ) (stopped : Bool) (priv : P) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Runtime.Signature) (p : ViewProof)
    (h : messageViewProof pcall unseal_ stopped priv id msg sigs = some p) :
    (unseal_ p ()).isSome = true := by
  unfold messageViewProof at h
  simp only at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; assumption
    · split at h
      · split at h
        · simp only [Option.some.injEq] at h; subst h; rename_i hc; exact hc.1
        · cases h
      · cases h
  · split at h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; rename_i hc; exact hc.1
      · cases h
    · cases h

open AbstractHotStuffView in
theorem nextNodeLocal_proofDecodes {M P Nonce : Type} (pcall : PrivateCall P)
    (crypto : EnumeratedNetwork.Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce)
    (hold : ProofDecodes st.node)
    (hctx : ∀ dest ctx l, tr.base = .local_ dest ctx l →
      (∀ p, (ctx.unseal_ p ()).isSome = true →
        (AbstractChain.proposalBlock p).isSome = true) ∧
      (∀ val pay oc, ctx.interrupt () = .propose val pay oc →
        (AbstractChain.proposalBlock pay).isSome = true)) :
    ProofDecodes (nextNodeLocal pcall crypto codec st tr) := by
  intro q hq
  rw [ViewStep.nextNodeLocal_vproof] at hq
  cases hb : tr.base with
  | global _ => rw [hb] at hq; exact hold q hq
  | local_ dest ctx l =>
    rw [hb] at hq
    simp only at hq
    obtain ⟨hu, hi⟩ := hctx dest ctx l hb
    unfold nextNodeViewProof at hq
    rw [hb] at hq
    simp only at hq
    repeat' (first
      | exact hold q hq
      | (simp only [Option.some.injEq] at hq; subst hq
         first
          | exact hi _ _ _ (by assumption)
          | exact hu _ (messageViewProof_unseals _ _ _ _ _ _ _ _ (by assumption)))
      | split at hq)

theorem contextDecodes_viewReads (ctx : ChainAPI.Context)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) (w : View) :
    (∀ p, ((ChainImplementation.viewReads ctx.toReads qy w).unseal_ p
        ()).isSome = true → (AbstractChain.proposalBlock p).isSome = true) ∧
    (∀ val pay oc, ChainImplementation.viewInterrupt ctx w () =
        .propose val pay oc →
      (AbstractChain.proposalBlock pay).isSome = true) := by
  refine ⟨fun p hp => ?_, fun val pay oc hi => ?_⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hp
    obtain ⟨q, hd, -⟩ := unsealProposal_some ctx.toReads qy w p v hv
    simp [AbstractChain.proposalBlock, hd]
  · simp only [ChainImplementation.viewInterrupt] at hi
    split at hi
    · split at hi
      · simp only [HotStuffViewAPI.InterruptR.propose.injEq] at hi
        obtain ⟨-, hpay, -⟩ := hi
        subst hpay
        simp [AbstractChain.proposalBlock,
          HotStuffBlock.decodeProposal_encodeProposal]
      · cases hi
    · split at hi <;> cases hi
    · cases hi

end ChainRestriction

namespace ChainRestriction

theorem hp_of_stepFacts (n n' : Node) (r : ChainAPI.Reads)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (msgv : Option View) (entersNext : View → Prop)
    (hcnew : ∀ v, (viewNode n' v).cvote = true →
      (viewNode n v).cvote = true ∨
      (msgv = some v ∧ ¬ entersNext v ∧ ¬ r.curView () > v))
    (hheldcov : ∀ u, (viewNode n u).vproof.isSome = true → u ≤ r.curView ())
    (hpnew : ∀ u val pay, (viewNode n' u).pvote = some (val, pay) →
      (viewNode n u).pvote = some (val, pay) ∨
      ((ChainImplementation.viewReads r qy u).mayVote pay = true ∧
        ((viewNode n u).vproof.isSome = true ∨ msgv = some u ∨
          u ≤ r.curView () ∨
          ∃ v, u = v + 1 ∧ msgv = some v ∧ entersNext v))) :
    ∀ u val pay, (viewNode n' u).pvote = some (val, pay) →
      (viewNode n u).pvote = some (val, pay) ∨
      ((ChainImplementation.viewReads r qy u).mayVote pay = true ∧
        (u ≤ r.curView () ∨
          ∀ v, v < u → (viewNode n' v).cvote = true →
            (viewNode n v).cvote = true)) := by
  intro u val pay hp
  rcases hpnew u val pay hp with h | ⟨hmay, hw⟩
  · exact Or.inl h
  · refine Or.inr ⟨hmay, ?_⟩
    rcases hw with hheld | hmu | hcur | ⟨v0, hu, hmv, hen⟩
    · exact Or.inl (hheldcov u hheld)
    · right
      intro v hvu hcv
      rcases hcnew v hcv with h | ⟨hmv, -, -⟩
      · exact h
      · rw [hmu] at hmv; cases hmv; exact absurd hvu (lt_irrefl _)
    · exact Or.inl hcur
    · right
      intro v hvu hcv
      rcases hcnew v hcv with h | ⟨hmv', hne, -⟩
      · exact h
      · rw [hmv] at hmv'; cases hmv'; exact absurd hen hne

theorem votedAbove_step_of_facts (n n' : Node) (r : ChainAPI.Reads)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (msgv : Option View) (entersNext : View → Prop)
    (hold : VotedAboveAt n) (hcl : CommitVoteLockedAt n)
    (hS1 : ∀ w c, (viewNode n w).lock = some c →
      ∃ l, r.lockedQC () = some l ∧ w ≤ l.view)
    (hcov : VoteCovered (viewNode n) r)
    (hheldcov : ∀ u, (viewNode n u).vproof.isSome = true → u ≤ r.curView ())
    (hcnew : ∀ v, (viewNode n' v).cvote = true →
      (viewNode n v).cvote = true ∨
      (msgv = some v ∧ ¬ entersNext v ∧ ¬ r.curView () > v))
    (hpnew : ∀ u val pay, (viewNode n' u).pvote = some (val, pay) →
      (viewNode n u).pvote = some (val, pay) ∨
      ((ChainImplementation.viewReads r qy u).mayVote pay = true ∧
        ((viewNode n u).vproof.isSome = true ∨ msgv = some u ∨
          u ≤ r.curView () ∨
          ∃ v, u = v + 1 ∧ msgv = some v ∧ entersNext v))) :
    VotedAboveAt n' :=
  votedAbove_step n n' r qy hold hcl hS1 hcov
    (fun v hv => by
      rcases hcnew v hv with h | ⟨-, -, h⟩
      · exact Or.inl h
      · exact Or.inr h)
    (hp_of_stepFacts n n' r qy msgv entersNext hcnew hheldcov hpnew)

end ChainRestriction
