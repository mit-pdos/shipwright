import Lib4H.Chain.VotedAbove
import Lib4H.Chain.Stability
import Lib4H.Chain.EdgeInit
import Lib4H.Chain.VoterEntered

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open Classical

namespace ChainRestriction

def VotedHeld (n : Node) : Prop :=
  ∀ u, (viewNode n u).pvote.isSome = true → (viewNode n u).vproof.isSome = true

def NodeClauses {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (n : Node) : Prop :=
  (∀ u, VoteSoundAt pcall0 codec st u (viewNode n u)) ∧ VotedAboveAt n ∧
  CommitVoteLockedAt n ∧ VotedHeld n ∧ (∀ u, ProofDecodes (viewNode n u)) ∧
  (∀ u, VoterEntered.VoterEnteredNode (viewNode n u))

theorem heldCovered (n : Node) (r : ChainAPI.Reads)
    (hdec : ∀ u, ProofDecodes (viewNode n u))
    (hS2 : AbstractChain.AcceptCovered (interpretNode n) r) :
    ∀ u, (viewNode n u).vproof.isSome = true → u ≤ r.curView () := by
  intro u hu
  apply hS2 u
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hu
  have := hdec u p hp
  simp only [interpretNode, interpretViewNode, hp, Option.bind_some]
  exact this

theorem edgeStep_node {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st st' : State P) (n n' : Node)
    (r : ChainAPI.Reads) (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (msgv : Option View) (entersNext : View → Prop)
    (hold : NodeClauses pcall0 codec st n)
    (hS1 : AbstractChain.LockCovers (interpretNode n) r)
    (hS2 : AbstractChain.AcceptCovered (interpretNode n) r)
    (hq : CheckAnyAgrees pcall0 codec qy st)
    (hcheck : ∀ c v, privateCheckAny pcall0 codec (interpretPrivate st) c =
      some v → privateCheckAny pcall0 codec (interpretPrivate st') c = some v)
    (hcl' : CommitVoteLockedAt n → CommitVoteLockedAt n')
    (hheld' : VotedHeld n → VotedHeld n')
    (hve' : (∀ u, VoterEntered.VoterEnteredNode (viewNode n u)) →
      ∀ u, VoterEntered.VoterEnteredNode (viewNode n' u))
    (hdec' : ∀ u, ProofDecodes (viewNode n' u))
    (hcnew : ∀ v, (viewNode n' v).cvote = true →
      (viewNode n v).cvote = true ∨
      (msgv = some v ∧ ¬ entersNext v ∧ ¬ r.curView () > v))
    (hpnew : ∀ u val pay, (viewNode n' u).pvote = some (val, pay) →
      (viewNode n u).pvote = some (val, pay) ∨
      (((ChainImplementation.unsealProposal r qy u pay).get ()).isSome = true ∧
        val = ((ChainImplementation.unsealProposal r qy u pay).get ()).get!.1 ∧
        (ChainImplementation.viewReads r qy u).mayVote pay = true ∧
        ((viewNode n u).vproof.isSome = true ∨ msgv = some u ∨
          u ≤ r.curView () ∨
          ∃ v, u = v + 1 ∧ msgv = some v ∧ entersNext v))) :
    NodeClauses pcall0 codec st' n' := by
  obtain ⟨hsound, habove, hcl, hheld, hdec, hve⟩ := hold
  refine ⟨?_, ?_, hcl' hcl, hheld' hheld, hdec', hve' hve⟩
  ·
    intro u val pay hp
    rcases hpnew u val pay hp with hold_p | ⟨hu, hval, -, -⟩
    · exact voteSoundAt_mono pcall0 codec st st' hcheck u _ (hsound u) val pay
        hold_p
    · have := voteSound_of_unseal pcall0 codec qy st hq r u pay hu
      obtain ⟨prop, hd, hv, hext, hpar⟩ := this
      have hs : VoteSoundAt pcall0 codec st u
          { AbstractHotStuffView.initNode with pvote := some (val, pay) } := by
        intro val' pay' hp'
        simp only [Option.some.injEq, Prod.mk.injEq] at hp'
        obtain ⟨rfl, rfl⟩ := hp'
        exact ⟨prop, hd, by rw [hval, hv], hext, hpar⟩
      exact voteSoundAt_mono pcall0 codec st st' hcheck u _ hs val pay rfl
  ·
    have hcov := voteCovered_of_acceptCovered n r hheld hdec hS2
    exact votedAbove_step_of_facts n n' r qy msgv entersNext habove hcl hS1
      hcov (heldCovered n r hdec hS2) hcnew
      (fun u val pay hp => by
        rcases hpnew u val pay hp with h | ⟨-, -, hmay, hw⟩
        · exact Or.inl h
        · exact Or.inr ⟨hmay, hw⟩)

theorem edgeStep_edgeInvar {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st' : State P)
    (hnodes : ∀ id n', HonestNode st'.nodes id n' →
      NodeClauses pcall0 codec st' n')
    (hvc' : ViewChecksVoted pcall0 codec st')
    (hnc' : NodeCertsChecked pcall0 codec st') :
    EdgeInvar pcall0 codec st' ∧ VotesInvar pcall0 codec st' := by
  have hv : VotesInvar pcall0 codec st' := fun id n hn =>
    ⟨(hnodes id n hn).1, (hnodes id n hn).2.1⟩
  refine ⟨⟨chainInvar_of_views pcall0 codec st' hv hvc' hnc', fun id n hn =>
    ⟨(hnodes id n hn).1, (hnodes id n hn).2.1, (hnodes id n hn).2.2.1⟩⟩, hv⟩

theorem nodeClauses_init {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (h : InitRecords st.nodes) :
    ∀ id n, HonestNode st.nodes id n → NodeClauses pcall0 codec st n := by
  intro id n hn
  obtain ⟨⟨-, hnode⟩, -, -⟩ := edgeInvar_of_initRecords pcall0 codec st h
  obtain ⟨hs, ha, hc⟩ := hnode id n hn
  refine ⟨hs, ha, hc, fun u hu => ?_, fun u p hp => ?_, fun u => ?_⟩
  · rw [h id n u hn] at hu; simp [AbstractHotStuffView.initNode] at hu
  · rw [h id n u hn] at hp; simp [AbstractHotStuffView.initNode] at hp
  · rw [h id n u hn]; exact VoterEntered.voterEnteredNode_init

end ChainRestriction
