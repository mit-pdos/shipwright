import Lib4H.Chain.CheckStable
import Lib4H.Chain.EdgeStep

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

section JoinCerts

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)

noncomputable abbrev joinNode (id : NodeID) (n : Node) : Node :=
  ProofBuilder.treeOverNatVertexNode
    (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
    crypto codec pcall0 st tr id n

noncomputable abbrev joinExtra : ExtraState P :=
  ProofBuilder.treeOverNatVertexExtra
    (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
    crypto codec pcall0 st tr

theorem joinNodes_honest_pre (id : NodeID) (n' : Node)
    (h : HonestNode (joinNodes pcall0 crypto codec st tr) id n') :
    ∃ n, HonestNode st.nodes id n ∧
      n' = joinNode pcall0 crypto codec st tr id n := by
  have hl : id < (joinNodes pcall0 crypto codec st tr).length :=
    (List.getElem?_eq_some_iff.mp h).1
  have hi : id < st.nodes.length := by
    rw [joinNodes_length] at hl; exact hl
  have h' : (joinNodes pcall0 crypto codec st tr)[id]? = some (some n') := h
  rw [List.getElem?_eq_getElem hl, joinNodes_getElem pcall0 crypto codec st tr
    id hi] at h'
  cases hn : st.nodes[id] with
  | none => rw [hn] at h'; simp at h'
  | some n =>
    rw [hn] at h'
    simp only [Option.map_some, Option.some.injEq] at h'
    refine ⟨n, ?_, h'.symm⟩
    show st.nodes[id]? = some (some n)
    rw [List.getElem?_eq_getElem hi, hn]

theorem joinNodes_cvoteLocked (id : NodeID) (n : Node)
    (h : CommitVoteLockedAt n) :
    CommitVoteLockedAt (joinNode pcall0 crypto codec st tr id n) :=
  fun v => joinNode_cvoteLocked pcall0 crypto codec st tr id n v (h v)

theorem joinNodes_votedHeld (id : NodeID) (n : Node) (h : VotedHeld n) :
    VotedHeld (joinNode pcall0 crypto codec st tr id n) :=
  fun u => joinNode_votedHeld pcall0 crypto codec st tr id n u (h u)

theorem joinStep_liveViews (h : LiveViews st) :
    LiveViews ({ st with extra := joinExtra pcall0 crypto codec st tr,
                         nodes := joinNodes pcall0 crypto codec st tr } :
      State P) := by
  intro w
  obtain ⟨hx, hn⟩ := h w
  refine ⟨joinExtra_live pcall0 crypto codec st tr w hx, ?_⟩
  intro i hi m hm
  have hi0 : i < st.nodes.length := by
    simpa [joinNodes_length] using hi
  have hg := joinNodes_getElem pcall0 crypto codec st tr i hi0
  simp only at hm
  rw [hm] at hg
  cases hn0 : st.nodes[i] with
  | none => rw [hn0] at hg; cases hg
  | some n =>
    rw [hn0] at hg
    simp only [Option.map_some, Option.some.injEq] at hg
    subst hg
    exact joinNode_live pcall0 crypto codec st tr i n w hx (hn i hi0 n hn0)

end JoinCerts

end ChainRestriction
