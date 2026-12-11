import Lib4H.Chain.LiveTask
import Lib4H.Chain.VoterEntered

open Runtime (NodeID Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction
namespace LiveOpenC
open AbstractHotStuffView
open VoterEntered
variable {P M Nonce : Type}

def VoterEnteredInvar (st : State P) : Prop :=
  ∀ id n, HonestNode st.nodes id n → ∀ u, VoterEnteredNode (viewNode n u)

theorem votesEntered_of (codec : Codec.Bytes (View × M)) (st : State P)
    (hv : VoterEnteredInvar st)
    (hcl : ∀ id n, HonestNode st.nodes id n → CommitVoteLockedAt n) :
    LiveStepInvar.VotesEntered codec st := by
  intro u h
  rcases h with hL | hC
  · rw [istate_nodes] at hL
    unfold AbstractChain.MajorityLeft Quorum.majority Partition.count at hL
    generalize hL' : Dafny.Seq.gen _ _ = L at hL
    have hpos := (List.count_pos_iff (a := true) (l := L)).mp (by simp at hL; omega)
    rw [← hL'] at hpos
    simp only [Dafny.Seq.gen, List.mem_ofFn] at hpos
    obtain ⟨i, hi⟩ := hpos
    have hi' : i.1 < st.nodes.length := by simpa using i.2
    simp only [Fin.getElem_fin, List.getElem_map, Bool.and_eq_true] at hi
    cases hn : st.nodes[i.1]'hi' with
    | none => simp [hn] at hi
    | some n =>
      simp only [hn, Option.map_some, Option.get!_some, interpretNode,
        interpretViewNode] at hi
      have hh : HonestNode st.nodes i.1 n := by
        simp [HonestNode, List.getElem?_eq_getElem hi', hn]
      exact ⟨i.1, n, hh, (hv i.1 n hh u).2.2 hi.2⟩
  · simp only [istate_extra, interpretExtra, interpretCommitted] at hC
    unfold computeCommitSend ifHonest at hC
    dsimp only at hC
    generalize SeqUtil.find _ = id at hC
    split at hC
    · rename_i node hnode
      simp only [viewNodes, List.getElem?_map] at hnode
      cases hn : st.nodes[id]? with
      | none => simp [hn] at hnode
      | some o =>
        cases o with
        | none => simp [hn] at hnode
        | some n =>
          simp only [hn, Option.map_some, Option.some.injEq] at hnode
          subst hnode
          have hcv : (viewNode n u).cvote = true := by
            by_contra hc; simp [viewNode] at hc; simp [hc] at hC
          have hh : HonestNode st.nodes id n := hn
          have hvn := hv id n hh u
          exact ⟨id, n, hh, hvn.1 (hvn.2.1 (hcl id n hh u hcv))⟩
    · simp at hC

theorem votesEntered_holds_of (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (hVE : ∀ st, ChainEdgeInvar pcall0 codec st → VoterEnteredInvar st) :
    ∀ st, ChainEdgeInvar pcall0 codec st → LiveStepInvar.VotesEntered codec st :=
  fun st h => votesEntered_of codec st (hVE st h)
    (fun id n hh => (h.2.2.2.2.clauses id n hh).2.2.1)

theorem votesEntered_holds (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) :
    ∀ st, ChainEdgeInvar pcall0 codec st → LiveStepInvar.VotesEntered codec st :=
  votesEntered_holds_of pcall0 codec
    (fun _ h id n hh => (h.2.2.2.2.clauses id n hh).2.2.2.2.2)

end LiveOpenC
end ChainRestriction
