import Lib4H.Chain.RefAssemble
import Lib4H.Chain.InvarCtx

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)

namespace ChainRestriction

namespace CtxGaps

variable {M P Nonce : Type}

def HeldOkInvar (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st : State P, ChainEdgeInvar pcall0 codec st → InvarCtx.HeldOk pcall0 codec st

def SendOkInvar (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st : State P, ChainEdgeInvar pcall0 codec st → InvarCtx.SendOk pcall0 codec st

theorem honest_interpret {st : State P} {id : NodeID} {n : Node}
    (h : HonestNode st.nodes id n) :
    HonestNode (st.nodes.map (Option.map interpretNode)) id (interpretNode n) := by
  unfold HonestNode at h ⊢
  rw [List.getElem?_map, h]; rfl

theorem gaps_of_S3 (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (r : ChainAPI.Reads)
    (hheld : InvarCtx.HeldOk pcall0 codec st)
    (hsend : InvarCtx.SendOk pcall0 codec st)
    (d : NodeID) (dn : Node) (hdn : HonestNode st.nodes d dn)
    (hS3 : ∀ id' node', HonestNode (st.nodes.map (Option.map interpretNode)) id' node' →
      AbstractChain.RequestsChecked (interpretExtra st) node' r)
    (w : View) :
    RefContext.HeldUnseal pcall0 codec st r w ∧
      RefContext.SendUnseals pcall0 codec st r w := by
  refine ⟨RefContext.heldUnseal_of pcall0 codec st r w
    (InvarCtx.heldProposalOk_of pcall0 codec st r w hheld ?_),
    InvarCtx.sendUnseals_of pcall0 codec st r w hsend ?_⟩
  · intro id n p rq hn hv hd hrq
    refine hS3 id (interpretNode n) (honest_interpret hn) w p.block rq (Or.inl ?_) hrq
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hv
    rw [hx] at hd
    simp only [Option.get!_some] at hd
    simp only [interpretNode, interpretViewNode, hx, Option.bind_some,
      AbstractChain.proposalBlock, hd, Option.map_some]
  · intro e val pay p rq he hs hd hrq
    obtain ⟨p', rq', hd', -, hval⟩ := hsend w e val pay he hs
    rw [hd] at hd'; cases hd'
    refine hS3 d (interpretNode dn) (honest_interpret hdn) w p.block rq (Or.inr ?_) hrq
    simp [interpretExtra, he, hs, hval, AbstractChain.blockOf,
      HotStuffBlock.blockOfValue, HotStuffBlock.decodeBlock_encodeBlock]

theorem contextGaps_of (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hheld : HeldOkInvar pcall0 codec) (hsend : SendOkInvar pcall0 codec) :
    RefAssemble.ContextGaps pcall0 params crypto codec := by
  intro st tr q d c l hb hd hsome hI _ hA w
  have hdn : ∃ dn, HonestNode st.nodes d dn := by
    rw [getElem!_pos st.nodes d hd] at hsome
    obtain ⟨dn, hdn⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨dn, by simp [HonestNode, hd, hdn]⟩
  obtain ⟨dn, hdn⟩ := hdn
  simp only [aCond, ProofBuilder.ContextStepAt, AbstractChain.contextStep,
    AbstractChain.ContextStep, hb] at hA
  have hN : (ProofBuilder.semiInterpretStateExtra codec
      (refinement pcall0 params crypto).refst
      (refinement pcall0 params crypto).refn st).nodes =
      st.nodes.map (Option.map interpretNode) :=
    istate_nodes codec st
  rw [hN] at hA
  obtain ⟨-, -, hS3, -⟩ := hA (interpretNode dn) (honest_interpret hdn)
  exact gaps_of_S3 pcall0 codec st c.toReads (hheld st hI) (hsend st hI) d dn hdn
    hS3 w

end CtxGaps

end ChainRestriction
