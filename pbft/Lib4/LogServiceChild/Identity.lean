import Framework.Link.Identity
import Framework.Linkaux.OkFrom
import Lib4.LogServiceChild.Join
import Lib4.Log.Side
import Lib4.Epochs.MultiviewRestriction

open Runtime (NodeID Event)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogServiceChildIdentity

def PartOk {PC PP M NN : Type} {S : ProofBuilder.Sig PP PC M}
    (vx : ProofBuilder.Vertex S NN) : Prop :=
  ∀ crypto codec pcall, Equivalence_.Relation vx.Eqvqy ∧ (∀ c, vx.Eqvctx c c) ∧
    ProofBuilder.QueryValidCompatible vx.Eqvqy (vx.Qyp crypto codec pcall) ∧
    ∀ (st : S.State) (tr : S.Transition NN) g, tr.base = .global g →
      vx.extra' crypto codec pcall st tr = st.extra

theorem wrap_off {Nonce C S N : Type} (ctx0 : C) (st : ProofBuilder.AbstractState S N)
    (dest : NodeID) (ctx : C) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hnl : ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)) :
    AbstractProtocol2Sum.wrapTransition ctx0 st (.local_ dest ctx l) =
      AbstractProtocol2Sum.wrapTransition ctx0 st (.local_ dest ctx0 l) := by
  simp only [AbstractProtocol2Sum.wrapTransition, hnl, ite_false]

section join

variable {PP1 M1 PC1 PP2 M2 PC2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}

theorem transition1_off (vx1 : ProofBuilder.Vertex S1 NN) (vx2 : ProofBuilder.Vertex S2 NN)
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (st : (AbstractProtocol2Sum.sig S1 S2).State)
    (abs : (AbstractProtocol2Sum.sig S1 S2).ExtraTransition) (dest : NodeID)
    (ctx : JoinProgram2Sum.X2 S1.Context S2.Context) (l : EnumeratedNetwork.LocalTransition NN)
    (hnl : ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)) :
    AbstractProtocol2Sum.transition1 codec (AbstractProtocol2Sum.spec vx1 vx2).ctx0 st
        { base := .local_ dest ctx l, abs := abs } =
      AbstractProtocol2Sum.transition1 codec (AbstractProtocol2Sum.spec vx1 vx2).ctx0 st
        { base := .local_ dest (AbstractProtocol2Sum.spec vx1 vx2).ctx0 l, abs := abs } := by
  simp only [AbstractProtocol2Sum.transition1, wrap_off _ st dest ctx l hnl]

theorem transition2_off (vx1 : ProofBuilder.Vertex S1 NN) (vx2 : ProofBuilder.Vertex S2 NN)
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (st : (AbstractProtocol2Sum.sig S1 S2).State)
    (abs : (AbstractProtocol2Sum.sig S1 S2).ExtraTransition) (dest : NodeID)
    (ctx : JoinProgram2Sum.X2 S1.Context S2.Context) (l : EnumeratedNetwork.LocalTransition NN)
    (hnl : ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)) :
    AbstractProtocol2Sum.transition2 codec (AbstractProtocol2Sum.spec vx1 vx2).ctx0 st
        { base := .local_ dest ctx l, abs := abs } =
      AbstractProtocol2Sum.transition2 codec (AbstractProtocol2Sum.spec vx1 vx2).ctx0 st
        { base := .local_ dest (AbstractProtocol2Sum.spec vx1 vx2).ctx0 l, abs := abs } := by
  simp only [AbstractProtocol2Sum.transition2, wrap_off _ st dest ctx l hnl]

theorem partOk_join (vx1 : ProofBuilder.Vertex S1 NN) (vx2 : ProofBuilder.Vertex S2 NN)
    (h1 : PartOk vx1) (h2 : PartOk vx2) : PartOk (AbstractProtocol2Sum.spec vx1 vx2) := by
  intro crypto codec pcall
  obtain ⟨r1, c1, q1, f1⟩ := h1 crypto (AbstractProtocol2Sum.codec1 codec) pcall.first
  obtain ⟨r2, c2, q2, f2⟩ := h2 crypto (AbstractProtocol2Sum.codec2 codec) pcall.second
  refine ⟨⟨fun x y => ?_, fun x y z h => ?_⟩, fun c => ⟨c1 _, c2 _⟩, ?_, ?_⟩
  · simp only [AbstractProtocol2Sum.spec, AbstractProtocol2Sum.Equivalence]
    rw [r1.1, r2.1]
  · simp only [AbstractProtocol2Sum.spec, AbstractProtocol2Sum.Equivalence] at h ⊢
    exact ⟨r1.2 _ _ _ ⟨h.1.1, h.2.1⟩, r2.2 _ _ _ ⟨h.1.2, h.2.2⟩⟩
  · intro st id evt qy qy' h
    simp only [AbstractProtocol2Sum.spec, AbstractProtocol2Sum.Equivalence,
      AbstractProtocol2Sum.QueryOk] at h ⊢
    rw [q1 _ _ _ _ _ h.1, q2 _ _ _ _ _ h.2]
  · intro st tr g hg
    obtain ⟨base, abs⟩ := tr
    simp only at hg
    subst hg
    simp only [AbstractProtocol2Sum.spec, AbstractProtocol2Sum.extra]
    rw [f1 _ _ g rfl, f2 _ _ g rfl]
    rfl

theorem identityOk_join (vx1 : ProofBuilder.Vertex S1 NN) (vx2 : ProofBuilder.Vertex S2 NN)
    (h1 : PartOk vx1) (h2 : PartOk vx2) :
    ProofBuilderIdentity.IdentityOk (AbstractProtocol2Sum.spec vx1 vx2) := by
  intro crypto codec pcall
  obtain ⟨r, c, q, f⟩ := partOk_join vx1 vx2 h1 h2 crypto codec pcall
  refine ⟨r, c, q, fun st tr htr => ?_, fun st abs dest ctx l hnl => ?_⟩
  · obtain ⟨base, abs⟩ := tr
    rcases htr with h | ⟨h, -⟩ <;> simp only at h <;> exact f _ _ _ h
  · have e1 := transition1_off vx1 vx2 codec st abs dest ctx l hnl
    have e2 := transition2_off vx1 vx2 codec st abs dest ctx l hnl
    refine ⟨?_, fun id n _ => ?_, fun t => ?_⟩
    · simp only [AbstractProtocol2Sum.spec, AbstractProtocol2Sum.extra] at e1 e2 ⊢
      rw [← e1, ← e2]
    · simp only [AbstractProtocol2Sum.spec, AbstractProtocol2Sum.node] at e1 e2 ⊢
      rw [← e1, ← e2]
    · cases t <;>
        simp only [AbstractProtocol2Sum.spec, AbstractProtocol2Sum.Fair] at e1 e2 ⊢ <;>
        first | rw [← e1] | rw [← e2]

end join

theorem partOk_log {P1 M Nonce : Type} :
    PartOk (AbstractLog.spec (Private := P1) (M := M) (Nonce := Nonce)) := by
  intro crypto codec pcall
  refine ⟨LogRestriction.side_query_relation, fun _ => rfl, ?_, ?_⟩
  · intro st id evt qy qy' h
    rw [LogRestriction.queryEquivalence_eq h]
  · intro st tr g hg
    simp [AbstractLog.spec, ProofBuilder.Vertex.build, AbstractLog.nextBase, hg]

theorem partOk_epochs {P4 Msg Nonce : Type} :
    PartOk (AbstractEpochs.spec (Private := P4) (Message := Msg) (Nonce := Nonce)) := by
  intro crypto codec pcall
  refine ⟨EpochMultiviewRestriction.side_query_relation, fun _ => rfl, ?_, ?_⟩
  · intro st id evt qy qy' h
    exact ⟨EpochMultiviewRestriction.queryValid_equivalent _ _ st id evt qy qy' h,
      EpochMultiviewRestriction.queryValid_equivalent _ _ st id evt qy' qy
        (EpochMultiviewRestriction.queryEquivalence_symmetric _ _ h)⟩
  · intro st tr g hg
    simp [AbstractEpochs.spec, ProofBuilder.Vertex.build, AbstractEpochs.nextBase, hg]

theorem partOk_lm {P2 Nonce : Type} :
    PartOk (AbstractLogManager.spec (Private := P2) (Nonce := Nonce)) := by
  intro crypto codec pcall
  refine ⟨ProofBuilder.relation_eq, fun _ => rfl, ProofBuilder.queryValidCompatible_eq _, ?_⟩
  intro st tr g hg
  simp [AbstractLogManager.spec, ProofBuilder.Vertex.build, AbstractLogManager.nextBase, hg]

theorem partOk_cr {Nonce : Type} :
    PartOk (AbstractCoreReq.spec (Nonce := Nonce)) := by
  intro crypto codec pcall
  refine ⟨ProofBuilder.relation_eq, fun _ => rfl, ProofBuilder.queryValidCompatible_eq _, ?_⟩
  intro st tr g hg
  simp [AbstractCoreReq.spec, ProofBuilder.Vertex.build, AbstractCoreReq.nextBase, hg]

variable {M P1 P2 P4 Nonce : Type}

theorem identityOk :
    ProofBuilderIdentity.IdentityOk
      (LogServiceJoin.spec (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)) :=
  identityOk_join _ _
    (partOk_join _ _ partOk_log (partOk_join _ _ partOk_lm partOk_cr)) partOk_epochs

end LogServiceChildIdentity
