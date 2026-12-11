import Framework.Linkaux.Spec2

open EnumeratedNetwork (LazySignature Buffer)

namespace SumCodec2

theorem codec1_invertible {M1 M2 : Type} [DecidableEq M1] [DecidableEq M2]
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (h : Codec.Invertible codec) : Codec.Invertible (codec1 codec) := by
  intro x
  have hx := h (.first x)
  simp only [Codec.invertibleFor, beq_iff_eq] at hx ⊢
  simp [codec1, encode1, decode1, hx]

theorem codec2_invertible {M1 M2 : Type} [DecidableEq M1] [DecidableEq M2]
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (h : Codec.Invertible codec) : Codec.Invertible (codec2 codec) := by
  intro x
  have hx := h (.second x)
  simp only [Codec.invertibleFor, beq_iff_eq] at hx ⊢
  simp [codec2, encode2, decode2, hx]

theorem fold2Codec_invertible {M1 M2 : Type} [DecidableEq M1] [DecidableEq M2]
    (c1 : Codec.Bytes M1) (c2 : Codec.Bytes M2) (h1 : Codec.Invertible c1)
    (h2 : Codec.Invertible c2) : Codec.Invertible (fold2Codec c1 c2) := by
  intro msg
  simp only [Codec.invertibleFor, beq_iff_eq]
  cases msg with
  | first x =>
    have hx := h1 x
    simp only [Codec.invertibleFor, beq_iff_eq] at hx
    simp [fold2Codec, fold2Encoder, fold2Decoder, hx]
  | second x =>
    have hx := h2 x
    simp only [Codec.invertibleFor, beq_iff_eq] at hx
    simp [fold2Codec, fold2Encoder, fold2Decoder, hx]

theorem fold2_tagOf_projection {M1 M2 : Type} [DecidableEq M1] [DecidableEq M2]
    (c1 : Codec.Bytes M1) (c2 : Codec.Bytes M2) (x1 : M1) (x2 : M2)
    (h1 : Codec.Invertible c1) (h2 : Codec.Invertible c2) :
    let codec := fold2Codec c1 c2
    codec.dec ((codec1 codec).enc x1) = some (JoinProgram2Sum.U2.first x1) ∧
    codec.dec ((codec2 codec).enc x2) =
      some (JoinProgram2Sum.U2.second x2) := by
  intro codec
  have h := fold2Codec_invertible c1 c2 h1 h2
  have e1 := h (.first x1)
  have e2 := h (.second x2)
  simp only [Codec.invertibleFor, beq_iff_eq] at e1 e2
  exact ⟨e1, e2⟩

end SumCodec2

namespace ProgramBuilderSum2

theorem inertUnderTimeout_from2 {PP1 N1 M1 C1 Q1 PP2 N2 M2 C2 Q2 : Type}
    (p1 : ProgramBuilder.Leaf PP1 N1 Buffer M1 C1 LazySignature Q1)
    (p2 : ProgramBuilder.Leaf PP2 N2 Buffer M2 C2 LazySignature Q2)
    (h1 : JoinNetwork.InertUnderTimeout (ProofBuilder.networkProgram p1))
    (h2 : JoinNetwork.InertUnderTimeout (ProofBuilder.networkProgram p2)) :
    JoinNetwork.InertUnderTimeout
      (ProofBuilder.networkProgram (fold2 ⟨p1, p2⟩)) := by
  intro codec params input hT
  rcases input with ⟨sys, env, ctx, evt⟩
  cases evt with
  | timeout time =>
    have e1 := h1 (SumCodec2.codec1 codec) params.1
      ⟨sys, env, ctx.first, .timeout time⟩ trivial
    have e2 := h2 (SumCodec2.codec2 codec) params.2
      ⟨sys, env, ctx.second, .timeout time⟩ trivial
    simp only [ProofBuilder.networkProgram] at e1 e2 ⊢
    simp [fold2, handle2, init2, eventFor, e1, e2]
  | _ => exact absurd hT id

theorem emptyIsInit_from2 {PP1 N1 M1 C1 Q1 PP2 N2 M2 C2 Q2 : Type}
    (p1 : ProgramBuilder.Leaf PP1 N1 Buffer M1 C1 LazySignature Q1)
    (p2 : ProgramBuilder.Leaf PP2 N2 Buffer M2 C2 LazySignature Q2)
    (h1 : JoinNetwork.EmptyIsInit (ProofBuilder.networkProgram p1))
    (h2 : JoinNetwork.EmptyIsInit (ProofBuilder.networkProgram p2)) :
    JoinNetwork.EmptyIsInit (ProofBuilder.networkProgram (fold2 ⟨p1, p2⟩)) := by
  intro params node hE
  have e1 := h1 params.1 node.1
  have e2 := h2 params.2 node.2
  simp only [JoinNetwork.EmptyIsInitFor, ProofBuilder.networkProgram]
      at e1 e2 hE ⊢
  simp only [fold2, empty2, Bool.and_eq_true] at hE
  obtain ⟨a, b⟩ := hE
  simp only [fold2, init2]
  rw [← e1 a, ← e2 b]

end ProgramBuilderSum2
