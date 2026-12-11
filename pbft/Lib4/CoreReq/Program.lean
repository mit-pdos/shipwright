import Lib4.Pbft3.CoreReqImplementation
import Framework.Link.Spec

open EnumeratedNetwork (Buffer LazySignature)

namespace CoreReqProgram

theorem codec_invertible :
    Codec.Invertible CoreReqImplementation.leafCodec := by
  intro m
  cases m <;> simp [Codec.invertibleFor, CoreReqImplementation.leafCodec,
    CoreSplitCodec.reqToOld, CoreSplitCodec.reqOfOld, CoreImplementation.encodeMessage,
    CoreImplementation.decodeMessage]

theorem inertUnderTimeout :
    JoinNetwork.InertUnderTimeout (ProofBuilder.networkProgram
      (CoreReqImplementation.leaf (Env := Buffer)
        (LazySig := LazySignature))) := by
  intro codec params input he
  rcases input with ⟨sys, env, ctx, evt⟩
  cases evt with
  | timeout t =>
    have h := CoreReqImplementation.handleHelper_asleep codec
      (CoreReqImplementation.init params)
      (Runtime.Input.atNodes params.dir ⟨sys, env, ctx, .timeout t⟩) rfl t rfl
    show CoreReqImplementation.handleHelperD codec (CoreReqImplementation.initD params)
      (Runtime.Input.atNodes params.dir ⟨sys, env, ctx, .timeout t⟩) =
        (CoreReqImplementation.initD params, env)
    simp only [CoreReqImplementation.handleHelperD, Runtime.Input.atNodes] at h ⊢
    simp only [CoreReqImplementation.settle, CoreReqImplementation.initD,
      CoreReqImplementation.applyAll, CoreReqImplementation.NodeD.pend_mk,
      List.reverse_nil, List.foldl_nil] at h ⊢
    rw [h]
  | _ => exact he.elim

theorem emptyIsInit :
    JoinNetwork.EmptyIsInit (ProofBuilder.networkProgram
      (CoreReqImplementation.leaf (Env := Buffer)
        (LazySig := LazySignature))) := by
  intro params node h
  simp [ProofBuilder.networkProgram, CoreReqImplementation.leaf,
    CoreReqImplementation.emptyD] at h

end CoreReqProgram
