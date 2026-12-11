import Lib4.Pbft3.LogManagerImplementation
import Framework.Link.Spec

open EnumeratedNetwork (Buffer LazySignature)

namespace LogManagerProgram

theorem codec_invertible :
    Codec.Invertible LogManagerImplementation.leafCodec := by
  intro m
  cases m <;> simp [Codec.invertibleFor, LogManagerImplementation.leafCodec,
    CoreSplitCodec.logManagerToOld, CoreSplitCodec.logManagerOfOld, CoreImplementation.encodeMessage,
    CoreImplementation.decodeMessage]

theorem inertUnderTimeout :
    JoinNetwork.InertUnderTimeout (ProofBuilder.networkProgram
      (LogManagerImplementation.leaf (Env := Buffer)
        (LazySig := LazySignature))) := by
  intro codec params input he
  rcases input with ⟨sys, env, ctx, evt⟩
  cases evt with
  | timeout t =>
    exact LogManagerImplementation.handleHelper_asleep codec
      (LogManagerImplementation.init params)
      (Runtime.Input.atNodes params.dir ⟨sys, env, ctx, .timeout t⟩) rfl t rfl
  | _ => exact he.elim

theorem emptyIsInit :
    JoinNetwork.EmptyIsInit (ProofBuilder.networkProgram
      (LogManagerImplementation.leaf (Env := Buffer)
        (LazySig := LazySignature))) := by
  intro params node h
  simp [ProofBuilder.networkProgram, LogManagerImplementation.leaf,
    LogManagerImplementation.empty] at h

end LogManagerProgram
