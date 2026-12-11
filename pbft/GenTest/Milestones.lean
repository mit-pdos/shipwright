import Lib4.Pbft3.RSMMain
import Framework.GenCodec
import Framework.GenCached

namespace RSMMain

@[decat_leaf] theorem frontAt_spec : DecAt.Spec FrontendImplementation.messageCodec
    FrontendImplementation.decodeMessageAt :=
  FrontendImplementation.decodeMessageAt_spec
@[decat_leaf] theorem frontTo_spec : DecAt.ESpec FrontendImplementation.messageCodec
    FrontendImplementation.encodeMessageTo :=
  FrontendImplementation.encodeMessageTo_spec
attribute [decat_leaf] voteAt_spec voteTo_spec

def rootCodecSrc {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :=
  (RSMRootFused.orig
      (FrontendImplementation.leaf (Env := Env) (LazySig := LazySig))
      (leavesK (Env := Env) (LazySig := LazySig) A init0).1.leaf
      (leavesK (Env := Env) (LazySig := LazySig) A init0).2.1
      (RSMImplementation.wellformed A.opcodec) init0 A.opcodec A.rcodec).codec

derive_codec rootG from rootCodecSrc

example : rootG.dec = rootDec := rfl
example : rootG.enc = rootEnc := rfl

open Lean Elab Command in
elab "#syneq " a:ident b:ident : command => do
  let env ← getEnv
  let some (.defnInfo x) := env.find? a.getId | throwError "no {a}"
  let some (.defnInfo y) := env.find? (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b) | throwError "no {b}"
  logInfo m!"{a} vs {b}: syntactically equal values: {x.value == y.value}; eqv {x.value.eqv y.value}"

#syneq RSMMain.rootG.dec rootDec
#syneq RSMMain.rootG.enc rootEnc

end RSMMain
