import Lib4.Pbft3.RSMMain
import Framework.GenCodec
import Framework.GenCached
import Framework.Fuse

namespace RSMMain

derive_cached buildKG from treeBuild unfolding [LogTree.logTree] returning rp

theorem treeBuild_eq_K {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    treeBuild (Env := Env) (LazySig := LazySig) A init0 =
      ProgramBuilder.build (buildKG (Env := Env) (LazySig := LazySig) A init0).leaf := by
  rw [buildKG.leaf_rp]; rfl

def buildCodecSrc {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :=
  (buildKG (Env := Env) (LazySig := LazySig) A init0).leaf.codec

derive_codec buildCodecG from buildCodecSrc

@[inline]
def stepOfK {PP N E M C L Q K : Type} (l : QueryShare.LeafK PP N E M C L Q K)
    (codec : Codec.Bytes M) (node : N) (input : Runtime.Input E C L) :
    (N × E) × Q :=
  let cd := match input.evt with
    | .message msg _ => ProgramBuilder.specialized codec msg
    | _ => codec
  let k := l.c.q cd node (QueryShare.qin input)
  (l.c.h cd node input (some k), l.c.qOf k)

theorem stepOfK_eq {PP N E M C L Q K : Type} (l : QueryShare.LeafK PP N E M C L Q K)
    (codec : Codec.Bytes M) (hc : codec = l.leaf.codec) (node : N)
    (input : Runtime.Input E C L) :
    stepOfK l codec node input =
      ((ProgramBuilder.build l.leaf).1.handle node input,
       (ProgramBuilder.build l.leaf).2 node
         { sys := { sign := input.sys.sign, verify := input.sys.verify,
                    hash := input.sys.hash }, evt := input.evt }) := by
  subst hc
  obtain ⟨sys, env, ctx, evt⟩ := input
  cases evt <;>
    simp only [stepOfK, ProgramBuilder.build,
      ProgramBuilder.Runnable.build, ProgramBuilder.buildQueryHandler,
      ProgramBuilder.specialized_eq, ProgramBuilder.specializeCodec_eq,
      l.ok.iface] <;>
    exact Prod.ext (l.ok.cached _ _ _) rfl

def buildStepG {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    StepBox Env LazySig A.Machine A.Operation A.Result :=
  let lk := buildKG (Env := Env) (LazySig := LazySig) A init0
  let root := DecAt.codecOfE lk.leaf.codec buildCodecG.dec buildCodecG.enc
  { fn := fun node input => stepOfK lk root node input, dummy := 0 }

theorem buildStepG_eq {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (node : Node LazySig A.Machine A.Result)
    (input : Runtime.Input Env (ReplicationServiceAPI.Context A.Operation)
        LazySig) :
    (buildStepG A init0).fn node input = (buildHandler A init0 node input,
       buildQueries (Env := Env) A init0 node
         { sys := { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash },
           evt := input.evt }) := by
  simp only [buildStepG, buildHandler, buildQueries, treeBuild_eq_K]
  exact stepOfK_eq _ _ (buildCodecG.eq A init0) node input

def buildStepK {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    StepBox Env LazySig A.Machine A.Operation A.Result :=
  let lk := buildKG (Env := Env) (LazySig := LazySig) A init0
  { fn := fun node input => stepOfK lk lk.leaf.codec node input, dummy := 0 }

theorem buildStepK_eq {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (node : Node LazySig A.Machine A.Result)
    (input : Runtime.Input Env (ReplicationServiceAPI.Context A.Operation)
        LazySig) :
    (buildStepK A init0).fn node input = (buildHandler A init0 node input,
       buildQueries (Env := Env) A init0 node
         { sys := { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash },
           evt := input.evt }) := by
  simp only [buildStepK, buildHandler, buildQueries, treeBuild_eq_K]
  exact stepOfK_eq _ _ rfl node input

def buildC {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :=
  let t := (buildKG (Env := Env) (LazySig := LazySig) A init0).leaf
  ProgramBuilder.build
    { t with codec := DecAt.codecOfE t.codec buildCodecG.dec buildCodecG.enc }

theorem buildC_eq {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    buildC (Env := Env) (LazySig := LazySig) A init0 = treeBuild A init0 := by
  rw [treeBuild_eq_K]
  have h := buildCodecG.eq (Env := Env) (LazySig := LazySig) A init0
  simp only [buildCodecSrc] at h
  simp only [buildC, h]
  try rfl

end RSMMain

namespace RSMMain

def buildStepC {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    StepBox Env LazySig A.Machine A.Operation A.Result :=
  let built := buildC (Env := Env) (LazySig := LazySig) A init0
  { fn := fun node input =>
      (built.1.handle node input,
       built.2 node
         { sys := { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash },
           evt := input.evt }),
    dummy := 0 }

theorem buildStepC_eq {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (node : Node LazySig A.Machine A.Result)
    (input : Runtime.Input Env (ReplicationServiceAPI.Context A.Operation)
        LazySig) :
    (buildStepC A init0).fn node input = (buildHandler A init0 node input,
       buildQueries (Env := Env) A init0 node
         { sys := { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash },
           evt := input.evt }) := by
  simp only [buildStepC, buildHandler, buildQueries, buildC_eq]

end RSMMain

namespace RSMMain

derive_fused buildStepGW1 from buildStepG unfolding [buildKG, stepOfK,
  QueryShare.fold1K, QueryShare.fold1C, QueryShare.fold2K, QueryShare.fold2C,
  QueryShare.mk2, QueryShare.go2, QueryShare.fold3K, QueryShare.fold3C,
  QueryShare.run3, QueryShare.foldNatK, QueryShare.foldNatPK,
  QueryShare.zeroExtendK, QueryShare.zeroExtendC, QueryShare.ofLeaf,
  QueryShare.withCtx, QueryShare.qin,
  ProgramBuilder.fold1, ProgramBuilderSum3.fold3, ProgramBuilderSum3.init3,
  ProgramBuilderSum3.empty3, ProgramBuilderSum3.interface3,
  ProgramBuilderSum2.fold2, ProgramBuilderSum2.init2, ProgramBuilderSum2.empty2,
  RestrictProgram.handle, RestrictProgram.input,
  ProgramQuery.instantiateContext, ProgramQuery.instantiateInterface,
  Function_.compose, Function_.identity,
  PreprepareImplementation.leaf, PreprepareImplementation.interface,
  PreprepareImplementation.interfaceHelper,
  EphemeralVoteImplementation.leaf, EphemeralVoteImplementation.interface,
  EphemeralVoteImplementation.interfaceHelper,
  EphemeralBroadcastImplementation.edge, EphemeralBroadcastImplementation.context,
  EphemeralBroadcastImplementation.interface,
  SlotMultiviewImplementation.pp0, SlotMultiviewImplementation.pp,
  SlotMultiviewImplementation.context, LogImplementation.pp0, LogImplementation.pp,
  LogImplementation.context,
  EpochVoteImplementation.leaf, EpochMultiviewImplementation.pp0,
  EpochMultiviewImplementation.pp, EpochMultiviewImplementation.context,
  EpochMultiviewImplementation.interface,
  LogManagerImplementation.leaf, CoreReqImplementation.leaf,
  ReplicatedLogServiceImplementation.edgeJ, ReplicatedLogServiceImplementation.contextJ,
  ReplicatedLogServiceImplementation.interfaceJ, ReplicatedLogServiceImplementation.ppJ,
  ReplicatedLogServiceImplementation.pp0,
  ExecutorImplementation.leaf, ReplicaImplementation.edge, ReplicaImplementation.context,
  ReplicaImplementation.interface, ReplicaImplementation.pp0, ReplicaImplementation.pp,
  ZeroExtensionProgram.leaf, ZeroExtensionProgram.restrict,
  FrontendImplementation.leaf, RSMImplementation.edge, RSMImplementation.context,
  RSMImplementation.interface, RSMImplementation.pp0, RSMImplementation.pp]

theorem buildStepGW1_eq {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (node : Node LazySig A.Machine A.Result)
    (input : Runtime.Input Env (ReplicationServiceAPI.Context A.Operation)
        LazySig) :
    (buildStepGW1 A init0).fn node input = (buildHandler A init0 node input,
       buildQueries (Env := Env) A init0 node
         { sys := { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash },
           evt := input.evt }) := by
  rw [← buildStepGW1.eq]; exact buildStepG_eq A init0 node input

end RSMMain
