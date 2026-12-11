import Framework.Fuse
import Framework.Linkaux.Spec
import Lib4.Pbft3.PreprepareImplementation
import Lib4.Pbft3.EphemeralVoteImplementation
import Lib4.Pbft3.EphemeralBroadcastImplementation
import Lib4.Pbft3.SlotMultiviewImplementation
import Lib4.Pbft3.LogImplementation

namespace LogTree

def logTree {Env LazySig : Type} :=
  let ppp := PreprepareImplementation.leaf (Env := Env) (LazySig := LazySig)
  let ep := EphemeralVoteImplementation.leaf (Env := Env) (LazySig := LazySig)
  let pppcp := ProgramBuilderSum3.fold3 (ProgramBuilderSum3.Tree3.mk ppp ep ep)
  let ebe := EphemeralBroadcastImplementation.edge
  let ebp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk pppcp ebe)
  let smx := ProgramBuilder.foldNat
    (ProgramBuilder.TreeNat.mk (SlotMultiviewImplementation.pp0 ebp.pp0)
      SlotMultiviewImplementation.pp ebp)
  let sme := ProgramBuilder.Edge.mk (SlotMultiviewImplementation.pp0 ebp.pp0)
    Function_.identity
    SlotMultiviewImplementation.context SlotMultiviewImplementation.interface
  let smp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk smx sme)
  let lx := ProgramBuilder.foldNat
    (ProgramBuilder.TreeNat.mk (LogImplementation.pp0 smp.pp0)
        LogImplementation.pp smp)
  let le :=
    ProgramBuilder.Edge.mk (LogImplementation.pp0 smp.pp0) Function_.identity
    LogImplementation.context LogImplementation.interface
  ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk lx le)

derive_fused logTreeL1 from logTree unfolding [ProgramBuilder.fold1,
  ProgramBuilderSum3.fold3, ProgramBuilderSum3.init3, ProgramBuilderSum3.empty3,
  ProgramBuilderSum3.interface3, RestrictProgram.handle, RestrictProgram.input,
  ProgramQuery.instantiateContext, ProgramQuery.instantiateInterface,
  Function_.compose, Function_.identity, PreprepareImplementation.leaf,
  EphemeralVoteImplementation.leaf, EphemeralBroadcastImplementation.edge,
  EphemeralBroadcastImplementation.context, EphemeralBroadcastImplementation.interface,
  SlotMultiviewImplementation.pp0, SlotMultiviewImplementation.pp,
  SlotMultiviewImplementation.context, LogImplementation.pp0, LogImplementation.pp,
  LogImplementation.context] naive

derive_fused logTreeL2 from logTree unfolding [ProgramBuilder.fold1,
  ProgramBuilderSum3.fold3, ProgramBuilderSum3.init3, ProgramBuilderSum3.empty3,
  ProgramBuilderSum3.interface3, RestrictProgram.handle, RestrictProgram.input,
  ProgramQuery.instantiateContext, ProgramQuery.instantiateInterface,
  Function_.compose, Function_.identity, PreprepareImplementation.leaf,
  EphemeralVoteImplementation.leaf, EphemeralBroadcastImplementation.edge,
  EphemeralBroadcastImplementation.context, EphemeralBroadcastImplementation.interface,
  SlotMultiviewImplementation.pp0, SlotMultiviewImplementation.pp,
  SlotMultiviewImplementation.context, LogImplementation.pp0, LogImplementation.pp,
  LogImplementation.context] naive cse

derive_fused logTreeL1b from logTree unfolding [ProgramBuilder.fold1,
  ProgramBuilderSum3.fold3, ProgramBuilderSum3.init3, ProgramBuilderSum3.empty3,
  ProgramBuilderSum3.interface3, RestrictProgram.handle, RestrictProgram.input,
  ProgramQuery.instantiateContext, ProgramQuery.instantiateInterface,
  Function_.compose, Function_.identity, PreprepareImplementation.leaf,
  EphemeralVoteImplementation.leaf, EphemeralBroadcastImplementation.edge,
  EphemeralBroadcastImplementation.context, EphemeralBroadcastImplementation.interface,
  SlotMultiviewImplementation.pp0, SlotMultiviewImplementation.pp,
  SlotMultiviewImplementation.context, LogImplementation.pp0, LogImplementation.pp,
  LogImplementation.context,
  EphemeralVoteImplementation.interface, EphemeralVoteImplementation.interfaceHelper,
  PreprepareImplementation.interface, PreprepareImplementation.interfaceHelper] naive

derive_fused logTreeL1s from logTree unfolding [ProgramBuilder.fold1,
  ProgramBuilderSum3.fold3, ProgramBuilderSum3.init3, ProgramBuilderSum3.empty3,
  ProgramBuilderSum3.interface3, RestrictProgram.handle, RestrictProgram.input,
  ProgramQuery.instantiateContext, ProgramQuery.instantiateInterface,
  Function_.compose, Function_.identity, PreprepareImplementation.leaf,
  EphemeralVoteImplementation.leaf, EphemeralBroadcastImplementation.edge,
  EphemeralBroadcastImplementation.context, EphemeralBroadcastImplementation.interface,
  SlotMultiviewImplementation.pp0, SlotMultiviewImplementation.pp,
  SlotMultiviewImplementation.context, LogImplementation.pp0, LogImplementation.pp,
  LogImplementation.context,
  EphemeralVoteImplementation.interface, EphemeralVoteImplementation.interfaceHelper,
  PreprepareImplementation.interface, PreprepareImplementation.interfaceHelper]

end LogTree
