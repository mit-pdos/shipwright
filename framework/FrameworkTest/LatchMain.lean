import FrameworkTest.LatchImplementation
import Framework.Linkaux.Spec
import Framework.Linkaux.Spec2
import Framework.Std.Program.ZeroExtensionProgram

namespace LatchMain

def pp0 : LatchAPI.Parameters := LatchImplementation.pp0

def pp (_k : Nat) (params : LatchAPI.Parameters) : LatchAPI.Parameters := params

def leaf {Env LazySig : Type} :=
    LatchImplementation.leaf (Env := Env) (LazySig := LazySig)

def folded {Env LazySig : Type} :=
  let l3 := ProgramBuilderSum3.fold3
    (ProgramBuilderSum3.Tree3.mk (leaf (Env := Env) (LazySig := LazySig)) leaf
        leaf)
  let ln := ProgramBuilder.foldNat
    (ProgramBuilder.TreeNat.mk pp0 pp (leaf (Env := Env) (LazySig := LazySig)))
  ProgramBuilderSum2.fold2 (ProgramBuilderSum2.Tree2.mk l3 ln)

def build {Env LazySig : Type} :=
    ProgramBuilder.build (folded (Env := Env) (LazySig := LazySig))

def zeroExtensionLeaf {Env LazySig : Type} :=
  ZeroExtensionProgram.leaf (Pub := Runtime.NodeID)
    (leaf (Env := Env) (LazySig := LazySig))

def zeroExtensionBuild {Env LazySig : Type} :=
    ProgramBuilder.build (zeroExtensionLeaf (Env := Env) (LazySig := LazySig))

end LatchMain
