import Lake
open Lake DSL System

package livebft where
  leanOptions := #[ ⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables.funArgs, false⟩
  ]
  moreLeancArgs := #["-fno-omit-frame-pointer", "-mno-omit-leaf-frame-pointer",
    "-falign-functions=64", "-falign-loops=32",
    "-flto=thin"]
  allowNonModules := true

require "leanprover-community" / "mathlib" @ git "v4.35.0"

require framework from "../framework"

@[default_target]
lean_lib Lib4 where
  globs := #[.andSubmodules `Lib4]

lean_lib Server where
  globs := #[.submodules `Server]

def ltoArgs : Array String :=
  #["-flto=thin", "-Wl,--lto-O3", "-Wl,--thinlto-jobs=4"]

def linkOrderArgs : Array String :=
  let f := match get_config? linkOrder with
    | some f => if f.isEmpty then (__dir__ / "hot-order.txt").toString else f
    | none => (__dir__ / "hot-order.txt").toString
  if f == "none" then #[] else
    #["-Wl,--symbol-ordering-file=" ++ f, "-Wl,--no-warn-symbol-ordering"]

lean_exe server where
  root := `Server.Main
  moreLinkArgs := #["-lcrypto"] ++ linkOrderArgs ++ ltoArgs

lean_exe wirecheck where
  root := `Server.WireCheck
  moreLinkArgs := #["-lcrypto"] ++ linkOrderArgs ++ ltoArgs

lean_exe stepbench where
  root := `Server.StepBench
  moreLinkArgs := #["-lcrypto"] ++ linkOrderArgs ++ ltoArgs

lean_lib PbftFuzz where
  globs := #[.submodules `PbftFuzz]

lean_exe fuzzpbft where
  root := `PbftFuzz.Main
  moreLinkArgs := #["-lcrypto"] ++ linkOrderArgs ++ ltoArgs

lean_exe e2enode where
  root := `PbftFuzz.E2ENode
  moreLinkArgs := #["-lcrypto"] ++ linkOrderArgs ++ ltoArgs

lean_exe microckpt where
  root := `Server.MicroCkpt
  moreLinkArgs := #["-lcrypto"] ++ linkOrderArgs ++ ltoArgs

lean_exe paybench where
  root := `Server.PayBench
  moreLinkArgs := #["-lcrypto"] ++ linkOrderArgs ++ ltoArgs

lean_exe paynode where
  root := `Server.PayNode
  moreLinkArgs := #["-lcrypto"] ++ linkOrderArgs ++ ltoArgs
