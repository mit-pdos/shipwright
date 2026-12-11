import Lake
open Lake DSL System

package hotstuff where
  leanOptions := #[ ⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables.funArgs, false⟩
  ]
  moreLeancArgs := #["-fno-omit-frame-pointer", "-mno-omit-leaf-frame-pointer"]

require "leanprover-community" / "mathlib" @ git "v4.35.0"

require framework from "../framework"

require livebft from "../pbft"

@[default_target]
lean_lib Lib4H where
  globs := #[.andSubmodules `Lib4H]

lean_lib ServerH where
  globs := #[.submodules `ServerH]

lean_exe hsserver where
  root := `ServerH.Main
  moreLinkArgs := #["-lcrypto"]

lean_exe hswirecheck where
  root := `ServerH.WireCheck
  moreLinkArgs := #["-lcrypto"]
