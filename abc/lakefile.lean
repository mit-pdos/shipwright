import Lake
open Lake DSL System

package abc where
  leanOptions := #[ ⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables.funArgs, false⟩
  ]
  allowNonModules := true

require "leanprover-community" / "mathlib" @ git "v4.35.0"

require async from "../async"

@[default_target]
lean_lib ABC where
  globs := #[.andSubmodules `ABC]

lean_lib ABCTest where
  globs := #[.andSubmodules `ABCTest]

lean_exe abcsmoke where
  root := `ABCTest.Smoke

lean_exe acnode where
  root := `ABCTest.ACNode
  moreLinkArgs := #["-lcrypto"]

lean_exe abcnode where
  root := `ABCTest.ABCNode
  moreLinkArgs := #["-lcrypto"]
