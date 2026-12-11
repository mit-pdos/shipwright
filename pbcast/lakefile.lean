import Lake
open Lake DSL System

package pbcast where
  leanOptions := #[ ⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables.funArgs, false⟩
  ]
  allowNonModules := true

require "leanprover-community" / "mathlib" @ git "v4.35.0"

require async from "../async"

@[default_target]
lean_lib PB where
  globs := #[.andSubmodules `PB]

lean_lib PBTest where
  globs := #[.andSubmodules `PBTest]

lean_exe pbsmoke where
  root := `PBTest.Smoke

lean_exe pbnode where
  root := `PBTest.PBNode
  moreLinkArgs := #["-lcrypto"]

lean_exe lbnode where
  root := `PBTest.LBNode
  moreLinkArgs := #["-lcrypto"]
