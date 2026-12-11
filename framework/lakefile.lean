import Lake
open Lake DSL System

package framework where
  leanOptions := #[ ⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables.funArgs, false⟩
  ]
  moreLeancArgs := #["-fno-omit-frame-pointer", "-mno-omit-leaf-frame-pointer",
    "-falign-functions=64", "-falign-loops=32",
    "-flto=thin"]
  allowNonModules := true

require "leanprover-community" / "mathlib" @ git "v4.35.0"

@[default_target]
lean_lib Framework where
  globs := #[.andSubmodules `Framework]

lean_lib FrameworkTest where
  globs := #[.andSubmodules `FrameworkTest]

lean_exe frameworksmoke where
  root := `FrameworkTest.Smoke

lean_exe frameworknode where
  root := `FrameworkTest.Node
  moreLinkArgs := #["-lcrypto"]

lean_exe frameworkzeroextension where
  root := `FrameworkTest.ZeroExtensionNode
  moreLinkArgs := #["-lcrypto"]

lean_exe panicdemo where
  root := `FrameworkTest.PanicDemo

lean_exe keygen where
  root := `Framework.Server.Keygen
  moreLinkArgs := #["-lcrypto"]

lean_exe cryptotest where
  root := `Framework.Server.CryptoTest
  moreLinkArgs := #["-lcrypto"]

target crypto.o pkg : FilePath := do
  let oFile := pkg.buildDir / "ffi" / "crypto.o"
  let srcJob ← inputTextFile <| pkg.dir / "ffi" / "crypto.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  buildO oFile srcJob weakArgs #["-O2", "-fPIC"] "cc" getLeanTrace

target prof.o pkg : FilePath := do
  let oFile := pkg.buildDir / "ffi" / "prof.o"
  let srcJob ← inputTextFile <| pkg.dir / "ffi" / "prof.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  buildO oFile srcJob weakArgs #["-O2", "-fPIC"] "cc" getLeanTrace

target net.o pkg : FilePath := do
  let oFile := pkg.buildDir / "ffi" / "net.o"
  let srcJob ← inputTextFile <| pkg.dir / "ffi" / "net.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  buildO oFile srcJob weakArgs #["-O2", "-fPIC"] "cc" getLeanTrace

target lbsig.o pkg : FilePath := do
  let oFile := pkg.buildDir / "ffi" / "lbsig.o"
  let srcJob ← inputTextFile <| pkg.dir / "ffi" / "lbsig.c"
  let weakArgs := #["-I", (pkg.dir / "ffi" / "donna").toString]
  buildO oFile srcJob weakArgs #["-O2", "-fPIC", "-Wno-deprecated-declarations"]
      "cc" getLeanTrace

target lbsig_lean.o pkg : FilePath := do
  let oFile := pkg.buildDir / "ffi" / "lbsig_lean.o"
  let srcJob ← inputTextFile <| pkg.dir / "ffi" / "lbsig_lean.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  buildO oFile srcJob weakArgs #["-O2", "-fPIC"] "cc" getLeanTrace

target poolring.o pkg : FilePath := do
  let oFile := pkg.buildDir / "ffi" / "poolring.o"
  let srcJob ← inputTextFile <| pkg.dir / "ffi" / "poolring.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  buildO oFile srcJob weakArgs #["-O2", "-fPIC"] "cc" getLeanTrace

extern_lib libleancrypto pkg := do
  let cryptoO ← crypto.o.fetch
  let profO ← prof.o.fetch
  let netO ← net.o.fetch
  let lbsigO ← lbsig.o.fetch
  let lbsigLeanO ← lbsig_lean.o.fetch
  let poolringO ← poolring.o.fetch
  let name := nameToStaticLib "leancrypto"
  buildStaticLib (pkg.staticLibDir / name)
      #[cryptoO, profO, netO, lbsigO, lbsigLeanO, poolringO]

lean_lib FrameworkFuzz where
  globs := #[.andSubmodules `FrameworkFuzz]

lean_exe fuzzunit where
  root := `FrameworkFuzz.UnitMain
  moreLinkArgs := #["-lcrypto"]

lean_exe fuzznet where
  root := `FrameworkFuzz.NetMain
  moreLinkArgs := #["-lcrypto"]

lean_exe fuzznode where
  root := `FrameworkFuzz.NodeMain
  moreLinkArgs := #["-lcrypto"]
