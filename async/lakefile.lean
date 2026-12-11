import Lake
open Lake DSL System

package async where
  leanOptions := #[ ⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables.funArgs, false⟩
  ]
  moreLeancArgs := #["-fno-omit-frame-pointer", "-mno-omit-leaf-frame-pointer",
    "-falign-functions=64", "-falign-loops=32", "-flto=thin"]
  allowNonModules := true

require "leanprover-community" / "mathlib" @ git "v4.35.0"

require framework from "../framework"

@[default_target]
lean_lib Async where
  globs := #[.andSubmodules `Async]

lean_lib AsyncTest where
  globs := #[.andSubmodules `AsyncTest]

lean_exe asynccryptotest where
  root := `Async.Server.CryptoTest
  moreLinkArgs := #["-lcrypto"]

target blst_server.o pkg : FilePath := do
  let oFile := pkg.buildDir / "ffi" / "blst_server.o"
  let srcJob ← inputTextFile <| pkg.dir / "ffi" / "blst" / "src" / "server.c"
  buildO oFile srcJob #[] #["-O2", "-fno-builtin", "-fPIC",
      "-D__BLST_PORTABLE__"] "cc" getLeanTrace

target blst_assembly.o pkg : FilePath := do
  let oFile := pkg.buildDir / "ffi" / "blst_assembly.o"
  let srcJob ← inputTextFile <|
    pkg.dir / "ffi" / "blst" / "build" / "assembly.S"
  buildO oFile srcJob #[] #["-O2", "-fPIC", "-D__BLST_PORTABLE__"] "cc"
      getLeanTrace

target tsig.o pkg : FilePath := do
  let oFile := pkg.buildDir / "ffi" / "tsig.o"
  let srcJob ← inputTextFile <| pkg.dir / "ffi" / "tsig.c"
  let weakArgs := #["-I", (pkg.dir / "ffi").toString]
  buildO oFile srcJob weakArgs #["-O2", "-fPIC"] "cc" getLeanTrace

target tsig_lean.o pkg : FilePath := do
  let oFile := pkg.buildDir / "ffi" / "tsig_lean.o"
  let srcJob ← inputTextFile <| pkg.dir / "ffi" / "tsig_lean.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString,
    "-I", (pkg.dir / "ffi").toString]
  buildO oFile srcJob weakArgs #["-O2", "-fPIC"] "cc" getLeanTrace

extern_lib libleantsig pkg := do
  let blstServerO ← blst_server.o.fetch
  let blstAssemblyO ← blst_assembly.o.fetch
  let tsigO ← tsig.o.fetch
  let tsigLeanO ← tsig_lean.o.fetch
  let name := nameToStaticLib "leantsig"
  buildStaticLib (pkg.staticLibDir / name)
      #[blstServerO, blstAssemblyO, tsigO, tsigLeanO]
