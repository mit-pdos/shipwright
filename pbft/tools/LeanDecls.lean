import Lean
open Lean Meta

partial def leanFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut out := #[]
  for e in ← dir.readDir do
    if ← e.path.isDir then
      out := out ++ (← leanFiles e.path)
    else if e.path.extension == some "lean" then
      out := out.push e.path
  return out

def moduleOf (path : System.FilePath) : Name :=
  let comps := (path.withExtension "").components
  comps.foldl (fun n c => Name.str n c) .anonymous

def auxSuffix : Name → Bool
  | .str _ s => s == "mk" || s == "injEq" || s == "inj" || s == "sizeOf_spec" ||
      s == "induct" || s == "mutual_induct" || s == "eq_def" ||
        s.startsWith "eq_" ||
      s == "ext_iff" || s == "elim" || s == "fun_cases" ||
        s == "partial_correctness" ||
      s == "congr_simp" || s.startsWith "match_" || s.startsWith "proof_"
  | _ => false

def returns (t : Expr) : MetaM String := withReducible do
  forallTelescopeReducing t fun _ body => do
    let body ← whnfR body
    if body.isSort then return "type"
    let ty ← whnfR (← inferType body)
    if ty.isProp then return "prop"
    return "data"

def ownRoots : List String := ["Lib4", "Server", "Framework", "FrameworkTest"]

def isOwn (m : Name) : Bool :=
    ownRoots.any fun r => (Name.mkSimple r).isPrefixOf m

def otherMains : List Name :=
  [`Framework.Server.CryptoTest, `Server.WireCheck, `FrameworkTest.Smoke,
      `FrameworkTest.Node]

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut mods : Array Name := #[]
  for dir in [".", "../framework"] do
    for root in ownRoots do
      let rootDir :=
          if dir ==
          "." then System.FilePath.mk root else System.FilePath.mk dir / root
      unless ← rootDir.isDir do continue
      for f in ← leanFiles rootDir do
        let rel := if dir == "." then f
          else System.FilePath.mk ((f.toString.drop (dir.length + 1)).toString)
        unless otherMains.contains (moduleOf rel) do
          mods := mods.push (moduleOf rel)
  enableInitializersExecution
  let env ← importModules (mods.map ({ module := · })) {} (loadExts := true)
  let out ← IO.FS.Handle.mk args[0]! .write
  let names := env.header.moduleNames
  for i in [:names.size] do
    let mn := names[i]!
    unless isOwn mn do continue
    for c in env.header.moduleData[i]!.constNames do
      let some ci := env.find? c | continue
      let kind := match ci with
        | .thmInfo _ =>
           "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"
        | .inductInfo _ =>
          if isClass env
              c then "class" else if isStructure env c then "structure"
          else "inductive"
        | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
      let (ret, _) ← (returns ci.type).toIO
        { fileName := "", fileMap := default, maxHeartbeats := 0 } { env }
      let mut flags : Array String := #[]
      if isPrivateName c then flags := flags.push "private"
      if Meta.isInstanceCore env c then flags := flags.push "instance"
      if (env.getProjectionFnInfo? c).isSome then flags :=
                                                   flags.push "projection"
      if isAuxRecursor env c || isNoConfusion env c ||
          Meta.isMatcherCore env c ||
          (privateToUserName c).isInternal || auxSuffix c then
        flags := flags.push "aux"
      if (privateToUserName c).components.any (fun n => match n with
          | .str _ s => s.startsWith "_" | .num _ _ => true | _ => false) then
        flags := flags.push "generated"
      let user := privateToUserName c
      out.putStrLn
          s!"{user}\t{mn}\t{kind}\t{ret}\t{",".intercalate flags.toList}"
  if let some (p : String) := args[1]? then
    let h ← IO.FS.Handle.mk p .write
    for (n, _) in env.constants.toList do
      if let .str .anonymous s := n then
        unless (env.getModuleIdxFor? n).any (fun i => isOwn names[i.toNat]!) do
          h.putStrLn s
    for (a, _) in (aliasExtension.getState env).toList do
      if let .str .anonymous s := a then h.putStrLn s
