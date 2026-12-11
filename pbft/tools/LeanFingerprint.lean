import Lean
open Lean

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

def loadMap (path : String) : IO (Std.HashMap Name Name) := do
  let mut m := {}
  for line in ← IO.FS.lines path do
    let line := (line.splitOn "#")[0]!
    match line.splitOn "\t" with
    | [a, b] => m := m.insert a.trimAscii.toString.toName
                 b.trimAscii.toString.toName
    | _ => pure ()
  return m

def rename (m : Std.HashMap Name Name) (n : Name) : Name := Id.run do
  let user := privateToUserName n
  let comps := user.components
  for k' in [:comps.length] do
    let k := comps.length - k'
    let head := (comps.take k).foldl (fun a c => a ++ c) Name.anonymous
    if let some new := m[head]? then
      return (comps.drop k).foldl (fun a c => a ++ c) new
  return user

def mix (a b : UInt64) : UInt64 := mixHash a b

def unnumber (n : Name) : Name :=
  n.components.foldl (fun a c => match c with
    | .str _ s =>
        if s.startsWith "_sparseCasesOn_" then
      a.str "_sparseCasesOn" else a.str s
    | .num _ i => a.num i
    | .anonymous => a) .anonymous

def hashName (m : Std.HashMap Name Name) (n : Name) : UInt64 :=
  hash (unnumber (rename m n.eraseMacroScopes)).toString

partial def hashLevel : Level → UInt64
  | .zero => 11
  | .succ l => mix 13 (hashLevel l)
  | .max a b => mix 17 (mix (hashLevel a) (hashLevel b))
  | .imax a b => mix 19 (mix (hashLevel a) (hashLevel b))
  | .param n => mix 23 (hash n.eraseMacroScopes.toString)
  | .mvar _ => 29

def isMatchAux : Name → Bool
  | .str _ s => s.startsWith "match_" && (s.drop 6).all Char.isDigit
  | _ => false

def isProofAux : Name → Bool
  | .str _ s => s.startsWith "_proof_"
  | _ => false

partial def hashExpr (env : Environment)
    (m : Std.HashMap Name Name) (e : Expr) :
    StateM (Std.HashMap Expr UInt64) UInt64 := do
  if let some h := (← get)[e]? then return h
  let h ← match e with
    | .bvar i => pure (mix 1 (hash i))
    | .fvar _ => pure 2
    | .mvar _ => pure 3
    | .sort l => pure (mix 4 (hashLevel l))
    | .const n ls =>
      let head ← if isProofAux n then pure 31 else match env.find? n with
        | some (.defnInfo d) =>
          if isMatchAux n then hashExpr env m d.value else pure (hashName m n)
        | _ => pure (hashName m n)
      pure (ls.foldl (fun a l => mix a (hashLevel l)) (mix 5 head))
    | .app f a => return mix 6 (mix (← hashExpr env m f) (← hashExpr env m a))
    | .lam _ t b bi =>
       return mix 7 (mix (hash (reprStr bi))
        (mix (← hashExpr env m t) (← hashExpr env m b)))
    | .forallE _ t b bi =>
       return mix 8 (mix (hash (reprStr bi))
        (mix (← hashExpr env m t) (← hashExpr env m b)))
    | .letE _ t v b _ =>
       return mix 9 (mix (← hashExpr env m t)
        (mix (← hashExpr env m v) (← hashExpr env m b)))
    | .lit (.natVal n) => pure (mix 10 (hash n))
    | .lit (.strVal s) => pure (mix 12 (hash s))
    | .mdata _ b => hashExpr env m b
    | .proj s i b =>
       return mix 14 (mix (hashName m s) (mix (hash i) (← hashExpr env m b)))
  modify (·.insert e h)
  return h

def otherMains : List Name :=
  [`Framework.Server.CryptoTest, `Server.WireCheck, `FrameworkTest.Smoke,
      `FrameworkTest.Node]

def splitSrc : List String → List String × List String
  | "--src" :: d :: rest => let (a, s) := splitSrc rest; (a, d :: s)
  | x :: rest => let (a, s) := splitSrc rest; (x :: a, s)
  | [] => ([], [])

def main (args0 : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (args, srcs) := splitSrc args0
  let m ← match args[1]? with
    | some p => loadMap p
    | none => pure {}
  let mut mods : Array Name := #[]
  let srcs := if srcs.isEmpty then ["../framework"] else srcs
  for dir in "." :: srcs do
    for root in ["Lib4", "Server", "Framework", "FrameworkTest"] do
      let rootDir :=
          if dir ==
          "." then System.FilePath.mk root else System.FilePath.mk dir / root
      unless ← rootDir.isDir do continue
      for f in ← leanFiles rootDir do
        let rel := if dir == "." then f
          else System.FilePath.mk ((f.toString.drop (dir.length + 1)).toString)
        unless otherMains.contains (moduleOf rel) do
          mods := mods.push (moduleOf rel)
  let env ← importModules (mods.map ({ module := · })) {} (loadExts := false)
  let out ← IO.FS.Handle.mk args[0]! .write
  let names := env.header.moduleNames
  for i in [:names.size] do
    let mn := names[i]!
    unless [`Lib4, `Server, `Framework, `FrameworkTest].any
        (·.isPrefixOf mn) do continue
    for c in env.header.moduleData[i]!.constNames do
      let some ci := env.find? c | continue
      let kind := match ci with
        | .thmInfo _ =>
           "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
        | .opaqueInfo _ =>
           "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
        | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
      let act : StateM (Std.HashMap Expr UInt64) (UInt64 × UInt64) := do
        let t ← hashExpr env m ci.type
        let v ← match ci with
          | .defnInfo d => hashExpr env m d.value
          | .opaqueInfo d => hashExpr env m d.value
          | _ => pure 0
        return (t, v)
      let ((t, v), _) := act.run {}
      out.putStrLn s!"{rename m c} {kind} {t} {v}"
