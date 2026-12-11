import Lean
open Lean

structure Opts where
  theorems : Array String := #[]
  exec : Array String := #[]
  links : Array String := #[]
  cuts : Array Name := #[]
  cutTypes : Array Name := #[]
  packages : Array (String × Array Name) := #[]
  category : Option String := none
  trust : Option String := none
  out : Option System.FilePath := none
  outdir : Option System.FilePath := none
  execNote : Option String := none
  excludes : Array Name := #[]
  roles : Array (String × Array Name) := #[]
  cSources : Array (String × Array String) := #[]
  vendored : Array (String × String) := #[]
  vendoredFile : Option System.FilePath := none
  statementDir : Option System.FilePath := none
  compare : Option (String × System.FilePath) := none
  leanOptions : Array String := #[]
  panics : Option System.FilePath := none
  panicsOnly : Bool := false
  panicGate : Bool := false
  panicEntries : Option System.FilePath := none
  panicSymbols : Option System.FilePath := none

def splitCommas (s : String) : Array String :=
  ((s.splitOn ",").map (·.trimAscii.toString)).filter (· ≠ "") |>.toArray

def parseArgs : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--theorems" :: v :: rest, o =>
    parseArgs rest { o with theorems := o.theorems ++ splitCommas v }
  | "--exec" :: v :: rest, o =>
    parseArgs rest { o with exec := o.exec ++ splitCommas v }
  | "--link" :: v :: rest, o =>
    parseArgs rest { o with links := o.links ++ splitCommas v }
  | "--cut" :: v :: rest, o =>
    parseArgs rest { o with cuts := o.cuts ++ (splitCommas v).map (·.toName) }
  | "--cut-type" :: v :: rest, o =>
    parseArgs rest
        { o with cutTypes := o.cutTypes ++ (splitCommas v).map (·.toName) }
  | "--package" :: v :: rest, o =>
    match v.splitOn "=" with
    | [p, pre] => parseArgs rest
        { o with packages := o.packages.push
                  (p, (splitCommas pre).map (·.toName)) }
    | _ => .error s!"--package {v}: expected Name=Prefix,Prefix"
  | "--category" :: v :: rest, o =>
      parseArgs rest { o with category := some v.toLower }
  | "--trust" :: v :: rest, o =>
      parseArgs rest { o with trust := some v.toLower }
  | "--out" :: v :: rest, o => parseArgs rest { o with out := some v }
  | "--outdir" :: v :: rest, o => parseArgs rest { o with outdir := some v }
  | "--exec-note" :: v :: rest, o =>
      parseArgs rest { o with execNote := some v }
  | "--exclude" :: v :: rest, o =>
      parseArgs rest
        { o with excludes := o.excludes ++ (splitCommas v).map (·.toName) }
  | "--role" :: v :: rest, o =>
    match v.splitOn "=" with
    | [r, ns] =>
      if r == "setup" || r == "bench" || r == "peripheral" then parseArgs rest
          { o with roles := o.roles.push (r, (splitCommas ns).map (·.toName)) }
      else .error s!"--role {v}: the role is setup, bench or peripheral"
    | _ => .error s!"--role {v}: expected Role=Name,Name"
  | "--c" :: v :: rest, o =>
    match v.splitOn "=" with
    | [p, fs] => parseArgs rest
        { o with cSources := o.cSources.push (p, splitCommas fs) }
    | _ => .error s!"--c {v}: expected Pkg=File,File"
  | "--vendored" :: v :: rest, o =>
    match v.splitOn "=" with
    | p :: n :: more => parseArgs rest
        { o with vendored := o.vendored.push (p, "=".intercalate (n :: more)) }
    | _ => .error s!"--vendored {v}: expected Pkg=Name"
  | "--vendored-file" :: v :: rest, o =>
      parseArgs rest { o with vendoredFile := some v }
  | "--statement-dir" :: v :: rest, o =>
      parseArgs rest { o with statementDir := some v }
  | "--compare" :: v :: rest, o =>
    match v.splitOn "=" with
    | [n, d] => parseArgs rest { o with compare := some (n, d) }
    | _ => .error s!"--compare {v}: expected Name=Dir"
  | "--lean-options" :: v :: rest, o =>
      parseArgs rest { o with leanOptions := o.leanOptions ++ splitCommas v }
  | "--panics" :: v :: rest, o => parseArgs rest { o with panics := some v }
  | "--panics-only" :: rest, o => parseArgs rest { o with panicsOnly := true }
  | "--panic-gate" :: rest, o => parseArgs rest { o with panicGate := true }
  | "--panic-symbols" :: v :: rest, o =>
      parseArgs rest { o with panicSymbols := some v }
  | "--panic-entries" :: v :: rest, o =>
      parseArgs rest { o with panicEntries := some v }
  | a :: _, _ => .error s!"unknown argument {a}"

inductive Trust where
  | checked | statement | modeled | foreign
  deriving BEq, Hashable, Inhabited

def Trust.rank : Trust → Nat
  | .checked => 0 | .statement => 1 | .modeled => 2 | .foreign => 3

def Trust.name : Trust → String
  | .checked => "checked" | .statement => "statement"
  | .modeled => "modeled" | .foreign => "foreign"

def Trust.max (a b : Trust) : Trust := if a.rank ≥ b.rank then a else b

structure Cell where
  pkg : String
  exec : Bool
  trust : Trust
  deriving BEq, Hashable, Inhabited

def Cell.join (a b : Cell) : Cell :=
  { pkg := a.pkg, exec := a.exec || b.exec, trust := a.trust.max b.trust }

def Cell.category (c : Cell) : String :=
    if c.exec then "executable" else "logical"
def Cell.slug (c : Cell) : String :=
  s!"{c.pkg.toLower}-{c.category}-{c.trust.name}"

def cCodeLines (src : String) : Array Bool := Id.run do
  let mut out : Array Bool := #[]
  let mut inBlock := false
  for line in src.splitOn "\n" do
    let cs := line.toList.toArray
    let mut has := false
    let mut i := 0
    let mut quote : Option Char := none
    while i < cs.size do
      let c := cs[i]!
      let n := cs[i+1]?.getD ' '
      if inBlock then
        if c == '*' && n == '/' then inBlock := false; i := i + 2
        else i := i + 1
      else if let some q := quote then
        has := true
        if c == '\\' then i := i + 2
        else
          if c == q then quote := none
          i := i + 1
      else if c == '/' && n == '/' then i := cs.size
      else if c == '/' && n == '*' then inBlock := true; i := i + 2
      else
        if c == '"' || c == '\'' then quote := some c
        if !c.isWhitespace then has := true
        i := i + 1
    out := out.push has
  return out

inductive Role where
  | driver | setup | bench | peripheral
  deriving BEq, Hashable, Inhabited

def Role.rank : Role → Nat
  | .driver => 0 | .setup => 1 | .bench => 2 | .peripheral => 3

def Role.name : Role → String
  | .driver => "driver" | .setup => "setup" | .bench => "bench"
  | .peripheral => "peripheral"

def Role.min (a b : Role) : Role := if a.rank ≤ b.rank then a else b
def Role.max (a b : Role) : Role := if a.rank ≤ b.rank then b else a

def Role.all : List Role := [.driver, .setup, .bench, .peripheral]

def Role.ofName? : String → Option Role
  | "setup" => some .setup | "bench" => some .bench
  | "peripheral" => some .peripheral | _ => none

def padLeft (s : String) (n : Nat) : String := "".pushn ' ' (n - s.length) ++ s
def padRight (s : String) (n : Nat) : String := s.pushn ' ' (n - s.length)

def codeLines (src : String) : Array Bool := Id.run do
  let cs := src.toList.toArray
  let mut out : Array Bool := #[false]
  let mut i := 0
  let mut depth := 0
  let mut lineComment := false
  let mut inString := false
  while i < cs.size do
    let c := cs[i]!
    let next := if i + 1 < cs.size then cs[i+1]! else ' '
    if c == '\n' then
      out := out.push false
      lineComment := false
      i := i + 1
      continue
    if lineComment then
      i := i + 1
      continue
    if depth > 0 then
      if c == '/' && next == '-' then depth := depth + 1; i := i + 2
      else if c == '-' && next == '/' then depth := depth - 1; i := i + 2
      else i := i + 1
      continue
    if inString then
      out := out.set! (out.size - 1) true
      if c == '\\' then
        if next == '\n' then out := out.push true
        i := i + 2
      else
        if c == '"' then inString := false
        i := i + 1
      continue
    if c == '-' && next == '-' then lineComment := true; i := i + 2; continue
    if c == '/' && next == '-' then depth := 1; i := i + 2; continue
    if c == '"' then
      inString := true
      out := out.set! (out.size - 1) true
      i := i + 1
      continue
    if c == '\'' && i + 2 < cs.size then
      if cs[i+1]! == '\\' && i + 3 < cs.size && cs[i+3]! == '\'' then
        out := out.set! (out.size - 1) true; i := i + 4; continue
      if cs[i+1]! != '\\' && cs[i+1]! != '\n' && cs[i+2]! == '\'' then
        out := out.set! (out.size - 1) true; i := i + 3; continue
    if !c.isWhitespace then out := out.set! (out.size - 1) true
    i := i + 1
  return out

def statementEnd (src : String) (start stop : Nat) : Nat := Id.run do
  let lines := (src.splitOn "\n").toArray
  let mut depth : Int := 0
  for l in [start:stop+1] do
    let line := lines[l-1]!
    let line := (line.splitOn "--")[0]!
    let cs := line.toList.toArray
    for j in [:cs.size] do
      let c := cs[j]!
      if c == '(' || c == '[' || c == '{' || c == '⟨' then depth := depth + 1
      else if c == ')' || c == ']' || c == '}' ||
            c == '⟩' then depth := depth - 1
      else if c == ':' && depth == 0 && j + 1 < cs.size &&
            cs[j+1]! == '=' then return l
  return stop

def lineStarts (src : String) : Array Bool := Id.run do
  let cs := src.toList.toArray
  let mut out : Array Bool := #[true]
  let mut i := 0
  let mut depth := 0
  let mut lineComment := false
  let mut inString := false
  while i < cs.size do
    let c := cs[i]!
    let next := if i + 1 < cs.size then cs[i+1]! else ' '
    if c == '\n' then
      lineComment := false
      out := out.push (depth == 0 && !inString)
      i := i + 1
      continue
    if lineComment then i := i + 1; continue
    if depth > 0 then
      if c == '/' && next == '-' then depth := depth + 1; i := i + 2
      else if c == '-' && next == '/' then depth := depth - 1; i := i + 2
      else i := i + 1
      continue
    if inString then
      if c == '\\' then
        if next == '\n' then out := out.push false
        i := i + 2
      else
        if c == '"' then inString := false
        i := i + 1
      continue
    if c == '-' && next == '-' then lineComment := true; i := i + 2; continue
    if c == '/' && next == '-' then depth := 1; i := i + 2; continue
    if c == '"' then inString := true
    i := i + 1
  return out

def headerAsAxiom (text : String) (short : String) (type : String) :
    String := Id.run do
  let cs := text.toList.toArray
  let str (a b : Nat) : String := String.ofList (cs.extract a b).toList
  let isIdent (c : Char) : Bool :=
    c.isAlphanum || c == '_' || c == '?' || c == '!' || c == '.' || c == '\''
  let keywords := ["def", "abbrev", "theorem", "lemma", "opaque", "instance"]
  let mut i := 0
  let mut depth : Int := 0
  let mut comment := 0
  let mut inString := false
  let mut doc : Option (Nat × Nat) := none
  let mut kw : Option Nat := none
  let mut mods : Array String := #[]
  let mut named : Option String := none
  let mut typed := false
  while i < cs.size do
    let c := cs[i]!
    let next := if i + 1 < cs.size then cs[i+1]! else ' '
    if comment > 0 then
      if c == '/' && next == '-' then comment := comment + 1; i := i + 2
      else if c == '-' && next == '/' then
        comment := comment - 1; i := i + 2
        if comment == 0 && doc.any (·.2 == 0) then
          doc := doc.map fun (a, _) => (a, i)
      else i := i + 1
      continue
    if inString then
      if c == '\\' then i := i + 2
      else
        if c == '"' then inString := false
        i := i + 1
      continue
    if c == '-' && next == '-' then
      while i < cs.size && cs[i]! != '\n' do i := i + 1
      continue
    if c == '/' && next == '-' then
      if kw.isNone && doc.isNone && i + 2 < cs.size && cs[i+2]! == '-' then
        doc := some (i, 0)
      comment := 1; i := i + 2; continue
    if c == '"' then inString := true; i := i + 1; continue
    if c == '(' || c == '[' || c == '{' || c == '⟨' then depth := depth + 1
    else if c == ')' || c == ']' || c == '}' || c == '⟩' then depth := depth - 1
    else if c == ':' && next != '=' && depth == 0 && kw.isSome then typed := true
    else if depth == 0 && kw.isSome && ((c == ':' && next == '=') ||
        (c == 'w' && (i == 0 || !isIdent cs[i-1]!) &&
          str i (i + 5) == "where" && !(cs[i+5]?.any isIdent))) then
      if !typed then break
      let ax := s!"{" ".intercalate mods.toList}{if mods.isEmpty then "" else " "}\
        axiom{(named.map (" " ++ ·)).getD ""}{str kw.get! i |>.trimAsciiEnd}"
      let some (a, b) := doc | return ax
      return s!"{str a b}\n{ax}"
    else if kw.isNone && depth == 0 && isIdent c &&
        (i == 0 || !isIdent cs[i-1]!) then
      let mut j := i
      while j < cs.size && isIdent cs[j]! do j := j + 1
      let w := str i j
      if keywords.contains w then
        kw := some j
        if w == "instance" then
          mods := #["@[instance]"] ++ mods
          let mut k := j
          while k < cs.size && cs[k]!.isWhitespace do k := k + 1
          unless k < cs.size && (cs[k]!.isAlpha || cs[k]! == '_') do
            named := some short
      else if w == "private" || w == "protected" then mods := mods.push w
      i := j
      continue
    i := i + 1
  let mods' := mods.filter (· != "@[instance]")
  let ax := s!"{" ".intercalate mods'.toList}{if mods'.isEmpty then "" else " "}\
    axiom {short} : {type}"
  match doc with
  | some (a, b) => return s!"{str a b}\n{ax}"
  | none => return ax

def scopeCommand (line : String) : Bool :=
  ["namespace", "section", "noncomputable section", "end", "open", "variable",
    "universe", "set_option", "export"].any fun k =>
    line == k || line.startsWith (k ++ " ")

partial def irBodyConsts (b : IR.FnBody) (acc : Array Name) : Array Name :=
  let exprConsts (e : IR.Expr) (acc : Array Name) : Array Name :=
    match e with
    | .fap c _ | .pap c _ => acc.push c
    | .ctor i _ | .reuse _ i _ _ => acc.push i.name
    | _ => acc
  match b with
  | .vdecl _ _ e b => irBodyConsts b (exprConsts e acc)
  | .jdecl _ _ v b => irBodyConsts b (irBodyConsts v acc)
  | .case tid _ _ cs =>
    cs.foldl (fun acc alt => match alt with
      | .ctor i b => irBodyConsts b (acc.push i.name)
      | .default b => irBodyConsts b acc) (acc.push tid)
  | .set _ _ _ b | .setTag _ _ b | .uset _ _ _ b | .sset _ _ _ _ _ b
  | .inc _ _ _ _ b | .dec _ _ _ _ b | .del _ b => irBodyConsts b acc
  | _ => acc

def resultHead (t : Expr) : Option Name := t.getForallBody.getAppFn.constName?

def binderInfos : Expr → Array BinderInfo
  | .forallE _ _ b bi => #[bi] ++ binderInfos b
  | _ => #[]

partial def mentionsUncut (env : Environment) (isCut : Name → Bool)
    (cutArgs : Name → Bool) (e : Expr) : Array Name × Array Name :=
  let rec go (e : Expr) :
    StateM (Std.HashSet Expr × Array Name × Array Name) Unit := do
    if (← get).1.contains e then return
    modify fun (v, m, c) => (v.insert e, m, c)
    if let some f := e.getAppFn.constName? then
      let cut := isCut f
      if cut then
        modify fun (v, m, c) => (v, m, c.push f)
        if !cutArgs f then return
      if e.isApp || cut then
        unless cut do modify fun (v, m, c) => (v, m.push f, c)
        let bis := match env.find? f with
          | some ci => binderInfos ci.type
          | none => #[]
        let args := e.getAppArgs
        for i in [:args.size] do
          if bis[i]?.all (fun b => b.isExplicit || b.isInstImplicit) then
            go args[i]!
        return
    match e with
    | .const n _ => modify fun (v, m, c) => (v, m.push n, c)
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b => go b
    | .proj n _ b => modify (fun (v, m, c) => (v, m.push n, c)); go b
    | _ => pure ()
  let (_, _, m, c) := (go e).run ({}, #[], #[]) |>.2 |> fun s => ((), s)
  (m, c)

def mentions (ci : ConstantInfo) : Array Name :=
  let used := ci.getUsedConstantsAsSet.toArray
  match ci with
  | .inductInfo v => used ++ v.ctors.toArray
  | _ => used

partial def rightSides (e : Expr) : Option (Array Expr) :=
  let e := e.getForallBody.consumeMData
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``Eq, #[_, _, r] | some ``Iff, #[_, r] => some #[r]
  | some ``And, #[p, q] => do return (← rightSides p) ++ (← rightSides q)
  | _, _ => none

def checkStatement (env : Environment) (sdir : System.FilePath)
    (rel : System.FilePath → String)
    (leanOptions : Array String)
    (pkgOfModule : Name → Option String) (moduleOf : Name → Option Name)
    (rangeOf : Name → Option DeclarationRanges) (owner : Name → Option Name)
    (sources : Std.HashMap System.FilePath String)
    (fileOf : Std.HashMap Name System.FilePath) (thms : Array Name)
    (stmt sOwn cutsHit proofDeps : Std.HashSet Name) : IO Bool := do
  let mut problems : Array String := #[]
  let mut whole : Std.HashMap Name (Std.HashSet Nat) := {}
  let mut asAxiom : Std.HashMap Name (Std.HashMap Nat (String × Nat)) := {}
  let mut axiomed : Std.HashSet Name := {}
  for d in sOwn do
    let some mod := moduleOf d | continue
    let some r := rangeOf d | problems := problems.push s!"{d}: no source range"; continue
    let ls := whole.getD mod {}
    whole := whole.insert mod
      ((List.range' r.range.pos.line
        (r.range.endPos.line + 1 - r.range.pos.line)).foldl (·.insert ·) ls)
  let mut axiomRoots : Array Name := #[]
  for t in thms do
    if (env.find? t).any (·.type.isConst) then continue
    axiomRoots := axiomRoots.push t
  for c in cutsHit do
    if (stmt.contains c) || (owner c).any sOwn.contains then continue
    if owner c != some c then
      problems := problems.push s!"cut {c}: declared by {owner c}, not in S"
      continue
    axiomRoots := axiomRoots.push c
  for p in proofDeps do
    if owner p != some p then
      problems := problems.push s!"proof {p}: declared by {owner p}, not \
        stated by its own lines"
      continue
    axiomRoots := axiomRoots.push p
  for d in axiomRoots do
    let some mod := moduleOf d | continue
    let some r := rangeOf d | problems := problems.push s!"{d}: no source range"; continue
    let some file := fileOf[mod]? | problems := problems.push s!"{d}: no source"; continue
    let lines := (sources[file]!.splitOn "\n").toArray
    let text := "\n".intercalate
      ((lines.extract (r.range.pos.line - 1) r.range.endPos.line).toList)
    let some ci := env.find? d | continue
    let type ← try
        let (f, _) ← (Meta.MetaM.run' (Meta.ppExpr ci.type)).toIO
          { fileName := "", fileMap := default,
            options := ({} : Options).setBool `pp.fullNames true
              |>.set `format.width (1000000 : Nat) }
          { env }
        pure (toString f)
      catch _ => pure "_"
    let a := headerAsAxiom text (privateToUserName d).getString! type
    axiomed := axiomed.insert d
    asAxiom := asAxiom.insert mod
      ((asAxiom.getD mod {}).insert r.range.pos.line (a, r.range.endPos.line))
  let modNames := env.header.moduleNames
  let written := modNames.filter fun m => whole.contains m || asAxiom.contains m
  let writtenSet : Std.HashSet Name := written.foldl (·.insert ·) {}
  let modIdx : Std.HashMap Name Nat :=
    modNames.zipIdx.foldl (fun m (n, i) => m.insert n i) {}
  let importsOf (m : Name) : Array Name :=
    match modIdx[m]? with
    | some i => env.header.moduleData[i]!.imports.map (·.module)
    | none => #[]
  let join (cs : List Name) : Name := cs.foldl (init := .anonymous) fun
    | acc, .str _ s => acc.str s
    | acc, .num _ i => acc.num i
    | acc, .anonymous => acc
  let prefixes (n : Name) : List Name :=
    (List.range n.components.length).map fun k => join (n.components.take (k + 1))
  let mut openable : Std.HashSet Name := {}
  for n in sOwn.toList ++ axiomed.toList do
    for p in prefixes n do
      for k in [0:p.components.length] do
        openable := openable.insert (join (p.components.drop k))
  for (n, _) in env.constants.toList do
    if (pkgOfModule ((moduleOf n).getD .anonymous)).isNone then
      for p in (prefixes n).dropLast do openable := openable.insert p
  let mut scopeLines := 0
  let mut keptLines := 0
  for m in written do
    let mut seen : Std.HashSet Name := {}
    let mut work := #[m]
    while !work.isEmpty do
      let n := work.back!
      work := work.pop
      if seen.contains n then continue
      seen := seen.insert n
      work := work ++ (importsOf n).filter fun i => (pkgOfModule i).isSome
    let mut imps : Array Name := #[]
    for n in modNames do
      if !seen.contains n then continue
      if n != m && writtenSet.contains n then imps := imps.push (n)
      for i in importsOf n do
        if (pkgOfModule i).isNone && !imps.contains i then imps := imps.push i
    let file := fileOf[m]!
    let src := sources[file]!
    let lines := (src.splitOn "\n").toArray
    let starts := lineStarts src
    let wl := whole.getD m {}
    let ax := asAxiom.getD m {}
    let kept (l : Nat) : Bool := wl.contains l || ax.contains l
    let mut out := s!"-- {m}: the statement's lines of {rel file} (S), and \
      the scope\n-- commands they are elaborated in, written by LeanTcb.lean.  An \
      `axiom` stands\n-- for a theorem's statement, a witness the statement \
      names (a cut) or a\n-- proof the lines cite: its type, not its proof.\n"
    for i in imps do out := out ++ s!"import {i}\n"
    out := out ++ "\nnoncomputable section\n"
    let mut prev := 0
    let mut l := 1
    while l ≤ lines.size do
      let line := lines[l-1]!
      let mark := if l != prev + 1 then s!"\n-- {rel file}:{l}\n" else ""
      if let some (a, last) := ax[l]? then
        out := out ++ mark ++ a ++ "\n"
        keptLines := keptLines + (a.splitOn "\n").length
        prev := last; l := last + 1; continue
      if wl.contains l then
        out := out ++ mark ++ line ++ "\n"
        keptLines := keptLines + 1
        prev := l; l := l + 1; continue
      if (starts[l-1]?.getD false) && scopeCommand line then
        let mut last := l
        while last < lines.size && !(lines[last]!.trimAscii.isEmpty) &&
            (lines[last]!.startsWith " " || lines[last]!.startsWith "\t") &&
            !kept (last + 1) do
          last := last + 1
        let attached := lines[last-1]!.trimAsciiEnd.toString.endsWith " in"
        let mut nextCmd := last + 1
        while nextCmd ≤ lines.size && (lines[nextCmd-1]!.trimAscii.isEmpty ||
            !(starts[nextCmd-1]?.getD false)) do
          nextCmd := nextCmd + 1
        let narrowed : Option String := do
          guard (l == last && line.startsWith "open " && !attached)
          let [pre, rest] := line.splitOn "(" | none
          let [ids, ""] := rest.splitOn ")" | none
          let ns := (pre.drop 5).trimAscii.toString.toName
          let ids := (ids.splitOn " ").filter (· ≠ "")
          let keep := ids.filter fun i =>
            let n := ns ++ i.toName
            !env.contains n || (pkgOfModule ((moduleOf n).getD .anonymous)).isNone ||
              (owner n).any fun o => sOwn.contains o || axiomed.contains o
          guard (keep.length != ids.length)
          return if keep.isEmpty then "" else
            s!"{pre}({" ".intercalate keep}) -- narrowed: {rel file}:{l}"
        let narrowedNs : Option String := do
          guard (l == last && line.startsWith "open " && !attached)
          let nss := ((line.drop 5).toString.splitOn " ").filter (· ≠ "")
          guard (nss.all fun s => s.all fun c => c.isAlphanum || c == '.' || c == '_')
          guard (nss.all fun s => !["scoped", "hiding", "renaming", "in"].contains s)
          let keep := nss.filter fun s => openable.contains s.toName
          guard (keep.length != nss.length)
          return if keep.isEmpty then "" else
            s!"open {" ".intercalate keep} -- narrowed: {rel file}:{l}"
        let narrowed := narrowed <|> narrowedNs
        if !attached || kept nextCmd then
          if let some t := narrowed then
            if !t.isEmpty then
              out := out ++ mark ++ t ++ "\n"
              scopeLines := scopeLines + 1
          else
            for k in [l:last+1] do
              out := out ++ (if k == l then mark else "") ++ lines[k-1]! ++ "\n"
              scopeLines := scopeLines + 1
          prev := last
        l := last + 1; continue
      l := l + 1
    let path := modToFilePath sdir (m) "lean"
    if let some d := path.parent then IO.FS.createDirAll d
    IO.FS.writeFile path out
  let lean := (← findSysroot) / "bin" / "lean"
  let lp := (← IO.getEnv "LEAN_PATH").getD ""
  let mut log := ""
  let mut failed := false
  for m in written do
    let src := modToFilePath sdir (m) "lean"
    let olean := modToFilePath sdir (m) "olean"
    let o ← IO.Process.output {
      cmd := lean.toString
      args := leanOptions.map ("-D" ++ ·) ++
        #["-R", sdir.toString, "-o", olean.toString, src.toString]
      env := #[("LEAN_PATH", some s!"{sdir}:{lp}")] }
    let msgs := o.stdout ++ o.stderr
    if !msgs.trimAscii.isEmpty then log := log ++ s!"== {m}\n{msgs}\n"
    if o.exitCode != 0 then
      failed := true
      problems := problems.push s!"{m}: Lean reports errors"
      break
  let mut compared := 0
  if !failed then
    searchPathRef.modify (sdir :: ·)
    let env2 ← importModules (written.map ({ module := · })) {}
      (loadExts := false)
    for m2 in env2.header.moduleNames do
      if (pkgOfModule m2).isSome && !writtenSet.contains m2 then
        problems := problems.push s!"{m2}: the package's own module, imported"
    let back (n : Name) : Name := n
    let isThm (env : Environment) (n : Name) : Bool :=
      (env.find? n).any (· matches .thmInfo _)
    let erase (thm : Name → Bool) (e : Expr) : Expr := e.replace fun
      | .const n _ => if thm n then some (.const `_proof []) else none
      | _ => none
    let backE (e : Expr) : Expr :=
      erase (fun n => isThm env2 n || isThm env n) <| e.replace fun
        | .const n ls => if isPrivateName n then some (.const (back n) ls) else none
        | _ => none
    let eraseE := erase (isThm env)
    let mut declared : Std.HashSet Name := {}
    for (m2, i) in env2.header.moduleNames.zipIdx do
      if !writtenSet.contains m2 then continue
      for ci2 in env2.header.moduleData[i]!.constants do
        let n := back ci2.name
        declared := declared.insert n
        compared := compared + 1
        let some ci1 := env.find? n
          | unless ci2 matches .thmInfo _ do
              problems := problems.push s!"{n}: not a constant of the packages"
        let ty2 := backE ci2.type
        if axiomed.contains n then
          unless ci2 matches .axiomInfo _ && ty2 == eraseE ci1.type &&
              ci2.levelParams == ci1.levelParams do
            problems := problems.push s!"{n}: its axiom's type is not the package's"
          continue
        if ci1.levelParams != ci2.levelParams || eraseE ci1.type != ty2 then
          problems := problems.push s!"{n}: type differs from the package's"
          continue
        let same : Bool := match ci1, ci2 with
          | .defnInfo v1, .defnInfo v2 => eraseE v1.value == backE v2.value
          | .opaqueInfo v1, .opaqueInfo v2 => eraseE v1.value == backE v2.value
          | .thmInfo _, .thmInfo _ | .axiomInfo _, .axiomInfo _
          | .quotInfo _, .quotInfo _ | .recInfo _, .recInfo _ => true
          | .inductInfo v1, .inductInfo v2 =>
            v1.ctors == v2.ctors.map back && v1.numParams == v2.numParams &&
              v1.numIndices == v2.numIndices
          | .ctorInfo v1, .ctorInfo v2 =>
            v1.cidx == v2.cidx && v1.numFields == v2.numFields
          | _, _ => false
        unless same do
          problems := problems.push s!"{n}: differs from the package's"
    for c in stmt do
      unless declared.contains c do
        problems := problems.push s!"{c}: in S, but not declared by the lines"
    for c in cutsHit do
      unless declared.contains c do
        problems := problems.push s!"{c}: a cut the statement names, not declared"
    for t in thms do
      let some ci := env.find? t | continue
      unless (ci.type.constName?.any declared.contains) || declared.contains t do
        problems := problems.push s!"{t}: its statement is not declared"
  let summary := if problems.isEmpty then
      s!"statement as Lean: {written.size} modules ({keptLines} lines of S's \
        declarations, {scopeLines} of scope commands) in {rel sdir}, compiled \
        by Lean; its {compared} constants are the packages'"
    else s!"statement as Lean: FAILED, {problems.size} problems (see \
        {rel (sdir / "check.txt")})"
  IO.FS.writeFile (sdir / "check.txt")
    (summary ++ "\n\n" ++ "\n".intercalate problems.toList ++ "\n\n" ++ log)
  IO.eprintln summary
  for p in problems.extract 0 20 do IO.eprintln s!"  {p}"
  return problems.isEmpty

def taskCName (c : String) : Bool :=
  c.startsWith "lean_task_" || c.startsWith "lean_io_promise" ||
    ["lean_io_as_task", "lean_io_map_task", "lean_io_bind_task", "lean_io_wait",
      "lean_io_wait_any", "lean_io_cancel", "lean_io_get_task_state",
      "lean_io_check_canceled"].contains c

def readPanicEntries (path : System.FilePath) :
    IO (Except String (Std.HashSet String)) := do
  let txt ← IO.FS.readFile path
  let lines := txt.splitOn "\n"
  let tc := s!"---v{Lean.versionString}"
  unless lines.any (fun l => l.startsWith "# toolchain:" &&
      l.trimAscii.toString.endsWith tc) do
    return .error s!"{path}: made for another toolchain than v\
      {Lean.versionString}; run tools/panic-entries.py"
  return .ok (lines.foldl (fun s l =>
    if l.isEmpty || l.startsWith "#" then s else s.insert l.trimAscii.toString)
    {})

def panicLeanNames : List Name :=
  [`panic, `panicCore, `panicWithPos, `panicWithPosWithDecl, `outOfBounds,
    `panicImpl, `Lean.Internal.panicCore]

def panicSink? (env : Environment) (cnames : Std.HashSet String) (x : Name) :
    Option String :=
  if panicLeanNames.contains x then some x.toString
  else match getExternNameFor env `c x with
    | some c => if cnames.contains c then some s!"{x} (extern {c})"
                else if taskCName c then some s!"task: {x} (extern {c})"
                else none
    | none => none

def kernelOf (env : Environment) (x : Name) : Option Name := Id.run do
  let mut m := x
  while !m.isAnonymous do
    if let .str p "_unsafe_rec" := m then m := p
    if env.contains m then return some m
    m := m.getPrefix
  return none

def nonTerm? (env : Environment) (x : Name) : Option (String × Name) := do
  let k ← kernelOf env x
  let ci ← env.find? k
  if ci.isUnsafe && (IR.findEnvDecl env x) matches some (.extern ..) then none
  if ci.isUnsafe then return ("unsafe", k)
  if ci matches .opaqueInfo _ then
    if env.contains (Compiler.mkUnsafeRecName k) then return ("partial", k)
  if ci matches .defnInfo { safety := .partial, .. } then
    return ("partial", k)
  none

structure Finding where
  decl : Name
  via : Name
  path : Array Name
  kind : String

def panicScan (env : Environment) (pkgOf : Name → Option String)
    (owner : Name → Option Name) (isExcluded : Name → Bool)
    (cnames : Std.HashSet String) (roots : Array Name)
    (inScope : Std.HashSet Name) :
    Array Finding × Std.HashMap Name (Name × Name) × Std.HashMap Name Name ×
      Nat := Id.run do
  let calls (c : Name) : Array Name := match IR.findEnvDecl env c with
    | some (.fdecl _ _ _ b _) => irBodyConsts b #[]
    | _ => #[]
  let ours (x : Name) : Bool := (pkgOf x).isSome && (owner x).isSome
  let mut parent : Std.HashMap Name Name := {}
  let mut seen : Std.HashSet Name := {}
  let mut queue : Array Name := roots
  let mut qi := 0
  for r in roots do seen := seen.insert r
  while qi < queue.size do
    let c := queue[qi]!
    qi := qi + 1
    if isExcluded c then continue
    for x in calls c do
      unless seen.contains x do
        seen := seen.insert x
        parent := parent.insert x c
        queue := queue.push x
  let mut implements : Std.HashMap Name Name := {}
  for (n, ci) in env.constants.toList do
    if ci.isUnsafe then continue
    if let some t := Compiler.getImplementedBy? env n then
      implements := implements.insert (privateToUserName t) n
  let implOf (k : Name) : Option Name := Id.run do
    let mut m := privateToUserName k
    while !m.isAnonymous do
      if let some s := implements[m]? then return some s
      m := m.getPrefix
    return none
  let mut memo : Std.HashMap Name (Array (Array Name × String)) := {}
  let mut libImpls : Std.HashMap Name (Name × Name) := {}
  let mut findings : Array Finding := #[]
  let mut scanned := 0
  for c in queue do
    let some d := owner c | continue
    unless inScope.contains d do continue
    if isExcluded c then continue
    scanned := scanned + 1
    if let some (k, _) := nonTerm? env c then
      findings := findings.push { decl := d, via := c, path := #[c], kind := k }
    for x in calls c do
      if let some s := panicSink? env cnames x then
        findings := findings.push
          { decl := d, via := c, path := #[x], kind := s!"panic: {s}" }
        continue
      if ours x then
        if !(owner x).any inScope.contains then
          if let some (k, _) := nonTerm? env x then
            findings := findings.push
              { decl := d, via := c, path := #[x], kind := k }
        continue
      let hits ← match memo[x]? with
        | some h => pure h
        | none => do
          let mut hits : Array (Array Name × String) := #[]
          let mut par : Std.HashMap Name Name := {}
          let mut vis : Std.HashSet Name := {}
          vis := vis.insert x
          let mut q : Array Name := #[x]
          let mut i := 0
          while i < q.size do
            let y := q[i]!
            i := i + 1
            let pathTo (z : Name) : Array Name := Id.run do
              let mut p := #[z]
              let mut w := z
              while w != x do
                w := par.getD w x
                p := p.push w
              return p.reverse
            if let some s := panicSink? env cnames y then
              hits := hits.push (pathTo y, s!"panic: {s}")
              continue
            if let some (k, kc) := nonTerm? env y then
              if k == "unsafe" && (implOf kc).isSome then
                libImpls := libImpls.insert kc ((implOf kc).get!, x)
              else hits := hits.push (pathTo y, k)
            for z in calls y do
              if ours z || vis.contains z then continue
              vis := vis.insert z
              par := par.insert z y
              q := q.push z
          memo := memo.insert x hits
          pure hits
      for (p, k) in hits do
        findings := findings.push { decl := d, via := c, path := p, kind := k }
  return (findings, libImpls, parent, scanned)

def rootPath (parent : Std.HashMap Name Name) (owner : Name → Option Name)
    (c : Name) : Array Name := Id.run do
  let mut p : Array Name := #[]
  let mut w := c
  let mut n := 0
  while n < 10000 do
    n := n + 1
    let o := (owner w).getD w
    if p.back? != some o then p := p.push o
    match parent[w]? with
    | some v => w := v
    | none => break
  return p.reverse

def printCodeLines (files : List String) : IO UInt32 := do
  for f in files do
    let flags := codeLines (← IO.FS.readFile f)
    let code := (List.range flags.size).filter (flags[·]!) |>.map (· + 1)
    IO.println (" ".intercalate (f :: toString flags.size :: code.map toString))
  return 0

def main (args : List String) : IO UInt32 := do
  if let "--code-lines" :: files := args then return ← printCodeLines files
  let opts ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => IO.eprintln e; return 2
  let opts ← match opts.vendoredFile with
    | none => pure opts
    | some f => do
      let mut o := opts
      for l in (← IO.FS.readFile f).splitOn "\n" do
        if l.trimAscii.isEmpty then continue
        match l.splitOn "=" with
        | p :: n :: more =>
          o := { o with vendored := o.vendored.push (p, "=".intercalate (n :: more)) }
        | _ => IO.eprintln s!"--vendored-file {f}: {l}: expected Pkg=Name"
               return 2
      pure o
  let packages := if opts.packages.isEmpty then
      #[("Framework", #[`Framework, `FrameworkTest]),
          ("PBFT", #[`Lib4, `Server]), ("HotStuff", #[`Lib4H, `ServerH])]
    else opts.packages
  let cutTypes := if opts.cutTypes.isEmpty then
      #[`ProofBuilder.Leaf, `ProofBuilder.Edge, `ProofBuilder.Tree,
        `ProofBuilderImplementation.TopLevel,
        `ProgramBuilder.Leaf, `ProgramBuilder.Edge, `ProgramBuilder.Tree1,
        `ProgramBuilder.TreeNat, `ProgramBuilderSum2.Tree2,
          `ProgramBuilderSum3.Tree3]
    else opts.cutTypes
  let parseSpec (s : String) : Except String (Name × String) :=
    match s.splitOn ":" with
    | [m, n] => .ok (m.toName, n)
    | _ => .error s!"{s}: expected Module:Name"
  let some thmSpecs := (opts.theorems.mapM parseSpec).toOption
    | IO.eprintln "bad --theorems"; return 2
  let some execSpecs := (opts.exec.mapM parseSpec).toOption
    | IO.eprintln "bad --exec"; return 2
  let some linkSpecs := (opts.links.mapM parseSpec).toOption
    | IO.eprintln "bad --link"; return 2
  if thmSpecs.isEmpty then IO.eprintln "--theorems is required"; return 2

  initSearchPath (← findSysroot)
  let mods := (thmSpecs ++ execSpecs ++ linkSpecs).map (·.1) |>.toList.eraseDups
  let env ← importModules (mods.map ({ module := · })).toArray {}
      (loadExts := false)
  let modNames := env.header.moduleNames

  let moduleOf (n : Name) : Option Name :=
      (env.getModuleIdxFor? n).map (modNames[·.toNat]!)
  let pkgOfModule (m : Name) : Option String :=
    packages.findSome? fun (p, pres) =>
      if pres.any (·.isPrefixOf m) then some p else none
  let pkgOf (n : Name) : Option String := (moduleOf n).bind pkgOfModule

  let resolve (spec : Name × String) : Except String Name := do
    let (m, s) := spec
    let n := s.toName
    if env.contains n then return n
    let some idx := env.getModuleIdx? m | throw s!"{m}: no such module"
    let cands := env.header.moduleData[idx.toNat]!.constNames.filter fun c =>
      n.isSuffixOf (privateToUserName c)
    match cands with
    | #[c] => return c
    | #[] => throw s!"{m}:{s}: not found"
    | cs => throw s!"{m}:{s}: ambiguous, could be any of {cs.toList}"
  let thms ← match thmSpecs.mapM resolve with
    | .ok t => pure t
    | .error e => IO.eprintln e; return 1
  let roots ← match execSpecs.mapM resolve with
    | .ok t => pure t
    | .error e => IO.eprintln e; return 1
  let links ← match linkSpecs.mapM resolve with
    | .ok t => pure t
    | .error e => IO.eprintln e; return 1

  let csimp : Array Compiler.CSimp.Entry :=
      (List.range modNames.size).toArray.foldl (fun acc i =>
    (Compiler.CSimp.ext.ext.getModuleEntries env i).foldl
        (fun acc e => match e with
      | .global e | .scoped _ e => acc.push e) acc) #[]
  let csimpByFrom : Std.HashMap Name Name :=
      csimp.foldl (fun m e => m.insert e.fromDeclName e.thmName) {}
  let implTargets : Std.HashSet Name :=
      csimp.foldl (fun s e => s.insert e.toDeclName) {}
  let closure (roots : Array Name) (seen : Std.HashSet Name) :
      Std.HashSet Name := Id.run do
    let mut s := seen
    let mut work := roots
    while !work.isEmpty do
      let c := work.back!
      work := work.pop
      if s.contains c then continue
      if (pkgOf c).isNone then
        if let some t := csimpByFrom[c]? then
          if (pkgOf t).isSome && !s.contains t then work := work.push t
        continue
      s := s.insert c
      let some ci := env.find? c | continue
      work := work ++ (mentions ci).filter (!s.contains ·)
      if let some t := csimpByFrom[c]? then work := work.push t
    return s
  let isPropType (t : Expr) : IO Bool := do
    try
      let (b, _) ← (Meta.MetaM.run' (Meta.isProp t)).toIO
        { fileName := "", fileMap := default } { env }
      return b
    catch _ => return false
  let logical0 := closure thms {}

  let relevant (e : Expr) : IO (Array Name) :=
    e.getUsedConstants.filterM fun c => do
      if (pkgOf c).isNone then return false
      let some ci := env.find? c | return false
      if ci matches .thmInfo _ then return false
      if ci matches .inductInfo _ | .ctorInfo _ | .recInfo _ then return true
      return !(← isPropType ci.type)
  let mut logical := logical0
  let mut linkVia : Std.HashMap Name Name := {}
  let mut counted : Array String := #[]
  for (l, spec) in links.zip opts.links do
    let some rs := rightSides (env.find? l).get!.type
      | IO.eprintln s!"--link {spec}: not an equation, an Iff, or a \
          conjunction of them"
        return 1
    let mut bad : Array Name := #[]
    let mut seen : Std.HashSet Name := {}
    let mut work : Array Name := #[]
    for r in rs do work := work ++ (← relevant r)
    while !work.isEmpty do
      let c := work.back!
      work := work.pop
      if seen.contains c || logical0.contains c then continue
      seen := seen.insert c
      match env.find? c with
      | some (.defnInfo v) => work := work ++ (← relevant v.value)
      | _ => bad := bad.push c
    if !bad.isEmpty then
      let more := if bad.size > 8 then s!" and {bad.size - 8} more" else ""
      IO.eprintln s!"warning: --link {spec}: not counted, its right side \
        rests on {(bad.extract 0 8).toList}{more}, which the theorems do not \
        verify"
      continue
    counted := counted.push spec
    let s := closure #[l] logical
    linkVia := s.fold (fun m c =>
      if logical.contains c then m else m.insert c l) linkVia
    logical := s

  let rangeOf (n : Name) : Option DeclarationRanges :=
    declRangeExt.find? (level := .exported) env n <|> declRangeExt.find?
      (level := .server) env n
  let owner (n : Name) : Option Name := Id.run do
    let mut m := n
    while !m.isAnonymous do
      if env.contains m && (pkgOf m).isSome &&
          (rangeOf m).isSome then return some m
      m := m.getPrefix
    return none
  let mut ownedBy : Std.HashMap Name (Array Name) := {}
  for (m, i) in modNames.zipIdx do
    if (pkgOfModule m).isNone then continue
    for c in env.header.moduleData[i]!.constNames do
      if let some o := owner c then
        ownedBy := ownedBy.insert o ((ownedBy.getD o #[]).push c)
  let mut ownersIn : Std.HashMap Name (Array (Name × Nat × Nat)) := {}
  for (o, _) in ownedBy do
    let some m := moduleOf o | continue
    let some r := rangeOf o | continue
    ownersIn := ownersIn.insert m
      ((ownersIn.getD m #[]).push (o, r.range.pos.line, r.range.endPos.line))
  let declaredBy (d : Name) : Array Name := Id.run do
    let some m := moduleOf d | return #[]
    let some r := rangeOf d | return #[]
    let mut out := #[]
    for (o, a, b) in ownersIn.getD m #[] do
      if r.range.pos.line ≤ a && b ≤ r.range.endPos.line then
        out := out ++ ownedBy.getD o #[]
    return out
  let enclosing (d : Name) : Option Name := do
    let m ← moduleOf d
    let r ← rangeOf d
    let (o, _, _) ← (ownersIn.getD m #[]).find? fun (o, a, b) =>
      o != d && a ≤ r.range.pos.line && r.range.endPos.line ≤ b
    return o
  let mut stmt : Std.HashSet Name := {}
  let mut cutsHit : Std.HashSet Name := {}
  let mut via : Std.HashMap Name Name := {}
  let isCut (c : Name) : Bool := (pkgOf c).isSome && (opts.cuts.contains c ||
      ((env.find? c).bind (resultHead ·.type)).any cutTypes.contains)
  let cutArgs (c : Name) : Bool := opts.cuts.contains c
  let stmtMentions (ci : ConstantInfo) : Array Name × Array Name :=
    let (m, c) := mentionsUncut env isCut cutArgs ci.type
    let (m', c') := match ci.value? (allowOpaque := true) with
      | some v => mentionsUncut env isCut cutArgs v
      | none => (#[], #[])
    let ctors := match ci with | .inductInfo v => v.ctors.toArray | _ => #[]
    (m ++ m' ++ ctors, c ++ c')
  let mut swork : Array (Name × Name) := #[]
  for t in thms do
    let (m, c) := mentionsUncut env isCut cutArgs (env.find? t).get!.type
    swork := swork ++ m.map (·, t)
    cutsHit := c.foldl (·.insert ·) cutsHit
  let mut cutsTyped : Std.HashSet Name := {}
  let mut linesDone : Std.HashSet Name := {}
  let mut proofDeps : Std.HashSet Name := {}
  while !swork.isEmpty || cutsHit.any (!cutsTyped.contains ·) ||
      stmt.any (fun c => (owner c).any (!linesDone.contains ·)) do
    if swork.isEmpty && cutsHit.all cutsTyped.contains then
      for c in stmt.toArray do
        let some o := owner c | continue
        if linesDone.contains o then continue
        linesDone := linesDone.insert o
        let ds := declaredBy o
        swork := swork ++ ds.map (·, o)
        for c in ds do
          let some ci := env.find? c | continue
          let some v := ci.value? (allowOpaque := true) | continue
          for p in v.getUsedConstants do
            if (pkgOf p).isNone || proofDeps.contains p then continue
            if owner p != some p then continue
            let some pi := env.find? p | continue
            unless pi matches .thmInfo _ || (← isPropType pi.type) do continue
            if let some e := enclosing p then
              swork := swork.push (e, o)
              continue
            proofDeps := proofDeps.insert p
            via := via.insert p o
            let (m, cs) := mentionsUncut env isCut cutArgs pi.type
            swork := swork ++ m.map (·, p)
            cutsHit := cs.foldl (·.insert ·) cutsHit
      continue
    if swork.isEmpty then
      for c in cutsHit.toArray do
        if cutsTyped.contains c then continue
        cutsTyped := cutsTyped.insert c
        let some ci := env.find? c | continue
        let (m, cs) := mentionsUncut env isCut cutArgs ci.type
        swork := swork ++ m.map (·, c)
        cutsHit := cs.foldl (·.insert ·) cutsHit
      continue
    let (c, parent) := swork.back!
    swork := swork.pop
    if stmt.contains c then continue
    if (pkgOf c).isNone then continue
    let some ci := env.find? c | continue
    if ci matches .thmInfo _ then continue
    if !(ci matches .inductInfo _ | .ctorInfo _ | .recInfo _) then
      if ← isPropType ci.type then continue
    stmt := stmt.insert c
    via := via.insert c parent
    let (m, cs) := stmtMentions ci
    cutsHit := cs.foldl (·.insert ·) cutsHit
    swork := swork ++ (m.filter (!stmt.contains ·)).map (·, c)
  for c in opts.cuts do
    unless env.contains
        c do IO.eprintln s!"warning: --cut {c}: no such constant"

  let exMods : Std.HashSet Name :=
      opts.excludes.foldl (fun s n => if modNames.contains n then s.insert n
        else s) {}
  for n in opts.excludes do
    unless env.contains n || exMods.contains n do
      IO.eprintln s!"warning: --exclude {n}: no such constant or module"
  let isExcluded (c : Name) : Bool :=
    let o := (owner c).getD c
    opts.excludes.contains o || opts.excludes.contains c ||
      (moduleOf o).any exMods.contains
  for c in stmt do
    if isExcluded c then
      IO.eprintln s!"--exclude: {c} is in the statement, which reads it"
      return 1

  let mut initRoots : Array Name := #[]
  for (m, i) in modNames.zipIdx do
    if (pkgOfModule m).isNone then continue
    for c in env.header.moduleData[i]!.constNames do
      if let some f :=
          getInitFnNameFor? env c then initRoots := initRoots.push c |>.push f
  let reach (start : Array Name) (stop : Name → Bool) :
      Std.HashSet Name × Std.HashSet Name := Id.run do
    let mut execs : Std.HashSet Name := {}
    let mut externs : Std.HashSet Name := {}
    let mut work := start
    while !work.isEmpty do
      let c := work.back!
      work := work.pop
      if execs.contains c then continue
      if isExcluded c || stop c then continue
      execs := execs.insert c
      match IR.findEnvDecl env c with
      | some (.fdecl _ _ _ b _) => work := work ++ (irBodyConsts b #[]).filter
                                    (!execs.contains ·)
      | some (.extern ..) => externs := externs.insert c
      | none => pure ()
    return (execs, externs)
  let (execs, externs) := reach (roots ++ initRoots) fun _ => false
  let roleMods : Std.HashSet Name := opts.roles.foldl (fun s (_, ns) =>
    ns.foldl (fun s n => if modNames.contains n then s.insert n else s) s) {}
  let roots0 : Std.HashSet Name := env.constants.fold (fun s c _ =>
    s.insert (c.components.headD .anonymous)) {}
  for (r, ns) in opts.roles do
    for n in ns do
      if roleMods.contains n || env.contains n then continue
      unless roots0.contains (n.components.headD .anonymous) do continue
      if env.constants.fold (fun b c _ => b || n.isPrefixOf c) false then continue
      IO.eprintln s!"warning: --role {r}: {n}: no such constant, constant \
        under it, or module"
  let markOf (c : Name) : Option Role :=
    let o := (owner c).getD c
    opts.roles.foldl (fun acc (r', ns) =>
      if ns.any (fun n => n.isPrefixOf o || n.isPrefixOf c) ||
          (moduleOf o).any ns.contains then
        match Role.ofName? r', acc with
        | some r, some a => some (a.max r)
        | some r, none => some r
        | none, a => a
      else acc) none
  let upTo (r : Role) : Std.HashSet Name :=
    (reach (roots ++ initRoots ++ (execs.toArray.filter fun c =>
        (markOf c).any (·.rank ≤ r.rank)))
      fun c => (markOf c).any (·.rank > r.rank)).1
  let driven := upTo .driver
  let setUp := upTo .setup
  let benched := upTo .bench
  let cwd0 ← IO.currentDir
  let mut cFiles : Array (String × String × Nat) := #[]
  let mut cText : Array String := #[]
  for (p, fs) in opts.cSources do
    for f in fs do
      let path : System.FilePath := if (f : System.FilePath).isAbsolute then f
        else cwd0 / f
      unless ← path.pathExists do
        IO.eprintln s!"--c {p}: no file {f}"; return 2
      let src ← IO.FS.readFile path
      cText := cText.push src
      cFiles := cFiles.push (p, f, ((cCodeLines src).filter id).size)
  if !opts.cSources.isEmpty then
    let defines (sym : String) : Bool := cText.any fun src =>
      (src.splitOn sym).length > 1 &&
        ((src.splitOn (sym ++ "(")).length > 1 ||
          (src.splitOn (sym ++ " (")).length > 1)
    let mut undefinedSyms : Array (Name × String) := #[]
    for c in externs do
      if (pkgOf c).isNone then continue
      let some sym := getExternNameFor env `c c | continue
      unless defines sym do undefinedSyms := undefinedSyms.push (c, sym)
    for (c, sym) in undefinedSyms.qsort (fun a b => a.2 < b.2) do
      IO.eprintln s!"warning: --c: {c}'s C function {sym} is in none of the \
        files named"

  let owners (s : Std.HashSet Name) : Std.HashSet Name := s.fold
      (fun acc n => match owner n with | some o => acc.insert o | none => acc)
      {}
  let lOwn := owners logical
  let lOwn0 := owners logical0
  let linkOwn : Std.HashMap Name Name := linkVia.fold (fun m c l =>
    match owner c with
    | some o => if lOwn0.contains o || m.contains o then m else m.insert o l
    | none => m) {}
  let sOwn := owners stmt
  let sVia : Std.HashMap Name Name := stmt.fold (fun m n =>
    match owner n, via[n]? with
    | some o, some p =>
       if m.contains o then m else m.insert o ((owner p).getD p)
    | _, _ => m) {}
  let execTypes : Std.HashSet Name := execs.fold (fun acc c =>
    match env.find? c with
    | some ci => ci.type.getUsedConstants.foldl (fun acc t =>
        if (pkgOf t).isSome &&
                  (env.find? t).any (· matches .inductInfo _) then acc.insert t
        else acc) acc
    | none => acc) {}
  let eOwn := owners (execs.union execTypes)
  let typesOf (s : Std.HashSet Name) : Std.HashSet Name := s.fold (fun acc c =>
    match env.find? c with
    | some ci => ci.type.getUsedConstants.foldl (fun acc t =>
        if execTypes.contains t then acc.insert t else acc) acc
    | none => acc) s
  let driverOwn := owners (typesOf driven)
  let setupOwn := owners (typesOf setUp)
  let benchOwn := owners (typesOf benched)
  let roleOf (d : Name) : Role :=
    match markOf d with
    | some r => r
    | none =>
      if driverOwn.contains d then .driver
      else if setupOwn.contains d then .setup
      else if benchOwn.contains d then .bench else .peripheral
  let extOwn := owners externs
  let decls : Std.HashSet Name :=
      (lOwn.union eOwn).filter (!isExcluded ·)
  let exInL := lOwn.toArray.filter isExcluded
  if !exInL.isEmpty then
    IO.eprintln s!"warning: --exclude: {exInL.size} excluded declarations are \
      in L, checked by the theorems: {(exInL.extract 0 8).toList}"
  let mut implementations : Std.HashSet Name := {}
  for (m, i) in modNames.zipIdx do
    if (pkgOfModule m).isNone then continue
    for c in env.header.moduleData[i]!.constNames do
      if let some g :=
          Compiler.getImplementedBy? env c then implementations :=
                                                 implementations.insert g

  let mut cells : Array (Name × Cell × String) := #[]
  for d in decls.toArray.qsort Name.lt do
    let some pkg := pkgOf d | continue
    let exec := eOwn.contains d
    let mut why : Array String := #[]
    if sOwn.contains d then why := why.push
                             s!"statement (via {sVia.getD d .anonymous})"
    if (env.find? d).any (· matches .axiomInfo _) then why := why.push "axiom"
    if exec && !lOwn.contains d then why := why.push "unverified-code"
    if extOwn.contains d then why := why.push "extern"
    if (Compiler.getImplementedBy? env d).isSome then why :=
                                                       why.push "implemented_by"
    if exec && !implTargets.contains d && implementations.contains d then
      why := why.push "implementation"
    let has (w : String) : Bool := why.any (·.startsWith w)
    let trust : Trust :=
      if why.isEmpty then .checked
      else if !exec then .statement
      else if has "extern" || has "implement" then .foreign
      else if has "unverified-code" then .modeled
      else .statement
    let checkedWhy := match linkOwn[d]? with
      | some l => s!"linked (via {l})"
      | none => if exec then "verified-code" else "proof"
    cells := cells.push (d, { pkg, exec, trust },
      if why.isEmpty then checkedWhy else ",".intercalate why.toList)

  let roleOfDecl : Std.HashMap Name Role := cells.foldl (fun m (d, cell, _) =>
    if cell.exec then m.insert d (roleOf d) else m) {}
  let effectful : List Name := [``IO, ``EIO, ``BaseIO]
  for (d, cell, _) in cells do
    unless cell.exec && roleOfDecl[d]? == some .setup do continue
    let some ci := env.find? d | continue
    if (resultHead ci.type).any effectful.contains then
      IO.eprintln s!"warning: --role setup: {d} is in IO ({ci.type.getForallBody.getAppFn}): \
        setup must be pure"
    if cell.trust == .foreign then
      IO.eprintln s!"warning: --role setup: {d} is foreign: setup must be pure"

  if let some pf := opts.panics then
    let some ef := opts.panicEntries
      | IO.eprintln "--panics needs --panic-entries (tools/panic-entries.txt)"
        return 2
    let cnames ← match ← readPanicEntries ef with
      | .ok c => pure c
      | .error e => IO.eprintln e; return 2
    let inScope : Std.HashSet Name := cells.foldl (fun s (d, cell, _) =>
      if cell.exec && (cell.trust == .checked || cell.trust == .statement)
      then s.insert d else s) {}
    let mut allRoots := roots
    for (m, i) in modNames.zipIdx do
      if (pkgOfModule m).isNone then continue
      for c in env.header.moduleData[i]!.constNames do
        if let some f := getInitFnNameFor? env c then
          allRoots := allRoots.push c |>.push f
    let (fs, libImpls, parent, scanned) :=
      panicScan env pkgOf owner isExcluded cnames allRoots inScope
    let isPanic (f : Finding) : Bool := f.kind.startsWith "panic"
    let key (f : Finding) : String :=
      s!"{f.decl}\t{f.path[0]!}\t{f.kind}"
    let mut uniq : Std.HashMap String Finding := {}
    for f in fs do
      unless uniq.contains (key f) do uniq := uniq.insert (key f) f
    let fs := uniq.toArray.map (·.2) |>.qsort fun a b => key a < key b
    let nPanic := (fs.filter isPanic).size
    let nTerm := fs.size - nPanic
    let mut byKind : Std.HashMap String Nat := {}
    for f in fs do
      let k := if isPanic f then f.kind
        else s!"{f.kind}: {((kernelOf env f.path.back!).getD f.path.back!)}"
      byKind := byKind.insert k (byKind.getD k 0 + 1)
    let decls : Std.HashSet Name := fs.foldl (·.insert ·.decl) {}
    let summary := s!"panic scan: {nPanic} reachable panic sites and {nTerm} \
      reachable non-terminating (partial or unsafe) sites, in {decls.size} \
      declarations ({scanned} IR declarations of {inScope.size} in-scope \
      declarations scanned)"
    let mut txt := summary ++ s!"\n\nroots: {opts.exec.toList}, theorems: \
      {opts.theorems.toList}\n\n== by kind (the constant that panics, or \
      the one that may not terminate)\n"
    for (k, n) in byKind.toArray.qsort (fun a b => a.1 < b.1) do
      txt := txt ++ s!"{padLeft (toString n) 6}  {k}\n"
    txt := txt ++ "\n== findings: our declaration [kind], the call (its IR \
      constant: callee -> ... -> the bad constant), and the path from a root\n"
    for f in fs do
      txt := txt ++ s!"\n{f.decl} [{f.kind}]\n  {f.via}: \
        {" -> ".intercalate (f.path.toList.map toString)}\n  from: \
        {" -> ".intercalate ((rootPath parent owner f.via).toList.map
          toString)}\n"
    txt := txt ++ s!"\n== the library's unsafe implementations of safe \
      definitions the code goes through ({libImpls.size}; not findings: an \
      @[implemented_by] of the core library, trusted as its externs are)\n"
    for (i, (spec, thru)) in libImpls.toArray.qsort (fun a b =>
        a.1.toString < b.1.toString) do
      txt := txt ++ s!"  {i} (implements {spec}; reached through {thru})\n"
    IO.FS.writeFile pf txt
    IO.println summary
    if let some sf := opts.panicSymbols then
      let mut out := s!"# the packages' native symbols: in, out, lib (LeanTcb \
        --panic-symbols; roots {opts.exec.toList})\n"
      for (m, i) in modNames.zipIdx do
        if (pkgOfModule m).isNone then continue
        let pre := mkPackageSymbolPrefix
          (env.getModulePackageByIdx? i)
        for d in IR.declMapExt.getModuleEntries env i do
          let n := d.name
          let sym := match getExportNameFor? env n with
            | some (.str .anonymous e) => e
            | _ => if n == `main then "_lean_main" else n.mangle pre
          let kind := match owner n with
            | some o => if !inScope.contains o then "out"
                else if parent.contains n || allRoots.contains n then "in"
                else "in-unreached"
            | none => "lib"
          out := out ++ s!"{kind} {sym} {mkMangledBoxedName sym} {n}\n"
      IO.FS.writeFile sf out
    if opts.panicGate && !fs.isEmpty then
      IO.eprintln s!"panic gate: FAILED, {fs.size} reachable panic or \
        non-terminating sites (see {pf})"
      return 1
    if opts.panicsOnly then return 0

  let srcPath ← getSrcSearchPath
  let mut fileOf : Std.HashMap Name System.FilePath := {}
  let mut lineCells : Std.HashMap System.FilePath (Std.HashMap Nat Cell) := {}
  let mut lineRoles : Std.HashMap System.FilePath (Std.HashMap Nat Role) := {}
  let mut sources : Std.HashMap System.FilePath String := {}
  let mut missing : Array Name := #[]
  let mark (m : Std.HashMap Nat Cell) (a b : Nat) (c : Cell) :
      Std.HashMap Nat Cell := Id.run do
    let mut m := m
    for l in [a:b+1] do
      m := m.insert l (match m[l]? with | some o => o.join c | none => c)
    return m
  for (d, cell, _) in cells do
    let some mod := moduleOf d | continue
    let some r := rangeOf d | continue
    let file ← match fileOf[mod]? with
      | some f => pure (some f)
      | none => do
        let f ← srcPath.findWithExt "lean" mod
        if let some f := f then fileOf := fileOf.insert mod f
        pure f
    let some file := file | missing := missing.push mod; continue
    unless sources.contains file do sources :=
                                     sources.insert file (← IO.FS.readFile file)
    let m := lineCells.getD file {}
    lineCells :=
        lineCells.insert file (mark m r.range.pos.line r.range.endPos.line cell)
    if let some role := roleOfDecl[d]? then
      let mut rm := lineRoles.getD file {}
      for l in [r.range.pos.line:r.range.endPos.line+1] do
        rm := rm.insert l (match rm[l]? with | some o => o.min role | none => role)
      lineRoles := lineRoles.insert file rm
  for t in thms do
    if (env.find? t).any (·.type.isConst) then continue
    let some mod := moduleOf t | continue
    let some file := fileOf[mod]? | continue
    let some r := rangeOf t | continue
    let some pkg := pkgOf t | continue
    let stop := statementEnd sources[file]! r.range.pos.line r.range.endPos.line
    let m := lineCells.getD file {}
    lineCells := lineCells.insert file
      (mark m r.range.pos.line stop { pkg, exec := false, trust := .statement })
  for m in missing.toList.eraseDups do
    IO.eprintln s!"warning: no source for module {m}"

  let allCells : Array Cell := packages.foldl (fun acc (p, _) =>
    acc ++ ([Trust.statement, .modeled, .foreign, .checked].map
        ({ pkg := p, exec := true, trust := · })).toArray ++
      #[{ pkg := p, exec := false, trust := .statement },
        { pkg := p, exec := false, trust := .checked }]) #[]
  let wanted := allCells.filter fun c =>
    (opts.category.all fun k => k == "all" ||
        k == s!"{c.pkg.toLower}:{c.category}") &&
    (opts.trust.all fun k => k == "all" || k == c.trust.name ||
        (k == "assumed" && c.trust != .checked))
  if wanted.isEmpty then
    IO.eprintln "no cell matches --category/--trust (category is \
      <package>:executable or <package>:logical, trust is statement, modeled, \
      foreign, checked, assumed or all; a logical cell is statement or checked)"
    return 2

  let files := lineCells.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  let codeOf : Std.HashMap System.FilePath (Array Bool) :=
    sources.fold (fun m f s => m.insert f (codeLines s)) {}
  let cwd ← IO.currentDir
  let rel (f : System.FilePath) : String := Id.run do
    let fs := f.normalize.components
    let cs := cwd.normalize.components
    let mut i := 0
    while i < fs.length && i < cs.length && fs[i]! == cs[i]! do i := i + 1
    if i ≤ 1 then return f.toString
    return "/".intercalate (List.replicate (cs.length - i) ".." ++ fs.drop i)
  let uncounted := opts.links.filter (!counted.contains ·)
  let linksText := if opts.links.isEmpty then "" else
    s!", links {counted.toList}" ++
      (if uncounted.isEmpty then "" else s!" (not counted: {uncounted.toList})")
  let roleAt (file : System.FilePath) (l : Nat) : Role :=
    ((lineRoles.getD file {})[l]?).getD .driver
  let render (cell : Cell) (role : Option Role := none) : String × Nat :=
      Id.run do
    let roleText := match role with
      | some r => s!", role {r.name}" | none => ""
    let mut out := s!"-- {cell.pkg}, {cell.category}, {cell.trust.name}\
      {roleText}: theorems {opts.theorems.toList}, executable \
      {opts.exec.toList}{linksText}\n"
    let mut loc := 0
    for (file, m) in files do
      let lines := (sources[file]!.splitOn "\n").toArray
      let code := codeOf[file]!
      let ls := (m.toArray.filter fun (l, c) => c == cell &&
          role.all (· == roleAt file l)).map (·.1) |>.qsort (· < ·)
      let mut prev := 0
      for l in ls do
        if l != prev + 1 then out := out ++ s!"\n-- {rel file}:{l}\n"
        out := out ++ lines[l-1]! ++ "\n"
        if code[l-1]?.getD false then loc := loc + 1
        prev := l
    return (out ++ s!"\n-- {loc} lines of code\n", loc)

  let mut table : Array (Cell × Nat) := #[]
  let mut roleTable : Array (Cell × Role × Nat) := #[]
  let assumedExec (c : Cell) : Bool :=
    c.exec && (c.trust == .modeled || c.trust == .foreign)
  for cell in wanted do
    let (text, loc) := render cell
    table := table.push (cell, loc)
    if let some f := opts.out then
      if wanted.size == 1 then IO.FS.writeFile f text
    if let some dir := opts.outdir then
      IO.FS.createDirAll dir
      IO.FS.writeFile (dir / s!"{cell.slug}.lean") text
    if !opts.roles.isEmpty && assumedExec cell then
      for role in Role.all do
        let (text, loc) := render cell role
        roleTable := roleTable.push (cell, role, loc)
        if let some dir := opts.outdir then
          IO.FS.writeFile (dir / s!"{cell.slug}-{role.name}.lean") text
  if opts.out.isSome && wanted.size != 1 then
    IO.eprintln
        "--out takes one cell: name a --category and a --trust (or use --outdir)"
    return 2

  let mut txt :=
      s!"theorems: {opts.theorems.toList}\nexecutable: {opts.exec.toList}\n"
  if !opts.links.isEmpty then
    txt := txt ++ s!"links: {counted.toList}" ++
      (if uncounted.isEmpty then "" else s!" (not counted: {uncounted.toList})")
      ++ "\n"
  let col (s : String) : String := "  " ++ padLeft s 11
  let withC := !opts.cSources.isEmpty || !opts.vendored.isEmpty
  txt := txt ++ "\n" ++ padRight ("".pushn ' ' 36 ++ "assumed correct") 63 ++
    col "checked" ++ (if withC then "  foreign C, not Lean" else "") ++ "\n"
  txt := txt ++ s!"{"".pushn ' ' 24}{col "A statement"}{col "B modeled"}\
    {col "B' foreign"}{col "by Lean"}\
    {if withC then s!"{col "C ours"}  vendored" else ""}\n"
  let trusts := [Trust.statement, .modeled, .foreign, .checked]
  for (p, _) in packages do
    if opts.packages.isEmpty &&
        !table.any (fun (c, n) => c.pkg == p && n != 0) then continue
    for exec in [true, false] do
      let get (t : Trust) : String :=
        match table.find?
          (fun (c, _) => c.pkg == p && c.exec == exec && c.trust == t) with
        | some (_, n) => toString n
        | none => "-"
      let label := s!"{p}: {if exec then "executable" else "logical"}\
        {if exec && opts.execNote.isSome then "*" else ""}"
      let cCols := if !withC then "" else if !exec then col "-" ++ "  -" else
        let n := cFiles.foldl (fun a (q, _, k) => if q == p then a + k else a) 0
        let vs := (opts.vendored.filter (·.1 == p)).map (·.2)
        col (toString n) ++ "  " ++ (if vs.isEmpty then "-" else
          ("\n" ++ "".pushn ' ' (24 + 13 * 5 + 2)).intercalate vs.toList)
      txt := txt ++ padRight label 24 ++
        String.join (trusts.map (col ∘ get)) ++ cCols ++ "\n"
  txt := txt ++ "
A   statement: in a theorem's statement (or an axiom): specification that also
    runs, the theorems' meaning and the compiled code at once; read it.
B   modeled: executable code no theorem or counted link covers, the runner;
    trusted to realize the model (the network, the runtime) the statement
    quantifies over, for the program the statement pins.
B'  foreign: as B, but its compiled code is not its Lean definition (C, an
    @[extern] or an @[implemented_by]).
checked: Lean checked it against the theorems, or a counted link lemma.
"
  if withC then txt := txt ++ "C ours: lines of code of our own C the package \
    links in (--c; c-sources.txt);
    vendored: the vendored and system libraries it links (--vendored),
    uncounted.  Both are behind B'.
"
  if let some note := opts.execNote then txt := txt ++ s!"\n* {note}\n"
  if !opts.roles.isEmpty then
    let col9 (s : String) : String := "  " ++ padLeft s 10
    txt := txt ++ s!"\nB and B', by role (--role):\n\n\
      {"".pushn ' ' 24}{padRight "  B modeled" 48}  B' foreign\n\
      {"".pushn ' ' 24}{String.join (Role.all.map (col9 ·.name))}\
      {String.join (Role.all.map (col9 ·.name))}\n"
    for (p, _) in packages do
      let get (t : Trust) (r : Role) : String :=
        match roleTable.find? (fun (c, r', _) =>
            c.pkg == p && c.trust == t && r' == r) with
        | some (_, _, n) => toString n
        | none => "-"
      txt := txt ++ padRight s!"{p}: executable\
        {if opts.execNote.isSome then "*" else ""}" 24 ++
        String.join ((Role.all.map (get .modeled)).map col9) ++
        String.join ((Role.all.map (get .foreign)).map col9) ++ "\n"
    txt := txt ++ "
driver:     what a deployment runs and is trusted for (the protocol's wiring to
            the runner, the runner, the configuration's check).
setup:      what a deployment runs to compute the configuration and the
            application it hands the driver: a parameter of the theorems, or
            a choice among them (the flags' table and parser, the
            configuration's records); pure, by its types.
bench:      what drives the benchmarks and tests (workloads, the driver that
            hands them results, the tests' checks).
peripheral: none of those (profiling, tracing, statistics, printing).
The roles are the run's claim (--role), by reachability from the roots.
"
  if !opts.excludes.isEmpty then
    txt := txt ++ s!"\nexcluded (a parameter, in no cell): \
      {opts.excludes.toList}\n"

  let mut linesTsv := "file\tfirst\tlast\tcell\n"
  for (file, m) in files do
    let ls := m.toArray.qsort (fun a b => a.1 < b.1)
    let mut i := 0
    while i < ls.size do
      let (first, c) := ls[i]!
      let mut j := i
      while j + 1 < ls.size && ls[j+1]!.1 == ls[j]!.1 + 1 && ls[j+1]!.2 == c do
        j := j + 1
      linesTsv := linesTsv ++ s!"{rel file}\t{first}\t{ls[j]!.1}\t{c.slug}\n"
      i := j + 1

  let mut locTsv := "file\tfirst\tlast\tcell\trole\n"
  for (file, m) in files do
    let code := codeOf[file]!
    let roleText (l : Nat) (c : Cell) : String :=
      if assumedExec c then (roleAt file l).name else "-"
    let ls := (m.toArray.filter fun (l, _) => code[l-1]?.getD false).qsort
      (fun a b => a.1 < b.1)
    let mut i := 0
    while i < ls.size do
      let (first, c) := ls[i]!
      let r := roleText first c
      let mut j := i
      while j + 1 < ls.size && ls[j+1]!.1 == ls[j]!.1 + 1 && ls[j+1]!.2 == c &&
          roleText ls[j+1]!.1 c == r do
        j := j + 1
      locTsv := locTsv ++ s!"{rel file}\t{first}\t{ls[j]!.1}\t{c.slug}\t{r}\n"
      i := j + 1

  if let some (bname, bdir) := opts.compare then
    let bdir := if bdir.isAbsolute then bdir else cwd / bdir
    let bfile := bdir / "lines.tsv"
    unless (← bfile.pathExists) do
      IO.eprintln s!"--compare: no {bfile} (run {bname} first)"; return 2
    let slugCell : Std.HashMap String Cell :=
      allCells.foldl (fun m c => m.insert c.slug c) {}
    let mut base : Std.HashMap String (Std.HashMap Nat Cell) := {}
    for row in ((← IO.FS.readFile bfile).splitOn "\n").drop 1 do
      match row.splitOn "\t" with
      | [f, a, b, slug] =>
        let some c := slugCell[slug]? | IO.eprintln s!"--compare: cell {slug}?"
                                        return 2
        let mut m := base.getD f {}
        for l in [a.toNat!:b.toNat!+1] do m := m.insert l c
        base := base.insert f m
      | _ => pure ()
    let here : Std.HashMap String (Std.HashMap Nat Cell) :=
      files.foldl (fun h (f, m) => h.insert (rel f) m) {}
    let mut codeRel : Std.HashMap String (Array Bool) :=
      files.foldl (fun h (f, _) => h.insert (rel f) codeOf[f]!) {}
    for (f, _) in base do
      unless codeRel.contains f do
        codeRel := codeRel.insert f (codeLines (← IO.FS.readFile (cwd / f)))
    let isCode (f : String) (l : Nat) : Bool :=
      ((codeRel.getD f #[])[l-1]?).getD false
    let inBase (f : String) (l : Nat) : Bool := ((base.getD f {})[l]?).isSome
    let baseStatement (f : String) (l : Nat) : Bool :=
      ((base.getD f {})[l]?).any (·.trust == .statement)

    let mut newCount : Std.HashMap Cell Nat := {}
    let mut newByFile : Array (String × Nat) := #[]
    for (f, m) in here.toArray.qsort (fun a b => a.1 < b.1) do
      let mut n := 0
      for (l, c) in m do
        if isCode f l && !inBase f l then
          newCount := newCount.insert c (newCount.getD c 0 + 1)
          n := n + 1
      if n > 0 then newByFile := newByFile.push (f, n)
    let mut stmtCount : Std.HashMap (String × Bool × Option Trust) Nat := {}
    for (f, m) in base do
      for (l, bc) in m do
        if bc.trust == .statement && isCode f l then
          let k := (bc.pkg, bc.exec, ((here.getD f {})[l]?).map (·.trust))
          stmtCount := stmtCount.insert k (stmtCount.getD k 0 + 1)

    let col (s : String) : String := "  " ++ padLeft s 11
    let trusts := [Trust.statement, .modeled, .foreign, .checked]
    let mut ctxt := s!"\ncompared with {bname} ({rel bdir}): its lines.tsv\n"
    ctxt := ctxt ++ s!"\nnot in {bname} (in none of its cells), by the cell \
      here (only-here.lean):\n\n"
    ctxt := ctxt ++ padRight ("".pushn ' ' 36 ++ "assumed correct") 63 ++
      col "checked" ++ "\n"
    ctxt := ctxt ++ s!"{"".pushn ' ' 24}{col "A statement"}{col "B modeled"}\
      {col "B' foreign"}{col "by Lean"}\n"
    for (p, _) in packages do
      for exec in [true, false] do
        let get (t : Trust) : String :=
          if !exec && (t == .modeled || t == .foreign) then "-" else
            toString (newCount.getD { pkg := p, exec, trust := t } 0)
        ctxt := ctxt ++ padRight s!"{p}: {if exec then "executable" else
          "logical"}" 24 ++ String.join (trusts.map (col ∘ get)) ++ "\n"
    let total := newCount.fold (fun a _ n => a + n) 0
    ctxt := ctxt ++ s!"\n{total} lines of code, by module:\n"
    for (f, n) in newByFile.qsort (fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)) do
      ctxt := ctxt ++ s!"  {padLeft (toString n) 7}  {f}\n"
    ctxt := ctxt ++ s!"\n{bname}'s statement (A) lines, by its cell's \
      package and category and by the cell here (statement-checked.lean: \
      those checked here):\n\n"
    ctxt := ctxt ++ s!"{"".pushn ' ' 24}{col "A statement"}{col "B modeled"}\
      {col "B' foreign"}{col "by Lean"}{col "in no cell"}\n"
    for (p, _) in packages do
      for exec in [true, false] do
        let get (t : Option Trust) : String :=
          toString (stmtCount.getD (p, exec, t) 0)
        ctxt := ctxt ++ padRight s!"{p}: {if exec then "executable" else
          "logical"}" 24 ++
          String.join ((trusts.map some ++ [none]).map (col ∘ get)) ++ "\n"
    txt := txt ++ ctxt

    if let some dir := opts.outdir then
      let lines (sel : String → Nat → Cell → Bool) (what : String) :
          String := Id.run do
        let mut out := s!"-- {what}: theorems {opts.theorems.toList}, \
          executable {opts.exec.toList}, compared with {bname}\n"
        let mut loc := 0
        for cell in allCells do
          let mut part := ""
          let mut n := 0
          for (file, m) in files do
            let f := rel file
            let src := (sources[file]!.splitOn "\n").toArray
            let ls := (m.toArray.filter fun (l, c) => c == cell && sel f l c)
              |>.map (·.1) |>.qsort (· < ·)
            let mut prev := 0
            for l in ls do
              if l != prev + 1 then part := part ++ s!"\n-- {f}:{l}\n"
              part := part ++ src[l-1]! ++ "\n"
              if isCode f l then n := n + 1
              prev := l
          if n > 0 then
            out := out ++ s!"\n-- == {cell.pkg}, {cell.category}, \
              {cell.trust.name} here: {n} lines of code\n" ++ part
            loc := loc + n
        return out ++ s!"\n-- {loc} lines of code\n"
      IO.FS.writeFile (dir / "only-here.lean")
        (lines (fun f l _ => !inBase f l) s!"not in {bname}'s cells")
      IO.FS.writeFile (dir / "statement-checked.lean")
        (lines (fun f l c => c.trust == .checked && baseStatement f l)
          s!"{bname}'s statement (A), checked here")
  IO.print txt
  if let some dir := opts.outdir then
    IO.FS.writeFile (dir / "table.txt") txt
    let mut tsv := "declaration\tmodule\tcell\twhy\trole\n"
    for (d, cell, why) in cells do
      let role := match roleOfDecl[d]? with
        | some r => if opts.roles.isEmpty then "-" else r.name
        | none => "-"
      tsv := tsv ++ s!"{d}\t{(moduleOf d).getD .anonymous}\t{cell.slug}\t\
        {why}\t{role}\n"
    IO.FS.writeFile (dir / "decls.tsv") tsv
    IO.FS.writeFile (dir / "lines.tsv") linesTsv
    IO.FS.writeFile (dir / "loc.tsv") locTsv
    if withC then
      let mut ctxt := "package\tfile\tlines of code\n"
      for (p, f, n) in cFiles do ctxt := ctxt ++ s!"{p}\t{f}\t{n}\n"
      for (p, v) in opts.vendored do ctxt := ctxt ++ s!"{p}\tvendored: {v}\t-\n"
      IO.FS.writeFile (dir / "c-sources.txt") ctxt

  if let some sdir := opts.statementDir then
    let sdir := if sdir.isAbsolute then sdir else cwd / sdir
    let ok ← checkStatement env sdir rel opts.leanOptions pkgOfModule moduleOf
      rangeOf owner sources fileOf thms stmt sOwn cutsHit proofDeps
    unless ok do return 1
  return 0
