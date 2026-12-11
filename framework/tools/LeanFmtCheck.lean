import Lean
open Lean Elab

def squash (s : String) : String :=
  let words := s.toList.splitBy (fun a b => a.isWhitespace == b.isWhitespace)
  " ".intercalate ((words.filter (fun w => !w.all Char.isWhitespace)).map
    String.ofList)

partial def diffStx (a b : Syntax) : Option (Syntax × Syntax) :=
  match a, b with
  | .missing, .missing => none
  | .atom _ v, .atom _ w =>
    if v == w || squash v == squash w then none else some (a, b)
  | .ident _ r n _, .ident _ r' n' _ =>
    if r.toString == r'.toString && n == n' then none else some (a, b)
  | .node _ k as, .node _ k' bs =>
    if k != k' || as.size != bs.size then some (a, b)
    else Id.run do
      for i in [0:as.size] do
        if let some d := diffStx as[i]! bs[i]! then return some d
      return none
  | _, _ => some (a, b)

def parseRelevant (stx : Syntax) : Bool :=
  let k := stx.getKind
  !(k == ``Parser.Command.declaration || k == ``Parser.Command.variable ||
    k == ``Parser.Command.mutual || k == ``Parser.Command.attribute ||
    k == ``Parser.Command.deriving ||
    (k.toString.splitOn "#").length > 1 ||
    k == ``Parser.Command.eval || k == ``Parser.Command.check ||
    k == ``Parser.Command.print || k == ``Parser.Command.printAxioms ||
    k == ``Parser.Command.exit)

unsafe def parseFile (path : System.FilePath) (env? : Option Environment) :
    IO (Syntax × Array Syntax × List String × Environment) := do
  let src ← IO.FS.readFile path
  let inputCtx := Parser.mkInputContext src path.toString
  let (header, mps, msgs) ← Parser.parseHeader inputCtx
  let env ← match env? with
    | some env => pure env
    | none => do
      enableInitializersExecution
      let (env, msgs') ← processHeader header {} msgs inputCtx
      if msgs'.hasErrors then
        let errs ← msgs'.toList.mapM (·.toString)
        throw <| IO.userError s!"importing failed: {String.join errs}"
      pure env
  let ctx : Command.Context :=
    { fileName := path.toString, fileMap := inputCtx.fileMap, snap? := none,
      cancelTk? := none }
  let mut st := Command.mkState env {} {}
  let mut mps := mps
  let mut cmds := #[]
  let mut errors : List String := []
  repeat
    let s := st
    let scope := s.scopes.head!
    let pmctx : Parser.ParserModuleContext :=
      { env := s.env, options := scope.opts,
        currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let (cmd, mps', pmsgs) := Parser.parseCommand inputCtx pmctx mps {}
    mps := mps'
    for m in pmsgs.toList do
      errors := errors ++ [s!"line {m.pos.line}: {← m.data.toString}"]
    cmds := cmds.push cmd
    if Parser.isTerminalCommand cmd then break
    if parseRelevant cmd then
      let r ← (((Command.elabCommand cmd).run ctx).run st).toBaseIO
      match r with
      | .ok (_, s') => st := s'
      | .error _ => pure ()
  return (header, cmds, errors, env)

def lineOf (path : System.FilePath) (stx : Syntax) : IO String := do
  let src ← IO.FS.readFile path
  match stx.getPos? with
  | some p => return toString (FileMap.ofString src |>.toPosition p).line
  | none => return "?"

unsafe def checkPair (orig new : System.FilePath) : IO (Option String) := do
  let (h, cs, e, env) ← parseFile orig none
  let (h', cs', e', _) ← parseFile new (some env)
  if let some _ := diffStx h h' then return some "the header differs"
  if e.length != e'.length then
    return some s!"{e.length} parse errors before and {e'.length} after: \
      {e'.headD ""}"
  for i in [0:min cs.size cs'.size] do
    if let some (_, b) := diffStx cs[i]! cs'[i]! then
      return some s!"command {i + 1} differs, at line {← lineOf new b} \
        (command at line {← lineOf new cs'[i]!})"
  if cs.size != cs'.size then
    return some s!"{cs.size} commands before and {cs'.size} after"
  return none

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mut failed := false
  let mut rest := args
  while true do
    match rest with
    | o :: n :: more =>
      rest := more
      let r ← try checkPair o n catch e => pure (some s!"error: {e}")
      match r with
      | none => IO.println s!"ok {n}"
      | some why => IO.println s!"FAIL {n}: {why}"; failed := true
      (← IO.getStdout).flush
    | _ => break
  return if failed then 1 else 0
