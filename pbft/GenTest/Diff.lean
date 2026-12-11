import Lib4.Pbft3.RSMMain

open Lean Elab Command Meta in
partial def firstDiff (a b : Expr) (path : String) (cnt : IO.Ref Nat) : MetaM (Option String) := do
  if a == b then return none
  if (a.isApp || a.isConst || a.isFVar) && (b.isApp || b.isConst || b.isFVar) &&
      (a.getAppFn != b.getAppFn || a.getAppNumArgs != b.getAppNumArgs) then
    if ← withReducible (isDefEq a b) then
      cnt.modify (· + 1); logInfo m!"reducible-defeq at {path}: {a}  vs  {b}"; return none
  match a, b with
  | .app f1 x1, .app f2 x2 =>
    if let some d ← firstDiff f1 f2 (path ++ ".f") cnt then return some d
    firstDiff x1 x2 (path ++ ".a") cnt
  | .lam n t1 b1 bi, .lam _ t2 b2 _ =>
    if let some d ← firstDiff t1 t2 (path ++ ".ty") cnt then return some d
    withLocalDecl n bi t1 fun x => firstDiff (b1.instantiate1 x) (b2.instantiate1 x) (path ++ ".b") cnt
  | .letE n1 t1 v1 b1 _, .letE n2 t2 v2 b2 _ =>
    if let some d ← firstDiff t1 t2 (path ++ s!".letty({n1})") cnt then return some d
    if let some d ← firstDiff v1 v2 (path ++ s!".let({n1}/{n2})") cnt then return some d
    withLetDecl n1 t1 v1 fun x => firstDiff (b1.instantiate1 x) (b2.instantiate1 x) (path ++ ".in") cnt
  | .mdata _ x, y => firstDiff x y path cnt
  | x, .mdata _ y => firstDiff x y path cnt
  | _, _ =>
    if ← withReducible (isDefEq a b) then cnt.modify (· + 1); return none
    return some s!"{path}: {← ppExpr a}  vs  {← ppExpr b}"

open Lean Elab Command Meta in
elab "#diff " a:ident b:ident : command => liftTermElabM do
  let some (.defnInfo x) := (← getEnv).find? (← realizeGlobalConstNoOverloadWithInfo a) | throwError "no"
  let some (.defnInfo y) := (← getEnv).find? (← realizeGlobalConstNoOverloadWithInfo b) | throwError "no"
  let cnt ← IO.mkRef 0
  let d ← firstDiff x.value y.value "" cnt
  logInfo m!"{a} vs {b}: syntactically equal: {x.value == y.value}; equal up to reducible-defeq leaves ({← cnt.get} such): {d.isNone} {d}"

#diff RSMMain.rootCodec.dec RSMMain.rootDecHand
#diff RSMMain.rootCodec.enc RSMMain.rootEncHand
#diff RSMMain.leavesK RSMMain.leavesKHand
