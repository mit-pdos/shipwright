import Lib4.Pbft3.RSMMain
import Framework.GenCodec
import Framework.GenCached

namespace RSMMain

attribute [cached_side] slotPre logPre smp_inert keepSlot_ok dropSlot_ok logStill_ok

set_option maxHeartbeats 1000000 in
derive_cached leavesKG from leaves
  hints [
    ebp := LogReaders.roundK,
    smx := QueryShare.foldNatPK ebp _ _
      (fun n => n.1.1.send.isNone && n.1.1.recv.isNone) ?_,
    sme := ProgramBuilder.Edge.mk
      (SlotMultiviewImplementation.pp0 ebp.leaf.pp0) Function_.identity
      SlotMultiviewImplementation.context SlotMultiviewImplementation.interfaceRaw,
    smp := lazy,
    lx := QueryShare.foldNatTK smp _ _ (fun n => n.knode.size == 0) ?_ ?_
      (keepSlot (Env := Env)) ?_ (dropSlot (Env := Env)) ?_,
    lp := QueryShare.withStill (QueryShare.fold1NoQLazyK lx
      (ProgramBuilder.Edge.mk (LogImplementation.pp0 smp.leaf.pp0)
        Function_.identity LogImplementation.context
        LogImplementation.interfaceRaw)
      (fun _ evt ctx => LogImplementation.contextOf evt ctx) (fun _ _ _ _ => rfl))
      (logStill (Env := Env)) ?_,
    epp := QueryShare.fold1NoQLazyNatK
      ⟨EpochMultiviewImplementation.pp0 evp.pp0, EpochMultiviewImplementation.pp,
        evp⟩ epx ?_ epe EpochMultiviewImplementation.contextIter
      (fun _ ctx => EpochMultiviewImplementation.contextKeys ctx)
      (fun _ evt _ ctx => EpochMultiviewImplementation.contextOf_split evt ctx),
    corep := lazy
  ]
  returning (lmce, xcp, lp, epx, epp)

example {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    leavesKG (Env := Env) (LazySig := LazySig) A init0 = leavesK A init0 := rfl

end RSMMain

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

#diff RSMMain.leavesKG RSMMain.leavesK
