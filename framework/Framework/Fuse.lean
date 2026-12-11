import Framework.NoPanic
import Lean

open Lean Meta Elab Command

namespace Fuse

partial def sizes (e : Expr) : Nat × Nat := Id.run do
  let rec go (e : Expr) (m : Std.HashMap UInt64 Nat) (seen : Std.HashSet USize) :
      Nat × Std.HashMap UInt64 Nat × Std.HashSet USize :=
    let p := unsafe ptrAddrUnsafe e
    let key : UInt64 := (p.toUInt64 <<< 1)
    match m.get? key with
    | some t => (t, m, seen)
    | none =>
      let seen := seen.insert p
      let (t, m, seen) := match e with
        | .app f a =>
          let (t1, m, seen) := go f m seen
          let (t2, m, seen) := go a m seen
          (1 + t1 + t2, m, seen)
        | .lam _ d b _ | .forallE _ d b _ =>
          let (t1, m, seen) := go d m seen
          let (t2, m, seen) := go b m seen
          (1 + t1 + t2, m, seen)
        | .letE _ t v b _ =>
          let (t1, m, seen) := go t m seen
          let (t2, m, seen) := go v m seen
          let (t3, m, seen) := go b m seen
          (1 + t1 + t2 + t3, m, seen)
        | .mdata _ b => let (t1, m, seen) := go b m seen; (1 + t1, m, seen)
        | .proj _ _ b => let (t1, m, seen) := go b m seen; (1 + t1, m, seen)
        | _ => (1, m, seen)
      (t, m.insert key t, seen)
  let (t, _, seen) := go e {} {}
  return (seen.size, t)

def ctorApp? (e : Expr) : MetaM (Option (ConstructorVal × Array Expr)) := do
  match e.getAppFn with
  | .const c _ =>
    match (← getEnv).find? c with
    | some (.ctorInfo cv) =>
      let args := e.getAppArgs
      if args.size == cv.numParams + cv.numFields then return some (cv, args) else return none
    | _ => return none
  | _ => return none

partial def countBVar (e : Expr) (i : Nat) : Nat :=
  if e.looseBVarRange ≤ i then 0 else
  match e with
  | .bvar j => if j == i then 1 else 0
  | .app f a => countBVar f i + countBVar a i
  | .lam _ d b _ | .forallE _ d b _ => countBVar d i + countBVar b (i + 1)
  | .letE _ t v b _ => countBVar t i + countBVar v i + countBVar b (i + 1)
  | .mdata _ b | .proj _ _ b => countBVar b i
  | _ => 0

partial def valueish (e : Expr) : MetaM Bool := do
  match e with
  | .fvar _ | .const .. | .lit _ | .sort _ | .lam .. | .forallE .. | .bvar _ => return true
  | .mdata _ b => valueish b
  | .app .. =>
    match e.getAppFn with
    | .const c _ =>
      let env ← getEnv
      let args := e.getAppArgs
      let ok ← match env.find? c with
        | some (.ctorInfo _) => pure true
        | some (.inductInfo _) => pure true
        | some info =>
          pure (args.size < (getArity info.type))
        | none => pure false
      if !ok then return false
      args.allM valueish
    | _ => return false
  | _ => return false
where
  getArity : Expr → Nat
    | .forallE _ _ b _ => 1 + getArity b
    | _ => 0

def floatCtor? (a : Expr) (body : Expr) : MetaM (Option Expr) := do
  let some (cv, args) ← ctorApp? a | return none
  let mut idxs : Array Nat := #[]
  for i in [cv.numParams:args.size] do
    if !(← valueish args[i]!) then idxs := idxs.push i
  if idxs.isEmpty then return none
  let m := idxs.size
  let mut newArgs := args.map (·.liftLooseBVars 0 m)
  for k in [0:m] do
    newArgs := newArgs.set! idxs[k]! (.bvar (m - 1 - k))
  let ctorE := mkAppN a.getAppFn newArgs
  let mut inner := (body.liftLooseBVars 1 m).instantiate1 ctorE
  for k' in [0:m] do
    let k := m - 1 - k'
    let v := args[idxs[k]!]!
    let ty ← inferType v
    inner := .letE (Name.mkSimple s!"fld{k}") ty (v.liftLooseBVars 0 k) inner false
  return some inner

partial def betaShare (share : Bool) (f : Expr) (args : List Expr) : MetaM Expr := do
  match f, args with
  | .lam n d b bi, a :: rest =>
    if !share then return betaShare' (b.instantiate1 a) rest
    if countBVar b 0 ≤ 1 || (← valueish a) then
      betaShare share (b.instantiate1 a) rest
    else
      let inner ← betaShare share b (rest.map (·.liftLooseBVars 0 1))
      if let some r ← floatCtor? a inner then return r
      return .letE n d a inner false
  | .mdata _ f, args => betaShare share f args
  | f, args => return mkAppN f args.toArray
  where betaShare' (f : Expr) (rest : List Expr) : Expr := (mkAppN f rest.toArray).headBeta

partial def ctorAppV? (e : Expr) : MetaM (Option (ConstructorVal × Array Expr)) := do
  if let some r ← ctorApp? e then return some r
  if let .fvar fv := e then
    if let some d ← fv.findDecl? then
      if let some v := d.value? then return ← ctorAppV? v
  return none

def l1Pass (unfold : NameSet) (e : Expr) (share : Bool := true) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let e ← if e.getAppFn.isLambda then betaShare share e.getAppFn e.getAppArgs.toList
      else pure e
    match e with
    | .mdata _ b => return .visit b
    | .letE _ _ v b _ =>
      if !share || countBVar b 0 ≤ 1 || (← valueish v) then return .visit (b.instantiate1 v)
      if let some r ← floatCtor? v b then return .visit r
      return .done e
    | .proj _ i s =>
      if let some (cv, args) ← ctorAppV? s then
        let fld := args[cv.numParams + i]!
        if !share || s.isApp || (← valueish fld) then return .visit fld
      return .done e
    | _ =>
      match e.getAppFn with
      | .const c lvls =>
        let args := e.getAppArgs
        if let some info ← getProjectionFnInfo? c then
          if !info.fromClass && args.size > info.numParams then
            let s := args[info.numParams]!
            if let some (cv, cargs) ← ctorAppV? s then
              let fld := cargs[cv.numParams + info.i]!
              if !share || s.isApp || (← valueish fld) then
                return .visit (← betaShare share fld (args.extract (info.numParams + 1) args.size).toList)
        if unfold.contains c then
          if let some (.defnInfo dv) := (← getEnv).find? c then
            let v := dv.value.instantiateLevelParams dv.levelParams lvls
            return .visit (← betaShare share v args.toList)
        return .done e
      | _ => return .done e)

def l1 (unfold : NameSet) (e : Expr) (share : Bool := true) (maxIter : Nat := 40) :
    MetaM (Expr × Nat) := do
  let mut e := e
  for i in [0:maxIter] do
    let e' ← l1Pass unfold e share
    if e' == e then return (e, i + 1)
    e := e'
  return (e, maxIter)

structure CseStats where
  merged : Array (Nat × Nat × String) := #[]

partial def countCands (xs : Array Expr) (e : Expr) (acc : Std.HashMap Expr Nat) :
    Std.HashMap Expr Nat :=
  let acc := match e with
    | .app .. | .proj .. =>
      if e.hasLooseBVars then acc
      else if xs.isEmpty || xs.any (fun x => e.containsFVar x.fvarId!) then
        acc.insert e (acc.getD e 0 + 1)
      else acc
    | _ => acc
  match e with
  | .app f a => countCands xs a (countCands xs f acc)
  | .lam _ d b _ | .forallE _ d b _ => countCands xs b (countCands xs d acc)
  | .letE _ t v b _ => countCands xs b (countCands xs v (countCands xs t acc))
  | .mdata _ b | .proj _ _ b => countCands xs b acc
  | _ => acc

def isValueTerm (t : Expr) : MetaM Bool := do
  try
    let ty ← inferType t
    if (← isProp ty) then return false
    if ty.isSort then return false
    if (← whnfD ty).isSort then return false
    if (← isClass? ty).isSome then return false
    return true
  catch _ => return false

def headName (t : Expr) : String :=
  match t.getAppFn with
  | .const c _ => c.toString
  | .fvar _ => "<fvar app>"
  | .proj s i _ => s!"<proj {s}.{i}>"
  | _ => "<other>"

partial def cseScope (xs : Array Expr) (body : Expr) (minSize maxLets : Nat)
    (st : IO.Ref CseStats) : MetaM Expr := do
  let counts := countCands xs body {}
  let mut best : Option (Expr × Nat × Nat) := none
  if maxLets > 0 then
    for (t, n) in counts.toList do
      if n ≥ 2 then
        let sz := (sizes t).2
        if sz ≥ minSize then
          if best.all (fun b => sz > b.2.2) then
            if ← isValueTerm t then best := some (t, n, sz)
  match best with
  | none => descend body
  | some (t, n, sz) =>
    st.modify fun s => { s with merged := s.merged.push (n, sz, headName t) }
    let ty ← inferType t
    let tv ← descend t
    withLetDecl (← mkFreshUserName `cse) ty tv fun fv => do
      let body' := body.replace fun s => if s == t then some fv else none
      let r ← cseScope (if xs.isEmpty then xs else xs.push fv) body' minSize (maxLets - 1) st
      mkLetFVars #[fv] r
where
  descend (body : Expr) : MetaM Expr :=
    Meta.transform body (pre := fun e => do
      match e with
      | .lam .. =>
        let e' ← lambdaTelescope e fun ys b => do
          let b' ← cseScope ys b minSize maxLets st
          mkLambdaFVars ys b'
        return .done e'
      | _ => return .continue)

def fmtMs (t0 t1 : Nat) : String := s!"{t1 - t0} ms"

syntax (name := deriveFused) "derive_fused " ident " from " ident
  " unfolding " "[" ident,* "]" (" naive")? (" cse")? : command

@[command_elab deriveFused] def elabDeriveFused : CommandElab := fun stx => do
  match stx with
  | `(derive_fused $new:ident from $src:ident unfolding [$cs,*] $[naive%$nv]? $[cse%$c]?) =>
    let doCse := c.isSome
    let share := nv.isNone
    let srcName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
    let newName := (← getCurrNamespace) ++ new.getId
    let mut unfold : NameSet := {}
    for ci in cs.getElems do
      unfold := unfold.insert (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo ci)
    liftTermElabM do
      let some (.defnInfo dv) := (← getEnv).find? srcName
        | throwError "{srcName} is not a definition"
      let t0 ← IO.monoMsNow
      let (v1, iters) ← Fuse.l1 unfold dv.value share
      let t1 ← IO.monoMsNow
      let (d0, s0) := sizes dv.value
      let (d1, s1) := sizes v1
      logInfo m!"fuse {srcName}: source DAG {d0} / tree {s0}; L1 ({iters} passes, {fmtMs t0 t1}): DAG {d1} / tree {s1}"
      let st ← IO.mkRef ({} : CseStats)
      let v2 ← if doCse then
          lambdaTelescope v1 fun xs b => do
            let b' ← cseScope #[] b 12 400 st
            mkLambdaFVars xs b'
        else pure v1
      let v2 ← instantiateMVars v2
      let t2 ← IO.monoMsNow
      if doCse then
        let (d2, s2) := sizes v2
        let m := (← st.get).merged
        logInfo m!"L2 ({fmtMs t1 t2}): DAG {d2} / tree {s2}; {m.size} lets"
        let mut byHead : Std.HashMap String (Nat × Nat) := {}
        for (n, sz, h) in m do
          let (a, b) := byHead.getD h (0, 0)
          byHead := byHead.insert h (a + 1, b + (n - 1) * sz)
        let rows := byHead.toArray.qsort (fun a b => a.2.2 > b.2.2)
        let lines := rows.toList.take 40 |>.map fun (h, (k, saved)) => s!"  {k} lets, tree nodes saved {saved}: {h}"
        let txt := String.intercalate "\n" lines
        logInfo m!"L2 shared, by head:\n{txt}"
      let dval : DefinitionVal := { name := newName, levelParams := dv.levelParams, type := dv.type, value := v2, hints := ReducibilityHints.regular 0, safety := DefinitionSafety.safe }
      let decl := Declaration.defnDecl dval
      let t3 ← IO.monoMsNow
      addDecl decl
      let t4 ← IO.monoMsNow
      compileDecl decl
      let t5 ← IO.monoMsNow
      let lvls := dv.levelParams.map Level.param
      let eqTy ← mkEq (mkConst srcName lvls) (mkConst newName lvls)
      let pf ← mkEqRefl (mkConst srcName lvls)
      let tval : TheoremVal := { name := newName ++ `eq, levelParams := dv.levelParams, type := eqTy, value := pf }
      let thm := Declaration.thmDecl tval
      addDecl thm
      let t6 ← IO.monoMsNow
      logInfo m!"addDecl {fmtMs t3 t4}, compile {fmtMs t4 t5}, kernel rfl ({newName ++ `eq}) {fmtMs t5 t6}"
  | _ => throwUnsupportedSyntax

end Fuse
