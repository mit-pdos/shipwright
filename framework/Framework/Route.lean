import Lean
import Framework.Fuse
import Framework.Memo

open Lean Meta Elab Command Term

namespace Route

syntax (name := deriveRoute) "derive_route " ident (ppSpace bracketedBinder)* " : " term
  " using " "[" Lean.Parser.Tactic.simpLemma,* "]" (&" zeta" " [" ident,* "]")?
  (&" share" " [" ident,* "]")? (&" refold" " [" ident,* "]")? (&" absent" " [" term,* "]")?
  (&" readset" " [" ident,* "]")? (&" lazy" " [" ident,* "]")? (&" minimal")? (&" inline")? : command

partial def isCheap (env : Environment) (extra : Array Name) : Expr → Bool
  | .fvar _ | .bvar _ | .const .. | .lit _ | .sort _ | .forallE .. => true
  | .mdata _ b => isCheap env extra b
  | .proj _ _ b => isCheap env extra b
  | e@(.app ..) =>
    match e.getAppFn with
    | .const c _ =>
      isTypeFormer c ||
      ((env.isConstructor c || extra.contains c ||
          (match env.getProjectionFnInfo? c with
           | some i => e.getAppNumArgs == i.numParams + 1
           | none => false)) &&
        e.getAppArgs.all (isCheap env extra))
    | _ => false
  | _ => false
where
  isTypeFormer (c : Name) : Bool :=
    match env.find? c with
    | some ci => resultIsSort ci.type
    | none => false
  resultIsSort : Expr → Bool
    | .forallE _ _ b _ => resultIsSort b
    | .sort _ => true
    | _ => false

partial def eraseMemo (e : Expr) : Expr :=
  e.replace fun s =>
    if s.isAppOfArity ``Memo.cachedP 5 then some (eraseMemo (s.getArg! 2))
    else if s.isAppOfArity ``Memo.cached 3 then some (eraseMemo (s.getArg! 2))
    else none

partial def openStaged (e : Expr) (args : Array Expr) : Option Expr :=
  match e with
  | .letE _ _ v b _ => openStaged (b.instantiate1 v) args
  | .mdata _ b => openStaged b args
  | e => if e.isAppOfArity ``Memo.Staged.mk 2 then some ((e.getArg! 1).beta args) else none

def structLike (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.inductInfo i) => i.ctors.length == 1 && i.numIndices == 0 && !i.isRec
  | _ => false

partial def reshare (shared : Array Name) : Expr → Expr
  | .letE n t v b nd =>
    let v := reshare shared v
    let b := reshare shared b
    let isSh := match v.getAppFn with
      | .const c _ => shared.contains c
      | _ => false
    if isSh then
      let v1 := v.liftLooseBVars 0 1
      .letE n t v (b.replace fun s => if s == v1 then some (.bvar 0) else none) nd
    else .letE n t v b nd
  | .app f a => .app (reshare shared f) (reshare shared a)
  | .lam n t b bi => .lam n t (reshare shared b) bi
  | .mdata d b => .mdata d (reshare shared b)
  | .proj s i b => .proj s i (reshare shared b)
  | e => e

def fieldRead? (env : Environment) (e : Expr) : Option (Name × Nat × Expr × Array Expr) :=
  match e with
  | .proj s i b => some (s, i, b, #[])
  | _ =>
    match e.getAppFn with
    | .const c _ =>
      match env.getProjectionFnInfo? c with
      | some info =>
        if e.getAppNumArgs ≥ info.numParams + 1 then
          match env.find? info.ctorName with
          | some (.ctorInfo ci) =>
            some (ci.induct, info.i, e.getArg! info.numParams,
              e.getAppArgs.extract (info.numParams + 1) e.getAppNumArgs)
          | _ => none
        else none
      | none => none
    | _ => none

partial def tidy (env : Environment) (extra : Array Name) (shared : Array Name := #[])
    (e : Expr) (lazyNames : Array Name := #[]) : Expr :=
  go e []
where
  go (e : Expr) (vals : List (Option Expr)) : Expr :=
    match e with
    | .letE n t v b nd =>
      if !b.hasLooseBVar 0 then go (b.lowerLooseBVars 1 1) vals else
      let v := go v vals
      if isCheap env extra v || lazyNames.contains n then go (b.instantiate1 v) vals
      else if isShared v then
        let b' := (b.liftLooseBVars 1 1).instantiate1 (v.liftLooseBVars 0 1)
        .letE n t v (go b' (none :: vals)) nd
      else
        let cv := if isCtorApp v then some v else none
        .letE n t v (go b (cv :: vals)) nd
    | .lam n t b bi =>
      let b' := go b (none :: vals)
      match b' with
      | .app f (.bvar 0) => if f.hasLooseBVar 0 then .lam n t b' bi else f.lowerLooseBVars 1 1
      | _ => .lam n t b' bi
    | .mdata d b => .mdata d (go b vals)
    | _ =>
      match fieldRead? env e with
      | some (sn, i, .letE n t v b nd, rest) =>
        let b' := mkAppN (.proj sn i b) (rest.map (·.liftLooseBVars 0 1))
        go (.letE n t v b' nd) vals
      | some (_, i, .bvar k, rest) =>
        match vals[k]? with
        | some (some v) =>
          let nps := ctorParams v
          let fld := (v.getArg! (nps + i)).liftLooseBVars 0 (k + 1)
          go (mkAppN fld rest) vals
        | _ => goApp e vals
      | _ => goApp e vals
  goApp (e : Expr) (vals : List (Option Expr)) : Expr :=
    match e with
    | .app .. =>
      let f := go e.getAppFn vals
      let as := e.getAppArgs.map (go · vals)
      let e' := mkAppN f as
      (structEta e').getD e'
    | .proj s i b => .proj s i (go b vals)
    | e => e
  isShared (v : Expr) : Bool :=
    match v.getAppFn with
    | .const c _ => shared.contains c
    | _ => false
  isCtorApp (v : Expr) : Bool :=
    match v.getAppFn with
    | .const c _ =>
      match env.find? c with
      | some (.ctorInfo ci) => v.getAppNumArgs == ci.numParams + ci.numFields &&
          structLike env ci.induct
      | _ => false
    | _ => false
  ctorParams (v : Expr) : Nat :=
    match v.getAppFn with
    | .const c _ => match env.find? c with
      | some (.ctorInfo ci) => ci.numParams
      | _ => 0
    | _ => 0
  structEta (e : Expr) : Option Expr := do
    let .const c _ := e.getAppFn | none
    let some (.ctorInfo ci) := env.find? c | none
    unless structLike env ci.induct && ci.numFields > 0 &&
      e.getAppNumArgs == ci.numParams + ci.numFields do none
    let mut src : Option Expr := none
    for j in [0:ci.numFields] do
      let a := e.getArg! (ci.numParams + j)
      let some (sn, i, b, rest) := fieldRead? env a | none
      unless sn == ci.induct && i == j && rest.isEmpty do none
      match src with
      | none => src := some b
      | some b0 => unless b0 == b do none
    src

def fvarClosure (es : Array Expr) : MetaM (Array Expr) := do
  let mut todo : Array FVarId := #[]
  for e in es do
    todo := todo ++ (collectFVars {} (← instantiateMVars e)).fvarIds
  let mut seen : FVarIdSet := {}
  while !todo.isEmpty do
    let f := todo.back!
    todo := todo.pop
    if seen.contains f then continue
    seen := seen.insert f
    let d ← f.getDecl
    todo := todo ++ (collectFVars {} (← instantiateMVars d.type)).fvarIds
    if let some v := d.value? then
      todo := todo ++ (collectFVars {} (← instantiateMVars v)).fvarIds
  let lctx ← getLCtx
  let ds := lctx.foldl (init := #[]) fun acc d =>
    if seen.contains d.fvarId then acc.push d.toExpr else acc
  return ds

partial def pathOf? (env : Environment) (roots : Array FVarId) (e : Expr) :
    Option (FVarId × Array (Name × Nat)) :=
  match e with
  | .fvar f => if roots.contains f then some (f, #[]) else none
  | .mdata _ b => pathOf? env roots b
  | _ =>
    match fieldRead? env e with
    | some (sn, i, b, rest) =>
      if !rest.isEmpty then none else
      if e.hasLooseBVars then none else
      (pathOf? env roots b).map fun (r, p) => (r, p.push (sn, i))
    | none => none

partial def readPaths (env : Environment) (roots : Array FVarId) (e : Expr)
    (acc : Array (FVarId × Array (Name × Nat) × Expr)) :
    Array (FVarId × Array (Name × Nat) × Expr) :=
  if !e.hasFVar then acc else
  match pathOf? env roots e with
  | some (r, p) => acc.push (r, p, e)
  | none =>
    match e with
    | .app .. =>
      let f := e.getAppFn
      let as := e.getAppArgs
      let nPre := match f with
        | .const c _ => match env.getProjectionFnInfo? c with
          | some info => if as.size > info.numParams + 1 then info.numParams + 1 else 0
          | none => 0
        | _ => 0
      if nPre > 0 then
        let acc := readPaths env roots (mkAppN f (as.extract 0 nPre)) acc
        (as.extract nPre as.size).foldl (fun a x => readPaths env roots x a) acc
      else
        let acc := readPaths env roots f acc
        as.foldl (fun a x => readPaths env roots x a) acc
    | .lam _ t b _ | .forallE _ t b _ => readPaths env roots b (readPaths env roots t acc)
    | .letE _ t v b _ => readPaths env roots b (readPaths env roots v (readPaths env roots t acc))
    | .mdata _ b => readPaths env roots b acc
    | .proj _ _ b => readPaths env roots b acc
    | _ => acc

def fieldNames (env : Environment) (sn : Name) : Array Name :=
  getStructureFields env sn

def withReadSet {α : Type} (roots : Array FVarId) (body : Expr)
    (k : Expr → Array Expr → Array Expr → Array Nat → MessageData → TermElabM α) :
    TermElabM α := do
  if roots.isEmpty then return ← k body #[] #[] #[] m!""
  let env ← getEnv
  let occ := readPaths env roots body #[]
  let mut kept : Array (FVarId × Array (Name × Nat) × Expr) := #[]
  for r in roots do
    let mine := occ.filter (·.1 == r)
    if mine.any (·.2.1.isEmpty) then continue
    let isPre := fun (p q : Array (Name × Nat)) => p.size < q.size && q.extract 0 p.size == p
    for o in mine do
      if mine.any (fun o' => isPre o'.2.1 o.2.1) then continue
      if kept.any (fun o' => o'.1 == r && o'.2.1 == o.2.1) then continue
      kept := kept.push o
  let key := fun (o : FVarId × Array (Name × Nat) × Expr) =>
    ((roots.findIdx? (· == o.1)).getD 0, o.2.1.map (·.2))
  let lt := fun (a b : Nat × Array Nat) =>
    a.1 < b.1 || (a.1 == b.1 && (a.2.toList < b.2.toList))
  kept := kept.qsort fun a b => lt (key a) (key b)
  let mut msgs : Array MessageData := #[]
  for r in roots do
    let rn ← r.getUserName
    let mine := kept.filter (·.1 == r)
    if mine.isEmpty then
      msgs := msgs.push m!"\n  {rn} (whole)"
      continue
    for o in mine do
      let names := o.2.1.toList.map fun (sn, i) => ((fieldNames env sn)[i]?.getD `x).toString
      msgs := msgs.push m!"\n  {rn}.{".".intercalate names}"
    let prefixes := mine.foldl (init := (#[] : Array (Array (Name × Nat)))) fun acc o =>
      (Array.range o.2.1.size).foldl (init := acc) fun a n =>
        let p := o.2.1.extract 0 n
        if a.contains p then a else a.push p
    for p in prefixes do
      let some (sn, _) := (mine.find? fun o => o.2.1.size > p.size && o.2.1.extract 0 p.size == p).bind
          (fun o => o.2.1[p.size]?) | continue
      let read := mine.filterMap fun o =>
        if o.2.1.size > p.size && o.2.1.extract 0 p.size == p then (o.2.1[p.size]?.map (·.2)) else none
      let fs := fieldNames env sn
      let unread := (Array.range fs.size).filter (!read.contains ·) |>.map (fs[·]!)
      unless unread.isEmpty do
        let names := p.toList.map fun (sn', i) => ((fieldNames env sn')[i]?.getD `x).toString
        let loc := if names.isEmpty then m!"{rn}" else m!"{rn}.{".".intercalate names}"
        msgs := msgs.push m!"\n  {loc}: unread {unread.toList}"
  let rsMsg := m!"; reads" ++ MessageData.joinSep msgs.toList m!""
  let rec go (i : Nat) (vars : Array Expr) : TermElabM α := do
    if h : i < kept.size then
      let (r, p, e) := kept[i]
      let rn ← r.getUserName
      let names := p.toList.map fun (sn, j) => ((fieldNames env sn)[j]?.getD `f).toString
      let n := Name.mkSimple (rn.toString ++ "_" ++ "_".intercalate names)
      withLocalDeclD n (← inferType e) fun v => go (i + 1) (vars.push v)
    else
      let body' := body.replace fun s =>
        match pathOf? env roots s with
        | some (r, p) =>
          match kept.findIdx? (fun o => o.1 == r && o.2.1 == p) with
          | some j => some vars[j]!
          | none => none
        | none => none
      let owner := kept.map fun o => (roots.findIdx? (· == o.1)).getD 0
      k body' vars (kept.map (·.2.2)) owner rsMsg
  go 0 #[]

@[command_elab deriveRoute] def elabDeriveRoute : CommandElab := fun stx => do
  match stx with
  | `(derive_route $new:ident $bs:bracketedBinder* : $t:term using [$ls,*]
      $[zeta [$zs,*]]? $[share [$shs,*]]? $[refold [$rfs,*]]? $[absent [$abs,*]]?
      $[readset [$rss,*]]? $[lazy [$lzs,*]]? $[minimal%$mnl]? $[inline%$inl]?) =>
    let newName := (← getCurrNamespace) ++ new.getId
    runTermElabM fun _ => do
    Term.elabBinders bs fun xs => do
      let t0 ← IO.monoMsNow
      let tE ← elabTerm t none
      synthesizeSyntheticMVarsNoPostponing
      let tE ← instantiateMVars tE
      let some head := tE.getAppFn.constName?
        | throwError "derive_route: the step is not an application of a definition"
      let ty ← inferType tE
      let hyps ← xs.filterM fun x => do isProp (← inferType x)
      let rest := xs.filter fun x => !hyps.contains x
      let extra ← match zs with
        | some zs => zs.getElems.mapM fun z => realizeGlobalConstNoOverloadWithInfo z
        | none => pure #[]
      let shared ← match shs with
        | some zs => zs.getElems.mapM fun z => realizeGlobalConstNoOverloadWithInfo z
        | none => pure #[]
      let lazyN : Array Name := match lzs with
        | some zs => zs.getElems.map (·.getId)
        | none => #[]
      let env ← getEnv
      let lhs0 ← if head == ``Memo.Staged.fn && tE.getAppNumArgs ≥ 2 then do
          let st := tE.getArg! 1
          let some sh := st.getAppFn.constName?
            | throwError "derive_route: the staged step is not an application of a definition"
          let st' ← deltaExpand st (· == sh)
          match openStaged st' (tE.getAppArgs.extract 2 tE.getAppNumArgs) with
          | some e => pure e
          | none => throwError "derive_route: {sh} is not a staged step (Memo.Staged.mk)"
        else deltaExpand tE (· == head)
      let lhsE := eraseMemo lhs0
      let pf0 ← if lhsE == lhs0 then mkEqRefl tE else do
        let gE ← mkFreshExprMVar (← mkEq lhs0 lhsE)
        let tacE ← `(tactic| ((try simp only [Memo.cachedP_eq, Memo.cached]) <;> rfl))
        let gs ← Tactic.run gE.mvarId! (Tactic.evalTactic tacE)
        unless gs.isEmpty do throwError "derive_route: could not erase the annotations"
        instantiateMVars gE
      let simpStx ← `(tactic| simp (config := { zeta := false, zetaHave := false, zetaUnused := false }) only [$ls,*])
      let dummy ← mkFreshExprMVar (mkConst ``True)
      let res ← IO.mkRef (lhsE, pf0, (0 : Nat))
      let _ ← Tactic.run dummy.mvarId! do
        let sc ← Tactic.mkSimpContext simpStx (eraseLocal := false)
        sc.dischargeWrapper.with fun disch? => do
          let (lhs1, pf1, _) ← res.get
          let mut lhs := lhs1
          let mut pf := pf1
          let mut rounds := 0
          for _ in [0:64] do
            let lz := tidy env extra shared lhs lazyN
            let (r, _) ← simp lz sc.ctx sc.simprocs disch?
            if r.expr == lz && lz == lhs then break
            if let some p := r.proof? then pf ← mkEqTrans pf p
            lhs := r.expr
            rounds := rounds + 1
          if let some rfs := rfs then
            let lz := tidy env extra shared lhs lazyN
            let rStx ← rfs.getElems.mapM fun r =>
              `(Lean.Parser.Tactic.simpLemma| ← $r:ident)
            let simpR ← `(tactic| simp (config := { zeta := false, zetaHave := false, zetaUnused := false }) only [$rStx,*])
            let scR ← Tactic.mkSimpContext simpR (eraseLocal := false)
            let (r, _) ← simp lz scR.ctx scR.simprocs none
            if let some p := r.proof? then pf ← mkEqTrans pf p
            lhs := r.expr
          res.set (reshare shared (tidy env extra shared lhs lazyN), pf, rounds)
        dummy.mvarId!.assign (mkConst ``True.intro)
      let (r, g, rounds) ← res.get
      let rV ← instantiateMVars r
      if rV.hasMVar then throwError "derive_route: the body has metavariables"
      let hypIds := hyps.map (·.fvarId!)
      if rV.hasAnyFVar (hypIds.contains ·) then
        let used := hyps.filter fun h => rV.containsFVar h.fvarId!
        throwError "derive_route: the specialized body still reads the hypotheses {used}: {rV}"
      if let some abs := abs then
        for a in abs.getElems do
          let aE ← elabTerm a none
          let isA := fun (s : Expr) => match aE.constName? with
            | some c => s.isConstOf c
            | none => s == aE
          let hit := fun (s : Expr) => isA s.getAppFn ||
            (match s.getAppFn with | .proj _ _ b => isA b | _ => false) ||
            s.getAppArgs.any isA
          if let some sub := rV.find? (fun s => s.isApp && hit s) then
            let msg ← withOptions (fun o => (o.set `pp.deepTerms false).set
                `pp.deepTerms.threshold (4 : Nat)) do
              addMessageContext m!"{sub}"
            let body ← withOptions (fun o => (o.set `pp.deepTerms false).set
                `pp.deepTerms.threshold (6 : Nat)) do
              addMessageContext m!"{rV}"
            throwError "derive_route: after {rounds} rounds, the body still mentions {aE} (a hint did not fire), at{indentD msg}\nin the body{indentD body}"
          else if (match aE.constName? with
              | some c => (rV.find? fun s => s.isConstOf c).isSome
              | none => aE.isFVar && rV.containsFVar aE.fvarId!) then
            throwError "derive_route: the body still mentions {aE} (a hint did not fire)"
      let t1 ← IO.monoMsNow
      let roots ← match rss with
        | some rs => rs.getElems.mapM fun r => do
            let e ← elabTerm r none
            unless e.isFVar do throwError "derive_route: readset {e} is not a binder"
            pure e.fvarId!
        | none => pure #[]
      withReadSet roots rV fun rV pathVars pathExprs owner rsMsg => do
      let params0 ← if mnl.isSome then fvarClosure (#[ty, rV] ++ roots.map mkFVar)
        else fvarClosure (#[tE, ty, rV] ++ rest)
      let params0 := params0.filter fun p => !pathVars.contains p
      let splice := fun (forVars : Bool) => params0.foldl (init := #[]) fun acc p =>
        match roots.findIdx? (· == p.fvarId!) with
        | some j =>
          let mine := (Array.range pathVars.size).filter fun k => owner[k]! == j
          if mine.isEmpty then acc.push p
          else acc ++ mine.map fun k => if forVars then pathVars[k]! else pathExprs[k]!
        | none => acc.push p
      let params := splice true
      let args := splice false
      let val ← instantiateMVars (← mkLambdaFVars params rV)
      let vTy ← instantiateMVars (← mkForallFVars params ty)
      if val.hasMVar || vTy.hasMVar then
        throwError "derive_route: metavariables in the definition: {vTy} :=\n{val}"
      let d : DefinitionVal := mkDefinitionValEx newName [] vTy val (.regular 0) .safe [newName]
      addDecl (.defnDecl d)
      if inl.isSome then setInlineAttribute newName
      compileDecl (.defnDecl d)
      let t2 ← IO.monoMsNow
      let pf ← instantiateMVars g
      let rhs := mkAppN (mkConst newName) args
      let thParams ← fvarClosure (#[tE, ty, pf, rhs] ++ xs)
      let eqTy ← instantiateMVars (← mkForallFVars thParams (← mkEq tE rhs))
      let eqPf ← instantiateMVars (← mkLambdaFVars thParams pf)
      if eqTy.hasMVar || eqPf.hasMVar then
        throwError "derive_route: metavariables in the equation: {eqTy}"
      let tv : TheoremVal := mkTheoremValEx (newName ++ `eq) [] eqTy eqPf [newName ++ `eq]
      addDecl (.thmDecl tv)
      let t3 ← IO.monoMsNow
      let (d0, s0) := Fuse.sizes tE
      let (d1, s1) := Fuse.sizes rV
      logInfo m!"derive_route {newName}: {params.size} parameters, {hyps.size} hypotheses, \
        {rounds} rounds; \
        body DAG {d1} / tree {s1} (step {d0} / {s0}); simp {t1 - t0} ms, \
        add + compile {t2 - t1} ms, equation {t3 - t2} ms{rsMsg}"
  | _ => throwUnsupportedSyntax

syntax (name := routeRef) "route% " ident : term
syntax (name := routeLeaf) "route_leaf% " ident (&" proof")? " (" term ")"
  (" by " tacticSeq)? : term

@[term_elab routeRef] def elabRouteRef : TermElab := fun _ _ =>
  throwError "route% is a leaf of a derive_dispatch skeleton"

@[term_elab routeLeaf] def elabRouteLeaf : TermElab := fun stx _ => do
  match stx with
  | `(route_leaf% $r:ident $[proof%$pr]? ($t) $[by $tac]?) =>
    let tE ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    let tE ← instantiateMVars tE
    let rN ← realizeGlobalConstNoOverloadWithInfo r
    let eqN := rN ++ `eq
    let ci ← getConstInfo eqN
    let (ms, _, concl) ← forallMetaTelescopeReducing ci.type
    let some (_, lhs, rhs) := concl.eq?
      | throwError "route_leaf%: {eqN} is not an equation"
    unless ← isDefEq lhs tE do
      throwError "route_leaf%: {eqN}'s step is not the dispatched one:{indentExpr lhs}"
    let lctx ← getLCtx
    for m in ms do
      if (← m.mvarId!.isAssigned) then continue
      let mty ← instantiateMVars (← inferType m)
      unless ← isProp mty do continue
      let mut done := false
      for d in lctx do
        if d.isImplementationDetail then continue
        if ← isProp d.type then
          let s ← saveState
          if ← isDefEq mty d.type then
            m.mvarId!.assign d.toExpr; done := true; break
          else restoreState s
      if done then continue
      if let some (_, a, b) := mty.eq? then
        let s ← saveState
        if ← isDefEq a b then
          m.mvarId!.assign (← mkEqRefl a); continue
        else restoreState s
      if let some tac := tac then
        let g ← mkFreshExprMVar (← instantiateMVars mty)
        let gs ← Tactic.run g.mvarId! (Tactic.evalTactic tac)
        unless gs.isEmpty do
          throwError "route_leaf%: {rN}: the tactic left goals for{indentExpr mty}"
        m.mvarId!.assign (← instantiateMVars g)
        continue
      throwError "route_leaf%: {rN}: cannot close the hypothesis{indentExpr mty}"
    for m in ms do
      unless (← m.mvarId!.isAssigned) do
        throwError "route_leaf%: {rN}: an argument is not determined: {← inferType m}"
    if pr.isSome then instantiateMVars (mkAppN (mkConst eqN (ci.levelParams.map fun _ => levelZero)) ms)
    else instantiateMVars rhs
  | _ => throwUnsupportedSyntax

syntax (name := deriveDispatch) "derive_dispatch " ident (ppSpace bracketedBinder)* " : " term
  " via " term (&" discharging" " (" tacticSeq ")")? (&" inline")? : command

def leafSkeleton (skel : Syntax) (t : Syntax) (proof : Bool) (tac : Option Syntax) :
    MacroM Syntax :=
  skel.replaceM fun s => do
    if s.getKind == ``routeRef then
      let r : Ident := ⟨s[1]⟩
      let t : Term := ⟨t⟩
      match proof, tac with
      | false, none => some <$> `(route_leaf% $r ($t))
      | true, none => some <$> `(route_leaf% $r proof ($t))
      | false, some tac => some <$> `(route_leaf% $r ($t) by $(⟨tac⟩))
      | true, some tac => some <$> `(route_leaf% $r proof ($t) by $(⟨tac⟩))
    else pure none

partial def reduceAlts (s : Syntax) : MacroM Syntax := do
  let s ← match s with
    | .node i k args => pure (Syntax.node i k (← args.mapM reduceAlts))
    | s => pure s
  if s.getKind == ``Lean.Parser.Term.matchAlt then
    let rhs : Term := ⟨s[3]⟩
    let rhs' ← `((by (try dsimp only); exact $rhs))
    return s.setArg 3 rhs'
  else return s

@[command_elab deriveDispatch] def elabDeriveDispatch : CommandElab := fun stx => do
  match stx with
  | `(derive_dispatch $new:ident $bs:bracketedBinder* : $t:term via $skel:term
      $[discharging ($tac)]? $[inline%$inl]?) =>
    let newName := (← getCurrNamespace) ++ new.getId
    let skelD ← liftMacroM <| leafSkeleton skel t false (tac.map (·.raw))
    let skelP ← liftMacroM <| do
      reduceAlts (← leafSkeleton skel t true (tac.map (·.raw)))
    runTermElabM fun _ => do
    Term.elabBinders bs fun xs => do
      let t0 ← IO.monoMsNow
      let tE ← elabTerm t none
      synthesizeSyntheticMVarsNoPostponing
      let tE ← instantiateMVars tE
      let ty ← inferType tE
      let hyps ← xs.filterM fun x => do isProp (← inferType x)
      let rest := xs.filter fun x => !hyps.contains x
      let body ← withDeclName newName do
        let b ← elabTermEnsuringType skelD ty
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars b
      if body.hasMVar then throwError "derive_dispatch: the body has metavariables"
      let hypIds := hyps.map (·.fvarId!)
      if body.hasAnyFVar (hypIds.contains ·) then
        throwError "derive_dispatch: the body reads a hypothesis"
      let params ← fvarClosure (#[ty, body] ++ rest)
      let val ← instantiateMVars (← mkLambdaFVars params body)
      let vTy ← instantiateMVars (← mkForallFVars params ty)
      let d : DefinitionVal := mkDefinitionValEx newName [] vTy val (.regular 0) .safe [newName]
      addDecl (.defnDecl d)
      if inl.isSome then setInlineAttribute newName
      compileDecl (.defnDecl d)
      let t1 ← IO.monoMsNow
      let pf ← withDeclName (newName ++ `eq) do
        let p ← elabTermEnsuringType skelP (← mkEq tE body)
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars p
      if pf.hasMVar then throwError "derive_dispatch: the equation's proof has metavariables"
      let thParams ← fvarClosure (#[tE, ty, pf] ++ xs)
      let rhs := mkAppN (mkConst newName) params
      let eqTy ← instantiateMVars (← mkForallFVars thParams (← mkEq tE rhs))
      let eqPf ← instantiateMVars (← mkLambdaFVars thParams pf)
      let tv : TheoremVal := mkTheoremValEx (newName ++ `eq) [] eqTy eqPf [newName ++ `eq]
      addDecl (.thmDecl tv)
      let t2 ← IO.monoMsNow
      logInfo m!"derive_dispatch {newName}: {params.size} parameters, {hyps.size} hypotheses; \
        definition {t1 - t0} ms, equation {t2 - t1} ms"
  | _ => throwUnsupportedSyntax

end Route
