import Lean
import Framework.GenCodecAttr
import Framework.Linkaux.QueryShare
import Framework.Linkaux.QueryShareE
import Framework.Linkaux.QueryShareP

open Lean Meta Elab Term Command

namespace GenCached

def Reads {N E M C L Q K : Type} (c : QueryShare.Compiled N E M C L Q K)
    (r : K → Q) : Prop :=
  ∀ cd n i, r (c.q cd n i) = c.qOf (c.q cd n i)

theorem reads_self {N E M C L Q K : Type} (c : QueryShare.Compiled N E M C L Q K) :
    Reads c c.qOf := fun _ _ _ => rfl

theorem reads_fold2 {N1 N2 E M1 M2 C1 C2 L Q1 Q2 K1 K2' : Type}
    (a : QueryShare.Compiled N1 E M1 C1 L Q1 K1)
    (b : QueryShare.Compiled N2 E M2 C2 L Q2 K2') (ra : K1 → Q1) (rb : K2' → Q2)
    (ha : Reads a ra) (hb : Reads b rb) :
    Reads (QueryShare.fold2C a b)
      (fun k => { first := ra k.k1, second := rb k.k2 }) := by
  intro cd n i
  obtain ⟨c1, h1⟩ := QueryShare.fold2C_k1 a b cd n i
  obtain ⟨c2, h2⟩ := QueryShare.fold2C_k2 a b cd n i
  show JoinProgram2Sum.X2.mk (ra _) (rb _) = JoinProgram2Sum.X2.mk (a.qOf _) (b.qOf _)
  rw [h1, h2, ha, hb]

inductive Ent where
  | twin (k : Expr)
  | leaf (l : Expr) (lazy : Bool)
  deriving Inhabited

structure St where
  ents : Std.HashMap FVarId Ent := {}
  report : Array String := #[]
  twins : Nat := 0
  hinted : Array String := #[]
  srcs : Std.HashMap FVarId Expr := {}
  vals : Std.HashMap FVarId Expr := {}

abbrev M := StateRefT St TermElabM

def isLeafTy (t : Expr) : MetaM Bool := do
  let t ← whnfR t
  return t.isAppOf ``ProgramBuilder.Leaf

def twinOfImage? (e : Expr) : M (Option Expr) := do
  if e.isAppOf ``QueryShare.LeafK.leaf then
    if let .fvar fv := e.appArg! then
      if let some (.twin k) := (← get).ents.get? fv then return some k
  return none

def unfoldHead? (unfold : NameSet) (e : Expr) : MetaM (Option Expr) := do
  match e.getAppFn with
  | .const n lvls =>
    if unfold.contains n then
      if let some (.defnInfo dv) := (← getEnv).find? n then
        return some ((dv.value.instantiateLevelParams dv.levelParams lvls).beta e.getAppArgs)
    return none
  | _ => return none

def ctorFields (e : Expr) : MetaM (Array Expr) := do
  let e ← whnfR e
  match e.getAppFn with
  | .const c _ =>
    if let some (.ctorInfo cv) := (← getEnv).find? c then
      return e.getAppArgs.extract cv.numParams e.getAppArgs.size
    throwError "derive_cached: not a constructor application:{indentExpr e}"
  | _ => throwError "derive_cached: not a constructor application:{indentExpr e}"

partial def twinOf (unfold : NameSet) (e : Expr) : M Expr := do
  if let some k ← twinOfImage? e then return k
  if let .fvar fv := e then
    if let some (.leaf l lz) := (← get).ents.get? fv then
      return ← if lz then mkAppM ``QueryShare.ofLeafLazy #[l] else mkAppM ``QueryShare.ofLeaf #[l]
  if let some e' ← unfoldHead? unfold e then return ← twinOf unfold e'
  let e := e.headBeta
  modify fun s => { s with twins := s.twins + 1 }
  if e.isAppOfArity ``ProgramBuilder.fold1 11 then
    let f ← ctorFields e.appArg!
    let lk ← twinOf unfold f[0]!
    return ← mkAppM ``QueryShare.fold1K #[lk, f[1]!]
  if e.isAppOfArity ``ProgramBuilderSum2.fold2 13 then
    let f ← ctorFields e.appArg!
    let a ← twinOf unfold f[0]!
    let b ← twinOf unfold f[1]!
    return ← mkAppM ``QueryShare.fold2K #[a, b]
  if e.isAppOfArity ``ProgramBuilderSum3.fold3 18 then
    let f ← ctorFields e.appArg!
    return ← mkAppM ``QueryShare.fold3K #[f[0]!, f[1]!, f[2]!]
  if e.getAppFn.isConstOf ``ProgramBuilder.foldNat && e.getAppNumArgs == 11 then
    let f ← ctorFields e.appArg!
    let lk ← twinOf unfold f[2]!
    return ← mkAppM ``QueryShare.foldNatK #[lk, f[0]!, f[1]!]
  if e.isAppOfArity ``ZeroExtensionProgram.leaf 9 then
    let lk ← twinOf unfold e.appArg!
    let pub := e.getAppArgs[1]!
    return ← mkAppOptM ``QueryShare.zeroExtendK
      #[none, some pub, none, none, none, none, none, none, none, some lk]
  modify fun s => { s with twins := s.twins - 1 }
  unless ← isLeafTy (← inferType e) do
    throwError "derive_cached: not a tree:{indentExpr e}"
  mkAppM ``QueryShare.ofLeaf #[e]

def ctx0Of (edge : Expr) : MetaM (Option Expr) := do
  let c ← mkAppM ``ProgramBuilder.Edge.ctx #[edge]
  let ty ← inferType c
  forallTelescopeReducing ty fun xs _ => do
    if xs.size != 4 then return none
    let q := xs[2]!
    let mut b := (mkAppN c xs).headBeta
    for _ in [0:8] do
      b ← whnfCore b
      if !b.containsFVar q.fvarId! then
        return some (← mkLambdaFVars #[xs[0]!, xs[1]!, xs[3]!] b)
      match ← unfoldDefinition? b with
      | some b' => b := b'.headBeta
      | none =>
        match b.getAppFn with
        | .const n _ =>
          if (← getProjectionFnInfo? n).isNone then return none
          let b' ← whnfCore (← whnfD b)
          if b' == b then return none
          b := b'
        | _ => return none
    return none

def runTactic' (g : MVarId) (t : TSyntax `tactic) : TermElabM (List MVarId) := do
  let (gs, _) ← Lean.Elab.runTactic g t
  return gs

def discharge (g : MVarId) : TermElabM Bool := do
  let tacs : List (TSyntax `tactic) := [
    ← `(tactic| rfl), ← `(tactic| (intros; rfl)), ← `(tactic| decide)]
  for t in tacs do
    let s ← saveState
    try
      let gs ← runTactic' g t
      if gs.isEmpty then return true
      s.restore
    catch _ => s.restore
  for n in GenRegistry.cachedSides (← getEnv) do
    let s ← saveState
    try
      let gs ← g.apply (← mkConstWithFreshMVarLevels n)
      if gs.isEmpty then return true
      s.restore
    catch _ => s.restore
  let s ← saveState
  try
    let gs ← runTactic' g (← `(tactic| (intros; simp_all)))
    if gs.isEmpty then return true
    s.restore
  catch _ => s.restore
  return false

def hintTwin (_name : Name) (stx : Term) (v : Expr) : TermElabM (Except String Expr) := do
  let s ← saveState
  try
    let h ← Term.elabTerm stx none
    Term.synthesizeSyntheticMVars (postpone := .partial)
    let lk ← mkAppM ``QueryShare.LeafK.leaf #[h]
    unless ← isDefEq lk v do
      s.restore
      return .error s!"its leaf is not the source's tree"
    let h ← instantiateMVars h
    for g in (← getMVars h) do
      if ← g.isAssigned then continue
      let ty ← instantiateMVars (← g.getType)
      if ← isProp ty then
        unless ← discharge g do
          let txt := toString (← ppExpr ty)
          s.restore
          return .error s!"side condition not discharged: {txt}"
      else
        let txt := toString (← ppExpr ty)
        s.restore
        return .error s!"a data hole is not determined: {txt}"
    let h ← instantiateMVars h
    if h.hasMVar then
      s.restore
      return .error "holes left"
    return .ok h
  catch ex =>
    let txt := toString (← ex.toMessageData.toString)
    s.restore
    return .error txt

def valueHint (h : Term) (t v : Expr) : TermElabM (Except String Expr) := do
  let s ← saveState
  try
    let hv ← Term.elabTerm h (some t)
    Term.synthesizeSyntheticMVarsNoPostponing
    let hv ← instantiateMVars hv
    if (← isDefEq hv v) && !hv.hasMVar then return .ok (← instantiateMVars hv)
    s.restore
    return .error "not the source's value"
  catch ex =>
    let txt ← ex.toMessageData.toString
    s.restore
    return .error txt

structure Cfg where
  unfold : NameSet
  hintsOf : Std.HashMap Name Term

partial def walk {α : Type} [Inhabited α] (cfg : Cfg) (e es : Expr) (outs : Array Expr)
    (k : Array Expr → M α) : M α := do
  match e, es with
  | .letE n t v b nd, .letE _ _ vs bs _ =>
    let (v, vs) ← match ← unfoldHead? cfg.unfold v, ← unfoldHead? cfg.unfold vs with
      | some v', some vs' => pure (v'.headBeta, vs'.headBeta)
      | _, _ => pure (v, vs)
    if let (.letE n' t' v' b' nd', .letE _ _ vs' bs' _) := (v, vs) then
      return ← walk cfg (.letE n' t' v' (.letE n t b' (b.liftLooseBVars 1 1) nd) nd')
        (.letE n' t' vs' (.letE n t bs' (bs.liftLooseBVars 1 1) nd) nd') outs k
    let hint := cfg.hintsOf.get? n
    let isKw (s : String) : Bool := match hint with
      | some h => h.raw.isIdent && h.raw.getId == Name.mkSimple s
      | none => false
    let leafTy ← isLeafTy t
    let keep (lazy : Bool) : M α :=
      withLetDecl n t v fun x => do
        modify fun s => { s with ents := s.ents.insert x.fvarId! (.leaf x lazy) }
        walk cfg (b.instantiate1 x) (bs.instantiate1 vs) (outs.push x) k
    if !leafTy then
      let mut v' := v
      if let some h := hint then
        match ← valueHint h t v with
        | .ok hv =>
          v' := hv
          modify fun s => { s with hinted := s.hinted.push n.toString }
        | .error msg =>
          modify fun s => { s with report := s.report.push s!"{n}: hint not used ({msg}); kept" }
      return ← withLetDecl n t v' fun x =>
        walk cfg (b.instantiate1 x) (bs.instantiate1 vs) (outs.push x) k
    if isKw "plain" then return ← keep false
    let isComb (e : Expr) : Bool :=
      e.isAppOf ``ProgramBuilder.fold1 || e.isAppOf ``ProgramBuilderSum2.fold2 ||
      e.isAppOf ``ProgramBuilderSum3.fold3 || e.isAppOf ``ProgramBuilder.foldNat ||
      e.isAppOf ``ZeroExtensionProgram.leaf
    let comb := isComb v.headBeta || (← twinOfImage? v).isSome
    let mut kv : Option Expr := none
    if let some h := hint then
      if isKw "lazy" then
        if !comb then return ← keep true
        if v.isAppOfArity ``ProgramBuilder.fold1 11 then
          let f ← ctorFields v.appArg!
          kv ← some <$> mkAppM ``QueryShare.fold1LazyK #[← twinOf cfg.unfold f[0]!, f[1]!]
      else if isKw "noQ" || isKw "noQLazy" then
        if v.isAppOfArity ``ProgramBuilder.fold1 11 then
          let f ← ctorFields v.appArg!
          match ← ctx0Of f[1]! with
          | some c0 =>
            let lk ← twinOf cfg.unfold f[0]!
            let ctxF ← mkAppM ``ProgramBuilder.Edge.ctx #[f[1]!]
            let pf ← forallTelescopeReducing (← inferType ctxF) fun xs _ => do
              mkLambdaFVars xs (← mkEqRefl (mkAppN ctxF xs))
            let nm := if isKw "noQ" then ``QueryShare.fold1NoQK else ``QueryShare.fold1NoQLazyK
            try
              kv ← some <$> mkAppM nm #[lk, f[1]!, c0, pf]
            catch ex =>
              let txt ← ex.toMessageData.toString
              modify fun s => { s with report := s.report.push s!"{n}: noQ: {txt}" }
          | none =>
            modify fun s => { s with report := s.report.push s!"{n}: noQ: the edge's context reads the query; plain twin" }
      else
        match ← hintTwin n h v with
        | .ok x => kv := some x
        | .error msg =>
          modify fun s => { s with report := s.report.push s!"{n}: hint not used ({msg}); plain twin" }
      if kv.isSome then
        modify fun s => { s with hinted := s.hinted.push n.toString }
    if kv.isNone && !comb then return ← keep false
    let kv' ← match kv with | some x => pure x | none => twinOf cfg.unfold v
    let kt ← inferType kv'
    withLetDecl n kt kv' fun x => do
      modify fun s => { s with ents := s.ents.insert x.fvarId! (.twin x),
                               srcs := s.srcs.insert x.fvarId! vs,
                               vals := s.vals.insert x.fvarId! kv' }
      let img ← mkAppM ``QueryShare.LeafK.leaf #[x]
      walk cfg (b.instantiate1 img) (bs.instantiate1 vs) (outs.push x) k
  | _, _ => k outs

partial def readerOf (rh : Std.HashMap Name (Term × Term)) (e : Expr) :
    M (Expr × Expr) := do
  let dflt (e : Expr) : M (Expr × Expr) := do
    let c ← mkAppM ``QueryShare.LeafK.c #[e]
    return (← mkAppM ``QueryShare.Compiled.qOf #[c], ← mkAppM ``reads_self #[c])
  let structural (v : Expr) : M (Option (Expr × Expr)) := do
    let v := v.headBeta
    if v.isAppOfArity ``QueryShare.fold2K 16 then
      let a := v.getArg! 14
      let b := v.getArg! 15
      let (ra, pa) ← readerOf rh a
      let (rb, pb) ← readerOf rh b
      let ca ← mkAppM ``QueryShare.LeafK.c #[a]
      let cb ← mkAppM ``QueryShare.LeafK.c #[b]
      let pf ← mkAppM ``reads_fold2 #[ca, cb, ra, rb, pa, pb]
      let ty ← whnfR (← inferType pf)
      return some (ty.appArg!, pf)
    if v.isAppOfArity ``QueryShare.ofLeafLazy 8 then
      let l := v.appArg!
      let c ← mkAppM ``QueryShare.LeafK.c #[v]
      let kTy := (← whnfR (← inferType c)).appArg!
      let r ← withLocalDeclD `k kTy fun k => do
        let f ← mkAppM ``QueryShare.KL.c #[k]
        let n ← mkAppM ``QueryShare.KL.n #[k]
        let i ← mkAppM ``QueryShare.KL.i #[k]
        mkLambdaFVars #[k] (← mkAppM ``ProgramBuilder.Runnable.iface
          #[← mkAppM ``ProgramBuilder.Leaf.toRunnable #[l], f, n, i])
      return some (r, ← mkAppM ``reads_self #[c])
    return none
  if let .fvar fv := e then
    if let some (.twin _) := (← get).ents.get? fv then
      let d ← fv.getDecl
      if let some (rs, ps) := rh.get? d.userName then
        let c ← mkAppM ``QueryShare.LeafK.c #[e]
        let cTy ← whnfR (← inferType c)
        let args := cTy.getAppArgs
        let r ← Term.elabTermEnsuringType rs (some (← mkArrow args[6]! args[5]!))
        Term.synthesizeSyntheticMVarsNoPostponing
        let r ← instantiateMVars r
        let pTy ← mkAppM ``Reads #[c, r]
        let p ← Term.elabTermEnsuringType ps (some pTy)
        Term.synthesizeSyntheticMVarsNoPostponing
        let p ← instantiateMVars p
        if r.hasMVar || p.hasMVar then
          throwError "derive_cached: reader hint {d.userName} has holes left"
        modify fun s => { s with hinted := s.hinted.push s!"reader {d.userName}" }
        return (r, p)
      if let some v := (← get).vals.get? fv then
        if let some rp ← structural v then return rp
      return ← dflt e
    if let some (.leaf l true) := (← get).ents.get? fv then
      if let some rp ← structural (← mkAppM ``QueryShare.ofLeafLazy #[l]) then
        return rp
  if let some rp ← structural e then return rp
  dflt e

partial def stagedOf (e : Expr) : M (Expr × Expr) := do
  let c ← mkAppM ``QueryShare.LeafK.c #[e]
  let cTy ← whnfR (← inferType c)
  let encTy ← mkAppM ``Codec.Encoder #[cTy.getArg! 2, mkConst ``Codec.BytesT]
  let dflt : M (Expr × Expr) := do
    let s ← withLocalDeclD `enc encTy fun enc => mkLambdaFVars #[enc] c
    let p ← withLocalDeclD `enc encTy fun enc => do
      mkLambdaFVars #[enc] (← mkAppM ``QueryShare.agreesE_self #[enc, c])
    return (s, p)
  let structural (v : Expr) : M (Option (Expr × Expr)) := do
    let v := v.headBeta
    if v.isAppOfArity ``QueryShare.fold2K 16 then
      let a := v.getArg! 14
      let b := v.getArg! 15
      let (sa, pa) ← stagedOf a
      let (sb, pb) ← stagedOf b
      let ca ← mkAppM ``QueryShare.LeafK.c #[a]
      let cb ← mkAppM ``QueryShare.LeafK.c #[b]
      let r ← withLocalDeclD `enc encTy fun enc => do
        let e1 ← mkAppM ``SumCodec2.encode1 #[enc]
        let e2 ← mkAppM ``SumCodec2.encode2 #[enc]
        let s := (← mkAppM ``QueryShare.fold2CE #[e1, e2, sa.beta #[e1], sb.beta #[e2]])
        let p ← mkAppM ``QueryShare.agreesE_fold2
          #[enc, ca, sa.beta #[e1], cb, sb.beta #[e2], pa.beta #[e1], pb.beta #[e2]]
        return (← mkLambdaFVars #[enc] s, ← mkLambdaFVars #[enc] p)
      return some r
    if v.isAppOfArity ``QueryShare.ofLeafLazy 8 then
      let mut l := v.appArg!
      for _ in [0:4] do
        if l.isAppOfArity ``ProgramBuilderSum2.fold2 13 then break
        if let .fvar fv := l then
          if let some val := (← fv.getDecl).value? then l := val; continue
        match ← unfoldDefinition? l with
        | some l' => l := l'.headBeta
        | none => break
      if l.isAppOfArity ``ProgramBuilderSum2.fold2 13 then
        let f ← ctorFields l.appArg!
        let r ← withLocalDeclD `enc encTy fun enc => do
          let e1 ← mkAppM ``SumCodec2.encode1 #[enc]
          let e2 ← mkAppM ``SumCodec2.encode2 #[enc]
          let s ← mkAppM ``QueryShare.lazyFold2E #[e1, e2, f[0]!, f[1]!]
          let p ← mkAppM ``QueryShare.agreesE_lazyFold2 #[enc, f[0]!, f[1]!]
          return (← mkLambdaFVars #[enc] s, ← mkLambdaFVars #[enc] p)
        modify fun s => { s with hinted := s.hinted.push "staged lazy fold2" }
        return some r
    return none
  if let .fvar fv := e then
    if let some (.twin _) := (← get).ents.get? fv then
      if let some v := (← get).vals.get? fv then
        if let some rp ← structural v then return rp
      return ← dflt
    if let some (.leaf l true) := (← get).ents.get? fv then
      if let some rp ← structural (← mkAppM ``QueryShare.ofLeafLazy #[l]) then
        return rp
  if let some rp ← structural e then return rp
  dflt

partial def positionalOf (opens : Array Name) (e p : Expr) (bs hs : IO.Ref (Array Expr))
    (k : Expr → Expr → M Unit) : M Unit := do
  let c ← mkAppM ``QueryShare.LeafK.c #[e]
  let dflt : M Unit := do
    if let .fvar fv := e then
      if opens.contains (← fv.getDecl).userName then
        let cTy ← inferType c
        withLocalDeclD ((← fv.getDecl).userName.appendAfter "P") cTy fun sx => do
          bs.modify (·.push sx)
          let hTy ← mkAppM ``QueryShare.AgreesP #[p, c, sx]
          withLocalDeclD ((← fv.getDecl).userName.appendAfter "_agrees") hTy fun hx => do
            hs.modify (·.push hx)
            k sx hx
        return
    k c (← mkAppM ``QueryShare.agreesP_self #[p, c])
  let withParts (k2 : Expr → Expr → Expr → Expr → M Unit) : M Unit := do
    let c1 ← mkAppM ``SumCodec2.codec1 #[p]
    let c2 ← mkAppM ``SumCodec2.codec2 #[p]
    let t1 ← inferType c1
    let t2 ← inferType c2
    withLocalDeclD `p1 t1 fun p1 => withLocalDeclD `p2 t2 fun p2 => do
      bs.modify (·.push p1 |>.push p2)
      let q1 ← mkEq c1 p1
      let q2 ← mkEq c2 p2
      withLocalDeclD `h1 q1 fun h1 => withLocalDeclD `h2 q2 fun h2 => do
        hs.modify (·.push h1 |>.push h2)
        k2 p1 p2 h1 h2
  let structural (v : Expr) : M Bool := do
    let v := v.headBeta
    if v.isAppOfArity ``QueryShare.fold2K 16 then
      let a := v.getArg! 14
      let b := v.getArg! 15
      let ca ← mkAppM ``QueryShare.LeafK.c #[a]
      let cb ← mkAppM ``QueryShare.LeafK.c #[b]
      withParts fun p1 p2 h1 h2 =>
        positionalOf opens a p1 bs hs fun sa pa =>
          positionalOf opens b p2 bs hs fun sb pb => do
            let s ← mkAppM ``QueryShare.fold2CP #[p1, p2, sa, sb]
            let pf ← mkAppM ``QueryShare.agreesP_fold2 #[p, p1, p2, ca, sa, cb, sb, h1, h2, pa, pb]
            k s pf
      return true
    if v.isAppOfArity ``QueryShare.ofLeafLazy 8 then
      let mut l := v.appArg!
      for _ in [0:4] do
        if l.isAppOfArity ``ProgramBuilderSum2.fold2 13 then break
        if let .fvar fv := l then
          if let some val := (← fv.getDecl).value? then l := val; continue
        match ← unfoldDefinition? l with
        | some l' => l := l'.headBeta
        | none => break
      if l.isAppOfArity ``ProgramBuilderSum2.fold2 13 then
        let f ← ctorFields l.appArg!
        withParts fun p1 p2 h1 h2 => do
          let s ← mkAppM ``QueryShare.lazyFold2P #[p1, p2, f[0]!, f[1]!]
          let pf ← mkAppM ``QueryShare.agreesP_lazyFold2 #[p, p1, p2, f[0]!, f[1]!, h1, h2]
          k s pf
        modify fun s => { s with hinted := s.hinted.push "positional lazy fold2" }
        return true
    return false
  if let .fvar fv := e then
    if let some (.twin _) := (← get).ents.get? fv then
      if let some v := (← get).vals.get? fv then
        if ← structural v then return
      return ← dflt
    if let some (.leaf l true) := (← get).ents.get? fv then
      if ← structural (← mkAppM ``QueryShare.ofLeafLazy #[l]) then return
  if ← structural e then return
  dflt

partial def tuplePaths (e : Expr) (path : Array Name) : Array (Expr × Array Name) :=
  if e.isAppOfArity ``Prod.mk 4 then
    tuplePaths (e.getArg! 2) (path.push ``Prod.fst) ++ tuplePaths (e.getArg! 3) (path.push ``Prod.snd)
  else #[(e, path)]

syntax cachedHint := ident " := " term
syntax readerHint := ident " := " term " using " term
syntax (name := deriveCached) "derive_cached " ident " from " ident
  (" unfolding " "[" ident,* "]")? (" hints " "[" cachedHint,* "]")?
  (" query " ident (" readers " "[" readerHint,* "]")?)?
  (" staged " ident)? (" positional " ident (" opening " "[" ident,* "]")?)?
  " returning " term : command

@[command_elab deriveCached] def elabDeriveCached : CommandElab := fun stx => do
  match stx with
  | `(derive_cached $new:ident from $src:ident $[unfolding [$cs,*]]? $[hints [$hs,*]]?
      $[query $qx:ident $[readers [$rs,*]]?]? $[staged $sx:ident]? $[positional $px:ident $[opening [$ops,*]]?]? returning $ret) =>
    let srcName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
    let newName := (← getCurrNamespace) ++ new.getId
    let mut unfold : NameSet := {}
    if let some cs := cs then
      for ci in cs.getElems do
        unfold := unfold.insert (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo ci)
    let mut hintMap : Std.HashMap Name Term := {}
    if let some hs := hs then
      for h in hs.getElems do
        match h with
        | `(cachedHint| $x:ident := $t) => hintMap := hintMap.insert x.getId t
        | _ => throwUnsupportedSyntax
    let mut readerMap : Std.HashMap Name (Term × Term) := {}
    if let some (some rs) := rs then
      for h in rs.getElems do
        match h with
        | `(readerHint| $x:ident := $t using $p) => readerMap := readerMap.insert x.getId (t, p)
        | _ => throwUnsupportedSyntax
    let qName : Option Name := qx.map (·.getId)
    let sName : Option Name := sx.map (·.getId)
    let pName : Option Name := px.map (·.getId)
    let opens : Array Name := match ops with
      | some (some os) => os.getElems.map (·.getId)
      | _ => #[]
    let posRef : IO.Ref (Option (Expr × Expr × Expr × Array Name × Nat)) ← IO.mkRef none
    let cfg : Cfg := { unfold, hintsOf := hintMap }
    liftTermElabM do
      let some (.defnInfo dv) := (← getEnv).find? srcName
        | throwError "{srcName} is not a definition"
      unless dv.levelParams.isEmpty do throwError "derive_cached: universe parameters unsupported"
      let t0 ← IO.monoMsNow
      let ((val, sources, qry, stg, nxs), st) ← (lambdaTelescope dv.value fun xs body => do
        let (r, srcs, qry, stg) ← walk cfg body body #[] fun outs => do
          let r ← Term.elabTerm ret none
          Term.synthesizeSyntheticMVarsNoPostponing
          let r ← instantiateMVars r
          let mut srcs : Array (Name × Array Name × Expr) := #[]
          for (x, path) in tuplePaths r #[] do
            if let .fvar fv := x then
              if let some e := (← get).srcs.get? fv then
                let d ← fv.getDecl
                srcs := srcs.push (d.userName, path, e)
          let mut qry : Option (Expr × Expr × Array Name) := none
          if let some qn := qName then
            let mut tgt : Option (Expr × Array Name) := none
            for (x, path) in tuplePaths r #[] do
              if let .fvar fv := x then
                if (← fv.getDecl).userName == qn then tgt := some (x, path)
            let some (x, xpath) := tgt
              | throwError "derive_cached: query {qn} is not a twin the tuple returns"
            let (rd, pf) ← readerOf readerMap x
            let rd ← instantiateMVars rd
            let rTy ← zetaReduce (← inferType r)
            let rdT ← withLocalDeclD `t rTy fun t => do
              let mut fvs : Array Expr := #[]
              let mut prs : Array Expr := #[]
              for (y, path) in tuplePaths r #[] do
                if y.isFVar then
                  let mut e := t
                  for p in path do e ← mkAppM p #[e]
                  fvs := fvs.push y
                  prs := prs.push e
              let e ← zetaReduce (rd.replaceFVars fvs prs)
              mkLambdaFVars #[t] e
            if rdT.hasAnyFVar (fun fv => outs.any (·.fvarId! == fv)) then
              throwError "derive_cached: the reader still reads a let"
            qry := some (rdT, ← mkLetFVars outs pf, xpath)
          let mut stg : Option (Expr × Expr × Array Name) := none
          if let some sn := sName then
            let mut tgt : Option (Expr × Array Name) := none
            for (x, path) in tuplePaths r #[] do
              if let .fvar fv := x then
                if (← fv.getDecl).userName == sn then tgt := some (x, path)
            let some (x, xpath) := tgt
              | throwError "derive_cached: staged {sn} is not a twin the tuple returns"
            let (sg, pf) ← stagedOf x
            let sg ← instantiateMVars sg
            let rTy ← zetaReduce (← inferType r)
            let sgT ← withLocalDeclD `t rTy fun t => do
              let mut fvs : Array Expr := #[]
              let mut prs : Array Expr := #[]
              for (y, path) in tuplePaths r #[] do
                if y.isFVar then
                  let mut e := t
                  for p in path do e ← mkAppM p #[e]
                  fvs := fvs.push y
                  prs := prs.push e
              let e ← zetaReduce (sg.replaceFVars fvs prs)
              mkLambdaFVars #[t] e
            if sgT.hasAnyFVar (fun fv => outs.any (·.fvarId! == fv)) then
              throwError "derive_cached: the staged twin still reads a let"
            stg := some (sgT, ← mkLetFVars outs pf, xpath)
          if let some pn := pName then
            let mut tgt : Option (Expr × Array Name) := none
            for (x, path) in tuplePaths r #[] do
              if let .fvar fv := x then
                if (← fv.getDecl).userName == pn then tgt := some (x, path)
            let some (x, xpath) := tgt
              | throwError "derive_cached: positional {pn} is not a twin the tuple returns"
            let rTy ← zetaReduce (← inferType r)
            let cx ← mkAppM ``QueryShare.LeafK.c #[x]
            let cTy ← whnfR (← inferType cx)
            let pTy ← mkAppM ``Codec.Bytes #[cTy.getArg! 2]
            let bs ← IO.mkRef #[]
            let hs ← IO.mkRef #[]
            withLocalDeclD `p pTy fun p =>
              positionalOf opens x p bs hs fun s pf => do
                let ps ← bs.get
                let hh ← hs.get
                let s ← instantiateMVars s
                let pf ← instantiateMVars pf
                let sT ← withLocalDeclD `t rTy fun t => do
                  let mut fvs : Array Expr := #[]
                  let mut prs : Array Expr := #[]
                  for (y, path) in tuplePaths r #[] do
                    if y.isFVar then
                      let mut e := t
                      for q in path do e ← mkAppM q #[e]
                      fvs := fvs.push y
                      prs := prs.push e
                  let e ← zetaReduce (s.replaceFVars fvs prs)
                  mkLambdaFVars (#[t] ++ ps) e
                if sT.hasAnyFVar (fun fv => outs.any (·.fvarId! == fv)) then
                  throwError "derive_cached: the positional twin still reads a let"
                let bTyT ← withLocalDeclD `t rTy fun t => do
                  let mut fvs : Array Expr := #[]
                  let mut prs : Array Expr := #[]
                  for (y, path) in tuplePaths r #[] do
                    if y.isFVar then
                      let mut e := t
                      for q in path do e ← mkAppM q #[e]
                      fvs := fvs.push y
                      prs := prs.push e
                  let e := (← mkForallFVars (#[p] ++ ps ++ hh) (mkConst ``True)).replaceFVars fvs prs
                  mkLambdaFVars #[t] e
                if bTyT.hasAnyFVar (fun fv => outs.any (·.fvarId! == fv)) then
                  throwError "derive_cached: an opened twin's agreement reads a let"
                let bTy ← mkLambdaFVars xs bTyT
                let pfL ← mkLambdaFVars xs (← mkLetFVars outs (← mkLambdaFVars (#[p] ++ ps ++ hh) pf))
                posRef.set (some (← mkLambdaFVars xs sT, bTy, pfL, xpath, ps.size))
          let r' ← mkLetFVars outs r
          return (r', srcs, qry, stg)
        let val ← mkLambdaFVars xs r
        let srcs ← srcs.mapM fun (x : Name × Array Name × Expr) => do
          return (x.1, x.2.1, ← mkLambdaFVars xs x.2.2)
        let qry ← qry.mapM fun (x : Expr × Expr × Array Name) => do
          return (← mkLambdaFVars xs x.1, ← mkLambdaFVars xs x.2.1, x.2.2)
        let stg ← stg.mapM fun (x : Expr × Expr × Array Name) => do
          return (← mkLambdaFVars xs x.1, ← mkLambdaFVars xs x.2.1, x.2.2)
        return (val, srcs, qry, stg, xs.size)) |>.run {}
      let t1 ← IO.monoMsNow
      let ty ← inferType val
      let d : DefinitionVal := mkDefinitionValEx newName [] ty val (.regular 0) .safe [newName]
      addAndCompile (.defnDecl d)
      let t2 ← IO.monoMsNow
      for (n, path, lam) in sources do
        let thmTy ← lambdaTelescope lam fun xs rhs => do
          let mut lhs := mkAppN (mkConst newName) xs
          for p in path do
            lhs ← mkAppM p #[lhs]
          lhs ← mkAppM ``QueryShare.LeafK.leaf #[lhs]
          mkForallFVars xs (← mkEq lhs rhs)
        let pf ← forallTelescope thmTy fun xs eq => do
          mkLambdaFVars xs (← mkEqRefl eq.appFn!.appArg!)
        let thmName := newName ++ Name.mkSimple s!"leaf_{n}"
        let tv : TheoremVal := mkTheoremValEx thmName [] thmTy pf [thmName]
        addDecl (.thmDecl tv)
      if let some (rdL, pfL, path) := qry then
        let qn := newName ++ `query
        let qty ← inferType rdL
        let qd : DefinitionVal := mkDefinitionValEx qn [] qty rdL (.regular 0) .safe [qn]
        addDecl (.defnDecl qd)
        match Lean.Compiler.setInlineAttribute (← getEnv) qn .inline with
        | .ok env => setEnv env
        | .error e => throwError e
        compileDecl (.defnDecl qd)
        let thmTy ← lambdaBoundedTelescope rdL nxs fun xs _ => do
          let nx := mkAppN (mkConst newName) xs
          let mut c := nx
          for p in path do c ← mkAppM p #[c]
          c ← mkAppM ``QueryShare.LeafK.c #[c]
          let rq := mkApp (mkAppN (mkConst qn) xs) nx
          mkForallFVars xs (← mkAppM ``Reads #[c, rq])
        let tv : TheoremVal := mkTheoremValEx (qn.appendAfter "_eq") [] thmTy pfL
          [qn.appendAfter "_eq"]
        addDecl (.thmDecl tv)
      if let some (sgL, pfL, path) := stg then
        let sn := newName ++ `staged
        let sty ← inferType sgL
        let sd : DefinitionVal := mkDefinitionValEx sn [] sty sgL (.regular 0) .safe [sn]
        addDecl (.defnDecl sd)
        match Lean.Compiler.setInlineAttribute (← getEnv) sn .inline with
        | .ok env => setEnv env
        | .error e => throwError e
        compileDecl (.defnDecl sd)
        let thmTy ← lambdaBoundedTelescope sgL nxs fun xs _ => do
          let nx := mkAppN (mkConst newName) xs
          let mut c := nx
          for p in path do c ← mkAppM p #[c]
          c ← mkAppM ``QueryShare.LeafK.c #[c]
          let cTy ← whnfR (← inferType c)
          let encTy ← mkAppM ``Codec.Encoder #[cTy.getArg! 2, mkConst ``Codec.BytesT]
          withLocalDeclD `enc encTy fun enc => do
            let sg := mkApp2 (mkAppN (mkConst sn) xs) nx enc
            mkForallFVars (xs.push enc) (← mkAppM ``QueryShare.AgreesE #[enc, c, sg])
        let tv : TheoremVal := mkTheoremValEx (sn.appendAfter "_eq") [] thmTy pfL
          [sn.appendAfter "_eq"]
        addDecl (.thmDecl tv)
      if let some (pv, bTy, ppf, xpath, nps) ← posRef.get then
        let pn := newName ++ `positional
        let pvTy ← inferType pv
        let pd : DefinitionVal := mkDefinitionValEx pn [] pvTy pv (.regular 0) .safe [pn]
        addDecl (.defnDecl pd)
        match Lean.Compiler.setInlineAttribute (← getEnv) pn .inline with
        | .ok env => setEnv env
        | .error e => throwError e
        compileDecl (.defnDecl pd)
        let pty ← lambdaBoundedTelescope bTy nxs fun xs b0 =>
          forallTelescope (b0.beta #[mkAppN (mkConst newName) xs]) fun bsAll _ => do
          let p := bsAll[0]!
          let ps := bsAll.extract 1 (1 + nps)
          let nx := mkAppN (mkConst newName) xs
          let mut cN := nx
          for q in xpath do cN ← mkAppM q #[cN]
          cN ← mkAppM ``QueryShare.LeafK.c #[cN]
          let twN := mkAppN (mkConst pn) (xs ++ #[nx] ++ ps)
          mkForallFVars (xs ++ bsAll) (← mkAppM ``QueryShare.AgreesP #[p, cN, twN])
        let tv : TheoremVal := mkTheoremValEx (pn.appendAfter "_eq") [] pty ppf
          [pn.appendAfter "_eq"]
        addDecl (.thmDecl tv)
      let t3 ← IO.monoMsNow
      let rep := String.intercalate "\n  " st.report.toList
      logInfo m!"derive_cached {newName}: {st.twins} plain twins, hinted {st.hinted.toList}; generate {t1 - t0} ms, add + compile {t2 - t1} ms, leaf theorems {t3 - t2} ms{if st.report.isEmpty then "" else "\n  " ++ rep}"
  | _ => throwUnsupportedSyntax

end GenCached
