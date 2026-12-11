import Lean
import Framework.Fuse

universe u

namespace Memo

inductive Key where
  | childQuery (path : List Nat)
  | decision
  | ledgerStep
  | codec (path : List Nat)
  | slotQuery (key : Nat)
  | named (n : String)
  | static (n : String)
  deriving DecidableEq, Repr

structure Staged (α : Type u) where
  fn : α

@[inline] def cached {α : Sort u} (_k : Key) (x : α) : α := x

@[inline] def cachedP {α : Sort u} (_k : Key) (c : α) (x : α) (_h : x = c) : α := x

theorem cached_eq {α : Sort u} (k : Key) (x : α) : cached k x = x := rfl

theorem cachedP_eq {α : Sort u} (k : Key) (c x : α) (h : x = c) :
    cachedP k c x h = c := h

end Memo

open Lean Meta Elab Command

namespace Memo.Erase

structure Site where
  key : Expr
  canon : Expr
  lemma : Bool

partial def collect (e : Expr) (acc : Array Site × Nat) : Array Site × Nat :=
  let acc :=
    if e.isAppOfArity ``Memo.cached 3 then
      let a := e.getAppArgs
      if a[1]!.hasLooseBVars || a[2]!.hasLooseBVars then (acc.1, acc.2 + 1)
      else (acc.1.push ⟨a[1]!, a[2]!, false⟩, acc.2)
    else if e.isAppOfArity ``Memo.cachedP 5 then
      let a := e.getAppArgs
      if a[1]!.hasLooseBVars || a[2]!.hasLooseBVars then (acc.1, acc.2 + 1)
      else (acc.1.push ⟨a[1]!, a[2]!, true⟩, acc.2)
    else acc
  if e.isAppOfArity ``Memo.cached 3 then collect (e.getArg! 2) acc
  else if e.isAppOfArity ``Memo.cachedP 5 then collect (e.getArg! 2) acc
  else
  match e with
  | .app f a => collect a (collect f acc)
  | .lam _ d b _ | .forallE _ d b _ => collect b (collect d acc)
  | .letE _ t v b _ => collect b (collect v (collect t acc))
  | .mdata _ b | .proj _ _ b => collect b acc
  | _ => acc

partial def zetaSpine : Expr → Expr
  | .letE _ _ v b _ => zetaSpine (b.instantiate1 v)
  | .mdata _ b => zetaSpine b
  | e => e

def mentionsEnv (e : Expr) : Bool :=
  (e.find? fun s => s.isAppOf `Runtime.Input.env).isSome

syntax (name := deriveErased) "derive_erased " ident " from " ident
  (" unfolding " "[" ident,* "]")? (" lazy " "[" term,* "]")?
  (" static " "at " ident)? : command

def isStaticKey (k : Expr) : Bool := k.isAppOfArity ``Memo.Key.static 1

@[command_elab deriveErased] def elabDeriveErased : CommandElab := fun stx => do
  match stx with
  | `(derive_erased $new:ident from $src:ident $[unfolding [$cs,*]]? $[lazy [$lz,*]]?
      $[static at $sb:ident]?) =>
    let srcName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
    let newName := (← getCurrNamespace) ++ new.getId
    let mut unfold : NameSet := {}
    if let some cs := cs then
      for ci in cs.getElems do
        unfold := unfold.insert (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo ci)
    let lazyStx : Array Term := match lz with | some l => l.getElems | none => #[]
    liftTermElabM do
      let some (.defnInfo dv) := (← getEnv).find? srcName
        | throwError "{srcName} is not a definition"
      unless dv.levelParams.isEmpty do throwError "derive_erased: universe parameters unsupported"
      let lazyKeys ← lazyStx.mapM fun t => do
        instantiateMVars (← Term.elabTerm t (some (mkConst ``Memo.Key)))
      let t0 ← IO.monoMsNow
      let (v1, _) ← Fuse.l1 unfold dv.value
      let (d1, s1) := Fuse.sizes v1
      let (val, report, anyLemma, nSites, nRfl, nLemma, nKeys, nThunk, nStatic, split) ←
        lambdaTelescope v1 fun xs body => do
        let mut split := xs.size
        if let some sb := sb then
          let mut found := false
          for i in [0:xs.size] do
            if !found && (← xs[i]!.fvarId!.getDecl).userName == sb.getId then
              split := i; found := true
          unless found do throwError "derive_erased: no binder {sb.getId}"
        let post := xs.extract split xs.size
        let body := zetaSpine body
        let (sites, nonHoist) := collect body (#[], 0)
        let mut groups : Array (Expr × Expr × Array Site) := #[]
        let mut report : Array String := #[]
        if nonHoist > 0 then
          report := report.push s!"{nonHoist} sites mention inner binders: not hoisted"
        for s in sites do
          match groups.findIdx? (fun g => g.1 == s.key) with
          | some i =>
            let g := groups[i]!
            groups := groups.set! i (g.1, g.2.1, g.2.2.push s)
          | none => groups := groups.push (s.key, s.canon, #[s])
        let mut lets : Array (Name × Expr × Expr × Bool) := #[]
        let mut anyLemma := false
        let mut nRfl := 0
        let mut nLemma := 0
        let mut nThunk := 0
        for (key, canon, ss) in groups do
          let kTxt := toString (← ppExpr key)
          if ss.any (fun s => s.canon != canon) then
            report := report.push s!"key {kTxt}: sites with different canonical computations: not erased"
            continue
          if mentionsEnv canon then
            report := report.push s!"key {kTxt}: its computation reads the environment: not erased"
            continue
          if isStaticKey key then
            if sb.isNone then
              throwError "derive_erased: static key {kTxt} without `static at`"
            if canon.hasAnyFVar (fun fv => post.any (·.fvarId! == fv)) then
              throwError "derive_erased: static key {kTxt}: its computation mentions a per-step binder"
          let ty ← inferType canon
          let thunk ← lazyKeys.anyM fun k => isDefEq k key
          let i := lets.size
          lets := lets.push (Name.mkSimple s!"memo{i}", ty, canon, thunk)
          if thunk then nThunk := nThunk + 1
          for s in ss do
            if s.lemma then nLemma := nLemma + 1; anyLemma := true else nRfl := nRfl + 1
          report := report.push s!"key {kTxt}: {ss.size} sites ({ss.filter (·.lemma) |>.size} by lemma){if thunk then ", Thunk" else ""}"
        let n := lets.size
        let keys : Array Expr := groups.filterMap fun g =>
          if lets.any (fun l => l.2.2.1 == g.2.1) then some g.1 else none
        let deps (c : Expr) : Array Nat := Id.run do
          let mut out := #[]
          for j in [0:n] do
            if (c.find? fun t => (t.isAppOfArity ``Memo.cached 3 || t.isAppOfArity ``Memo.cachedP 5)
                && t.getArg! 1 == keys[j]!).isSome then out := out.push j
          return out
        let mut order : Array Nat := #[]
        for _ in [0:n] do
          for i in [0:n] do
            if order.contains i then continue
            if (deps lets[i]!.2.2.1).all (fun j => j == i || order.contains j) then
              order := order.push i
        if order.size < n then throwError "derive_erased: cyclic keys"
        let isSt (i : Nat) : Bool := isStaticKey keys[i]!
        for i in [0:n] do
          if isSt i && !((deps lets[i]!.2.2.1).all (fun j => j == i || isSt j)) then
            throwError "derive_erased: a static key's computation contains a per-step key's site"
        order := order.filter isSt ++ order.filter (fun i => !isSt i)
        let nStatic := (order.filter isSt).size
        let subst (fvs : Array (Option Expr)) (e : Expr) : Expr :=
          e.replace fun t =>
            if (t.isAppOfArity ``Memo.cached 3 || t.isAppOfArity ``Memo.cachedP 5)
                && !(t.getArg! 2).hasLooseBVars then
              match keys.findIdx? (· == t.getArg! 1) with
              | some j => fvs[j]!
              | none => none
            else none
        let rec bindAll (k : Nat) (fvs : Array (Option Expr)) (acc : Array Expr) :
            MetaM Expr := do
          if h : k < order.size then
            let i := order[k]
            let (nm, ty, c, th) := lets[i]!
            let c := subst fvs c
            if th then
              let tty := mkApp (mkConst ``Thunk [Level.zero]) ty
              let tv := mkApp2 (mkConst ``Thunk.mk [Level.zero]) ty (.lam `u (mkConst ``Unit) c .default)
              withLetDecl nm tty tv fun x =>
                bindAll (k + 1) (fvs.set! i (some (mkApp2 (mkConst ``Thunk.get [Level.zero]) ty x))) (acc.push x)
            else
              withLetDecl nm ty c fun x => bindAll (k + 1) (fvs.set! i (some x)) (acc.push x)
          else if sb.isNone then
            mkLetFVars acc (subst fvs body) (usedLetOnly := false)
          else
            let st := acc.extract 0 nStatic
            let dyn := acc.extract nStatic acc.size
            let inner ← mkLambdaFVars post (← mkLetFVars dyn (subst fvs body)
              (usedLetOnly := false))
            let staged ← mkAppM ``Memo.Staged.mk #[inner]
            mkLetFVars st staged (usedLetOnly := false)
        let out ← bindAll 0 (Array.replicate n none) #[]
        let val ← mkLambdaFVars (xs.extract 0 split) out
        return (val, report, anyLemma, sites.size, nRfl, nLemma, n, nThunk, nStatic, split)
      let val ← instantiateMVars val
      let t1 ← IO.monoMsNow
      let (d2, s2) := Fuse.sizes val
      let newTy ← if sb.isNone then pure dv.type else inferType val
      let d : DefinitionVal := mkDefinitionValEx newName [] newTy val (.regular 0) .safe [newName]
      addAndCompile (.defnDecl d)
      let t2 ← IO.monoMsNow
      let eqTy ← if sb.isNone then mkEq (mkConst srcName) (mkConst newName) else
        forallTelescope dv.type fun xs _ => do
          let nw := mkAppN (mkConst newName) (xs.extract 0 split)
          let fn ← mkAppM ``Memo.Staged.fn #[nw]
          mkForallFVars xs (← mkEq (mkAppN (mkConst srcName) xs)
            (mkAppN fn (xs.extract split xs.size)))
      let pf ← if !anyLemma then
          (if sb.isNone then mkEqRefl (mkConst srcName) else
            forallTelescope eqTy fun xs eq => do mkLambdaFVars xs (← mkEqRefl eq.appFn!.appArg!))
        else do
        let g ← mkFreshExprMVar eqTy
        let tac ← `(tactic| (intros; delta $(mkIdent srcName):ident $(mkIdent newName):ident; simp only [Memo.cachedP_eq, Memo.cached]) <;> rfl)
        let (gs, _) ← Lean.Elab.runTactic g.mvarId! tac
        unless gs.isEmpty do throwError m!"derive_erased: the rewrite left goals {gs.length}"
        instantiateMVars g
      let tv : TheoremVal := mkTheoremValEx (newName ++ `eq) [] eqTy pf [newName ++ `eq]
      addDecl (.thmDecl tv)
      let t3 ← IO.monoMsNow
      let rep := String.intercalate "\n  " report.toList
      logInfo m!"derive_erased {newName}: {nSites} hoistable sites ({nRfl} rfl, {nLemma} lemma), {nKeys} keys ({nThunk} Thunks, {nStatic} static); L1 DAG {d1} / tree {s1}, erased DAG {d2} / tree {s2}; unfold + erase {t1 - t0} ms, add + compile {t2 - t1} ms, equation {t3 - t2} ms\n  {rep}"
  | _ => throwUnsupportedSyntax

end Memo.Erase
