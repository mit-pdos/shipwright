import Lean
import Framework.Fuse
import Framework.GenCodecAttr
import Framework.Linkaux.DecAt
import Framework.Linkaux.DecAtPos

open Lean Meta Elab Command

namespace GenCodec

structure Reg where
  thm : Name
  isEnc : Bool

def regs : MetaM (Array Reg) := do
  let env ← getEnv
  let mut out := #[]
  for n in GenRegistry.decatLeaves env do
    let some ci := env.find? n | continue
    let ty := ci.type
    match ty.getAppFn with
    | .const ``DecAt.Spec _ => out := out.push ⟨n, false⟩
    | .const ``DecAt.ESpec _ => out := out.push ⟨n, true⟩
    | _ => pure ()
  return out

def findReg (rs : Array Reg) (isEnc : Bool) (c : Expr) : MetaM (Option (Expr × Expr)) := do
  for r in rs do
    if r.isEnc != isEnc then continue
    let ci ← getConstInfo r.thm
    let lvls ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
    let pf := mkConst r.thm lvls
    let ty ← instantiateForall (ci.type.instantiateLevelParams ci.levelParams lvls) #[]
    let (xs, _, body) ← forallMetaTelescope ty
    let args := body.getAppArgs
    let some cR := args[1]? | continue
    let some dR := args[2]? | continue
    if ← withReducible (isDefEq cR c) then
      return some (← instantiateMVars dR, ← instantiateMVars (mkAppN pf xs))
  return none

def step? (unfold : NameSet) (c : Expr) : MetaM (Option Expr) := do
  let c' ← whnfCore c
  if c' != c then return some c'
  match c with
  | .proj _ i s =>
    let s' ← whnf s
    if let some (cv, args) ← Fuse.ctorApp? s' then
      return some (mkAppN args[cv.numParams + i]! #[])
    return none
  | _ =>
  match c.getAppFn with
  | .const n lvls =>
    if let some info ← getProjectionFnInfo? n then
      let args := c.getAppArgs
      if args.size > info.numParams then
        let s' ← whnf args[info.numParams]!
        if let some (cv, cargs) ← Fuse.ctorApp? s' then
          return some (mkAppN cargs[cv.numParams + info.i]!
            (args.extract (info.numParams + 1) args.size)).headBeta
      return none
    if unfold.contains n then
      if let some (.defnInfo dv) := (← getEnv).find? n then
        return some ((dv.value.instantiateLevelParams dv.levelParams lvls).beta c.getAppArgs)
    return none
  | _ => return none

def isFold (c : Expr) : Bool :=
  c.isAppOfArity ``SumCodec2.fold2Codec 4 || c.isAppOfArity ``SumCodec3.fold3Codec 6 ||
  c.isAppOfArity ``ProgramBuilder.natCodec 2

structure Stats where
  folds : Nat := 0
  regLeaves : Array String := #[]
  plainLeaves : Array String := #[]

partial def gen (unfold : NameSet) (rs : Array Reg) (isEnc : Bool) (st : IO.Ref Stats)
    (c : Expr) : MetaM (Expr × Expr) := do
  let mut c := c
  for _ in [0:200] do
    if isFold c then break
    if (← findReg rs isEnc c).isSome then break
    match ← step? unfold c with
    | some c' => c := c'
    | none => break
  if c.isAppOfArity ``SumCodec2.fold2Codec 4 then
    st.modify fun s => { s with folds := s.folds + 1 }
    let a := c.getAppArgs
    let (d1, p1) ← gen unfold rs isEnc st a[2]!
    let (d2, p2) ← gen unfold rs isEnc st a[3]!
    if isEnc then
      return (← mkAppM ``DecAt.fold2E #[d1, d2], ← mkAppM ``DecAt.fold2E_spec #[p1, p2])
    return (← mkAppM ``DecAt.fold2 #[d1, d2], ← mkAppM ``DecAt.fold2_spec #[p1, p2])
  if c.isAppOfArity ``SumCodec3.fold3Codec 6 then
    st.modify fun s => { s with folds := s.folds + 1 }
    let a := c.getAppArgs
    let (d1, p1) ← gen unfold rs isEnc st a[3]!
    let (d2, p2) ← gen unfold rs isEnc st a[4]!
    let (d3, p3) ← gen unfold rs isEnc st a[5]!
    if isEnc then
      return (← mkAppM ``DecAt.fold3E #[d1, d2, d3], ← mkAppM ``DecAt.fold3E_spec #[p1, p2, p3])
    return (← mkAppM ``DecAt.fold3 #[d1, d2, d3], ← mkAppM ``DecAt.fold3_spec #[p1, p2, p3])
  if c.isAppOfArity ``ProgramBuilder.natCodec 2 then
    st.modify fun s => { s with folds := s.folds + 1 }
    let (d, p) ← gen unfold rs isEnc st c.getAppArgs[1]!
    if isEnc then
      return (← mkAppM ``DecAt.natE #[d], ← mkAppM ``DecAt.natE_spec #[p])
    return (← mkAppM ``DecAt.nat #[d], ← mkAppM ``DecAt.nat_spec #[p])
  if let some (d, p) ← findReg rs isEnc c then
    let txt := toString (← ppExpr c)
    st.modify fun s => { s with regLeaves := s.regLeaves.push txt }
    return (d, p)
  let txt := toString (← ppExpr c)
  st.modify fun s => { s with plainLeaves := s.plainLeaves.push txt }
  if isEnc then
    return (← mkAppM ``DecAt.leafE #[c], ← mkAppM ``DecAt.leafE_spec #[c])
  return (← mkAppM ``DecAt.leaf #[c], ← mkAppM ``DecAt.leaf_spec #[c])

inductive PStep where
  | tag (t : UInt8)
  | key (s : Expr)

def wrapDec (pre : Array PStep) (g : Expr) : MetaM Expr := do
  let mut g := g
  for st in pre.reverse do
    match st with
    | .tag t => g ← mkAppM ``DecAt.tag #[toExpr t, g]
    | .key s => g ← mkAppM ``DecAt.natK #[s, g]
  return g

def liftProj (pre : Array PStep) (tagL keyL : Name) (q : Expr) : MetaM Expr := do
  let mut q := q
  for st in pre.reverse do
    match st with
    | .tag t => q ← mkAppM tagL #[toExpr t, q]
    | .key s => q ← mkAppM keyL #[s, q]
  return q

def pushPre (pre : Array PStep) (buf : Expr) : MetaM Expr := do
  let mut b := buf
  for st in pre do
    match st with
    | .tag t => b ← mkAppM ``ByteArray.push #[b, toExpr t]
    | .key s => b ← mkAppM ``StreamCodec.pushNat #[b, s]
  return b

partial def walkPos (unfold : NameSet) (rs : Array Reg) (st : IO.Ref Stats)
    (emit : String → Array Expr → Expr → Expr → Expr → MetaM (Expr × Expr))
    (emitE : String → Array Expr → Expr → Expr → Expr → MetaM Unit)
    (c cE spec pe : Expr) (pre : Array PStep) (keys : Array Expr) (path : String) :
    MetaM Unit := do
  let mut c := c
  for _ in [0:200] do
    if isFold c then break
    if (← findReg rs false c).isSome then break
    match ← step? unfold c with
    | some c' => c := c'
    | none => break
  if c.isAppOfArity ``ProgramBuilder.natCodec 2 then
    let sub := c.getAppArgs[1]!
    let (d, _) ← gen unfold rs false st sub
    let (eS, _) ← gen unfold rs true st sub
    withLocalDeclD `s (mkConst ``Nat) fun s => do
      let q ← liftProj pre ``DecAt.projK_tag ``DecAt.projK_natK
        (← mkAppM ``DecAt.projK_nat #[d, s])
      let sb ← mkAppM ``DecAt.spec_codecAt #[spec, q]
      let cb ← mkAppM ``JoinProgram.codecAt #[cE, s]
      let pre' := pre.push (.key s)
      let gb ← wrapDec pre' d
      let ptxt := if path.isEmpty then "k" else path ++ "_k"
      let keys' := keys.push s
      let (_, sC) ← emit ptxt keys' cb gb sb
      let peb ← mkAppM ``DecAt.espec_codecAt #[pe, s]
      let mTy := (← whnfR (← inferType cb)).getArg! 0
      let eb ← withLocalDeclD `buf (mkConst ``ByteArray) fun buf =>
        withLocalDeclD `m mTy fun m => do
          mkLambdaFVars #[buf, m] (mkAppN eS #[← pushPre pre' buf, m])
      emitE ptxt keys' cb eb peb
      walkPos unfold rs st emit emitE sub cb sC peb pre' keys' ptxt
    return
  if c.isAppOfArity ``SumCodec3.fold3Codec 6 then
    let a := c.getAppArgs
    let (d1, _) ← gen unfold rs false st a[3]!
    let (d2, _) ← gen unfold rs false st a[4]!
    let (d3, _) ← gen unfold rs false st a[5]!
    let parts : List (Nat × Name × Name × Name × Name × Name × Name × Expr) :=
      [(0, ``DecAt.proj31_fold3, ``DecAt.proj31_tag, ``DecAt.proj31_natK, ``DecAt.spec_codec31,
          ``SumCodec3.codec1, ``DecAt.espec_codec31, a[3]!),
       (1, ``DecAt.proj32_fold3, ``DecAt.proj32_tag, ``DecAt.proj32_natK, ``DecAt.spec_codec32,
          ``SumCodec3.codec2, ``DecAt.espec_codec32, a[4]!),
       (2, ``DecAt.proj33_fold3, ``DecAt.proj33_tag, ``DecAt.proj33_natK, ``DecAt.spec_codec33,
          ``SumCodec3.codec3, ``DecAt.espec_codec33, a[5]!)]
    for (b, base, tagL, keyL, specL, cdL, espL, sub) in parts do
      let d := #[d1, d2, d3][b]!
      let q ← liftProj pre tagL keyL (← mkAppM base #[d1, d2, d3])
      let sb ← mkAppM specL #[spec, q]
      let cb ← mkAppM cdL #[cE]
      let peb ← mkAppM espL #[pe]
      let pre' := pre.push (.tag (UInt8.ofNat b))
      let gb ← wrapDec pre' d
      let ptxt := if path.isEmpty then toString b else path ++ "_" ++ toString b
      discard <| emit ptxt keys cb gb sb
      unless keys.isEmpty do
        let (eS, _) ← gen unfold rs true st sub
        let mTy := (← whnfR (← inferType cb)).getArg! 0
        let eb ← withLocalDeclD `buf (mkConst ``ByteArray) fun buf =>
          withLocalDeclD `m mTy fun m => do
            mkLambdaFVars #[buf, m] (mkAppN eS #[← pushPre pre' buf, m])
        emitE ptxt keys cb eb peb
    return
  unless c.isAppOfArity ``SumCodec2.fold2Codec 4 do return
  let a := c.getAppArgs
  let (d1, _) ← gen unfold rs false st a[2]!
  let (d2, _) ← gen unfold rs false st a[3]!
  for (b, sub, d) in [((0 : UInt8), a[2]!, d1), ((1 : UInt8), a[3]!, d2)] do
    let q ← liftProj pre
      (if b == 0 then ``DecAt.proj1_tag else ``DecAt.proj2_tag)
      (if b == 0 then ``DecAt.proj1_natK else ``DecAt.proj2_natK)
      (← mkAppM (if b == 0 then ``DecAt.proj1_fold2 else ``DecAt.proj2_fold2) #[d1, d2])
    let sb ← mkAppM (if b == 0 then ``DecAt.spec_codec1 else ``DecAt.spec_codec2) #[spec, q]
    let cb ← mkAppM (if b == 0 then ``SumCodec2.codec1 else ``SumCodec2.codec2) #[cE]
    let peb ← mkAppM (if b == 0 then ``DecAt.espec_codec1 else ``DecAt.espec_codec2) #[pe]
    let pre' := pre.push (.tag b)
    let gb ← wrapDec pre' d
    let ptxt := if path.isEmpty then toString b.toNat else path ++ "_" ++ toString b.toNat
    let (_, sC) ← emit ptxt keys cb gb sb
    walkPos unfold rs st emit emitE sub cb sC peb pre' keys ptxt

def neededFVars (xs : Array Expr) (es : Array Expr) : MetaM (Array Expr) := do
  let mut need : Array Expr := #[]
  let mut changed := true
  let mut cur := es
  while changed do
    changed := false
    for x in xs do
      if need.contains x then continue
      if cur.any (·.containsFVar x.fvarId!) then
        need := need.push x
        cur := cur.push (← inferType x)
        changed := true
  return xs.filter (need.contains ·)

syntax (name := deriveCodec) "derive_codec " ident " from " ident
  (" unfolding " "[" ident,* "]")? (&" positions")? : command

@[command_elab deriveCodec] def elabDeriveCodec : CommandElab := fun stx => do
  match stx with
  | `(derive_codec $new:ident from $src:ident $[unfolding [$cs,*]]? $[positions%$pos]?) =>
    let srcName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
    let newName := (← getCurrNamespace) ++ new.getId
    let mut unfold : NameSet := {}
    if let some cs := cs then
      for ci in cs.getElems do
        unfold := unfold.insert (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo ci)
    liftTermElabM do
      let some (.defnInfo dv) := (← getEnv).find? srcName
        | throwError "{srcName} is not a definition"
      unless dv.levelParams.isEmpty do throwError "derive_codec: universe parameters unsupported"
      let t0 ← IO.monoMsNow
      lambdaTelescope dv.value fun xs body => do
        let (b1, _) ← Fuse.l1 unfold body
        let rs ← regs
        let st ← IO.mkRef ({} : Stats)
        let (dec, dpf) ← gen unfold rs false st b1
        let ste ← IO.mkRef ({} : Stats)
        let (enc, epf) ← gen unfold rs true ste b1
        let dec ← instantiateMVars dec
        let enc ← instantiateMVars enc
        let t1 ← IO.monoMsNow
        let srcApp := mkAppN (mkConst srcName) xs
        let addDef (n : Name) (v : Expr) : MetaM Expr := do
          let ys ← neededFVars xs #[v]
          let val ← mkLambdaFVars ys v
          let ty ← inferType val
          let d : DefinitionVal := mkDefinitionValEx n [] ty val (.regular 0) .safe [n]
          addAndCompile (.defnDecl d)
          return mkAppN (mkConst n) ys
        let decC ← addDef (newName ++ `dec) dec
        let encC ← addDef (newName ++ `enc) enc
        let addThm (n : Name) (ty pf : Expr) : MetaM Unit := do
          let ty ← mkForallFVars xs ty
          let pf ← mkLambdaFVars xs pf
          let t : TheoremVal := mkTheoremValEx n [] ty pf [n]
          addDecl (.thmDecl t)
        let dTy ← mkAppM ``DecAt.Spec #[srcApp, decC]
        let eTy ← mkAppM ``DecAt.ESpec #[srcApp, encC]
        unless ← isDefEq (← inferType dpf) dTy do
          throwError "derive_codec: decoder proof does not check:{indentExpr (← inferType dpf)}"
        addThm (newName ++ `dec_spec) dTy dpf
        addThm (newName ++ `enc_spec) eTy epf
        let ds := mkAppN (mkConst (newName ++ `dec_spec)) xs
        let es := mkAppN (mkConst (newName ++ `enc_spec)) xs
        let eqPf ← mkAppM ``DecAt.codecOfE_eq #[ds, es]
        addThm (newName ++ `eq) (← inferType eqPf) eqPf
        let mut nPos : Nat := 0
        if pos.isSome then
          let cnt ← IO.mkRef (0 : Nat)
          let emit (ptxt : String) (keys : Array Expr) (cb gb sb : Expr) :
              MetaM (Expr × Expr) := do
            let gb ← instantiateMVars gb
            let gC ← addDef (newName ++ Name.mkSimple ("pos_" ++ ptxt)) (← mkLambdaFVars keys gb)
            let gCk := (mkAppN gC keys).headBeta
            let sTy ← mkForallFVars keys (← mkAppM ``DecAt.Spec #[cb, gCk])
            let sbL ← mkLambdaFVars keys (← instantiateMVars sb)
            unless ← isDefEq (← inferType sbL) sTy do
              throwError "derive_codec: position {ptxt}: proof does not check"
            let sn := newName ++ Name.mkSimple ("pos_" ++ ptxt ++ "_spec")
            addThm sn sTy sbL
            cnt.modify (· + 1)
            if keys.isEmpty then
              let srcTy ← inferType srcApp
              withLocalDeclD `c srcTy fun c => do
                let rootC ← mkAppM ``DecAt.codecOfE #[c, decC, encC]
                let abst := fun (z : Expr) => cb.replace fun s => if s == srcApp then some z else none
                let tyR ← mkAppM ``DecAt.Spec #[abst rootC, gCk]
                let motive ← withLocalDeclD `z srcTy fun z => do
                  mkLambdaFVars #[z] (← mkAppM ``DecAt.Spec #[abst z, gCk])
                let eqP := mkAppN (mkConst (newName ++ `eq)) xs
                let pf ← mkEqMPR (← mkCongrArg motive eqP) (← instantiateMVars sb)
                let pf ← mkExpectedTypeHint pf tyR
                let drop ← xs.filterM fun x => do
                  let t ← whnf (← inferType x)
                  pure (t.isType && !tyR.containsFVar x.fvarId! &&
                    !(← xs.anyM fun y => do
                      pure (y != x && (← inferType y).containsFVar x.fvarId!)))
                let keep := xs.filter (!drop.contains ·)
                let sub := fun (e : Expr) => e.replaceFVars drop (drop.map fun _ => mkConst ``Unit)
                let rTy ← mkForallFVars (keep.push c) tyR
                let rPf ← mkLambdaFVars (keep.push c) pf
                let t : TheoremVal := mkTheoremValEx
                  (newName ++ Name.mkSimple ("pos_" ++ ptxt ++ "_root")) [] (sub rTy) (sub rPf)
                  [newName ++ Name.mkSimple ("pos_" ++ ptxt ++ "_root")]
                addDecl (.thmDecl t)
            return (gCk, mkAppN (mkAppN (mkConst sn) xs) keys)
          let emitE (ptxt : String) (keys : Array Expr) (cb eb peb : Expr) : MetaM Unit := do
            let eb ← instantiateMVars eb
            let eC ← addDef (newName ++ Name.mkSimple ("enc_" ++ ptxt)) (← mkLambdaFVars keys eb)
            let eCk := (mkAppN eC keys).headBeta
            let eTy ← mkForallFVars keys (← mkAppM ``DecAt.ESpec #[cb, eCk])
            let pbL ← mkLambdaFVars keys (← instantiateMVars peb)
            unless ← isDefEq (← inferType pbL) eTy do
              throwError "derive_codec: position {ptxt}: encoder proof does not check"
            addThm (newName ++ Name.mkSimple ("enc_" ++ ptxt ++ "_spec")) eTy pbL
            cnt.modify (· + 1)
          let stp ← IO.mkRef ({} : Stats)
          walkPos unfold rs stp emit emitE b1 srcApp ds es #[] #[] ""
          nPos ← cnt.get
        let t2 ← IO.monoMsNow
        let s ← st.get
        logInfo m!"derive_codec {newName}: {s.folds} folds; registered leaves {s.regLeaves.toList}; plain leaves {s.plainLeaves.toList}; encoder registered leaves {(← ste.get).regLeaves.toList}; generate {t1 - t0} ms, declarations + kernel {t2 - t1} ms; {nPos} positions"
  | _ => throwUnsupportedSyntax

end GenCodec
