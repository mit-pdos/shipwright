import Async.Linkaux.ProofBuilderAux2
import Async.Linkaux.ProofBuilderAux3

namespace Async.ProofBuilderImplementation

def OkFrom {PP N M PC NN O : Type} {S : ProofBuilder.Sig PP PC M}
    [DecidableEq M] (V : Runtime.Directory → List (Option PP) → Prop)
    (t : ProofBuilder.Tree N NN O S) : Prop :=
  Ok t ∧ ∀ dir params, V dir params → t.ImplParamsOk dir params

def LeafFrom {PP N M PC NN O : Type} {S : ProofBuilder.Sig PP PC M}
    [DecidableEq M] (V : Runtime.Directory → List (Option PP) → Prop)
    (l : ProofBuilder.Leaf N NN O S) : Prop :=
  ProofBuilder.LeafOk l ∧ ∀ dir params, V dir params → l.ImplParamsOk dir params

def EdgeFrom {PP PC M APC NN AO APP : Type} {S : ProofBuilder.Sig PP PC M}
    {AS : ProofBuilder.Sig APP APC M}
    [DecidableEq M] (V : Runtime.Directory → List (Option APP) → Prop)
    (U : Runtime.Directory → List (Option PP) → Prop)
    (ee : ProofBuilder.Edge NN AO S AS) : Prop :=
  ProofBuilder.EdgeOk ee ∧
    (∀ dir params, V dir params → ee.ImplParamsOk dir params) ∧
    ∀ dir params, V dir params →
      U dir (ProofBuilder.mapParams ee.prog.pp params)

def EdgeFromAt {PP PC M APC NN AO APP CN O : Type}
    {S : ProofBuilder.Sig PP PC M} {AS : ProofBuilder.Sig APP APC M}
    [DecidableEq M] (V : Runtime.Directory → List (Option APP) → Prop)
    (U : Runtime.Directory → List (Option PP) → Prop)
    (t : ProofBuilder.Tree CN NN O S) (ee : ProofBuilder.Edge NN AO S AS) :
    Prop :=
  (∀ crypto addr codec params,
    ProofBuilder.EdgeOkFor ee (t.priv crypto) crypto addr codec params) ∧
    (∀ dir params, V dir params → ee.ImplParamsOk dir params) ∧
    ∀ dir params, V dir params →
      U dir (ProofBuilder.mapParams ee.prog.pp params)

theorem build_leaf_from {PP N M PC NN O : Type} {S : ProofBuilder.Sig PP PC M}
    [DecidableEq M] [Nonempty NN]
    {V : Runtime.Directory → List (Option PP) → Prop}
    {l : ProofBuilder.Leaf N NN O S}
    (h : LeafFrom V l) : OkFrom V (treeFromLeaf l) :=
  ⟨build_leaf l h.1, h.2⟩

theorem build_edge_from {PP M PC CN APP APC NN O AO : Type}
    {S : ProofBuilder.Sig PP PC M}
    {AS : ProofBuilder.Sig APP APC M} [DecidableEq M]
    {U : Runtime.Directory → List (Option PP) → Prop}
    {V : Runtime.Directory → List (Option APP) → Prop}
    {t : ProofBuilder.Tree CN NN O S}
    {ee : ProofBuilder.Edge NN AO S AS} (h : OkFrom U t) (he : EdgeFrom V U ee)
    (h3 : t.spec.vx = ee.cspec.vx) (h4 : t.spec.ParamsOk = ee.cspec.ParamsOk)
    (h5 : t.ContextStep = ee.cContextStep) : OkFrom V (treeAddEdge t ee) :=
  ⟨build_edge t ee h.1 he.1 h3 h4 h5, fun _ _ hv =>
      treeAddEdge_impl_at t ee (he.2.1 _ _ hv) (h.2 _ _ (he.2.2 _ _ hv))⟩

theorem build_edge_from_at {PP M PC CN APP APC NN O AO : Type}
    {S : ProofBuilder.Sig PP PC M}
    {AS : ProofBuilder.Sig APP APC M} [DecidableEq M]
    {U : Runtime.Directory → List (Option PP) → Prop}
    {V : Runtime.Directory → List (Option APP) → Prop}
    {t : ProofBuilder.Tree CN NN O S}
    {ee : ProofBuilder.Edge NN AO S AS} (h : OkFrom U t)
    (he : EdgeFromAt V U t ee)
    (h3 : t.spec.vx = ee.cspec.vx) (h4 : t.spec.ParamsOk = ee.cspec.ParamsOk)
    (h5 : t.ContextStep = ee.cContextStep) : OkFrom V (treeAddEdge t ee) :=
  ⟨build_edge_at t ee h.1 he.1 h3 h4 h5, fun _ _ hv =>
      treeAddEdge_impl_at t ee (he.2.1 _ _ hv) (h.2 _ _ (he.2.2 _ _ hv))⟩

theorem build_overNat_from {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M} [DecidableEq MPP]
    [DecidableEq N] [DecidableEq M]
    {V : Runtime.Directory → List (Option PP) → Prop} (pp0 : MPP)
    (pgen : Nat → MPP → PP) {t : ProofBuilder.Tree N NN O S} (h : OkFrom V t) :
    OkFrom (fun dir => ProofBuilder.TreeOverNatParamsOk (V dir) pgen)
      (treeOverNat pp0 pgen t) :=
  ⟨build_treeOverNat pp0 pgen t h.1, fun _ _ hv k => h.2 _ _ (hv k)⟩

theorem build_from2 {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    [DecidableEq (JoinProgram2Sum.U2 M1 M2)]
    {V1 : Runtime.Directory → List (Option PP1) → Prop}
    {V2 : Runtime.Directory → List (Option PP2) → Prop}
    {t1 : ProofBuilder.Tree N1 NN O1 S1} {t2 : ProofBuilder.Tree N2 NN O2 S2}
    (h1 : OkFrom V1 t1) (h2 : OkFrom V2 t2) :
    OkFrom (fun dir => ProofBuilder.TreeFrom2ParamsOk (V1 dir) (V2 dir))
    (ProofBuilderAux2.treeFrom2 t1 t2) := by
  refine ⟨?_, fun _ _ hv => ProofBuilderAux2.treeFrom2_impl_at t1 t2
      (h1.2 _ _ hv.1) (h2.2 _ _ hv.2)⟩
  convert ProofBuilderAux2.build_treeFrom2 t1 t2 h1.1 h2.1

theorem build_from3
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    [DecidableEq (JoinProgram3.U3 M1 M2 M3)]
    {V1 : Runtime.Directory → List (Option PP1) → Prop}
    {V2 : Runtime.Directory → List (Option PP2) → Prop}
    {V3 : Runtime.Directory → List (Option PP3) → Prop}
    {t1 : ProofBuilder.Tree N1 NN O1 S1}
    {t2 : ProofBuilder.Tree N2 NN O2 S2} {t3 : ProofBuilder.Tree N3 NN O3 S3}
    (h1 : OkFrom V1 t1) (h2 : OkFrom V2 t2) (h3 : OkFrom V3 t3) : OkFrom
      (fun dir => ProofBuilder.TreeFrom2ParamsOk
        (ProofBuilder.TreeFrom2ParamsOk (V1 dir) (V2 dir)) (V3 dir))
      (ProofBuilderAux3.treeFrom3 t1 t2 t3) := by
  refine ⟨?_, fun _ _ hv => ⟨⟨h1.2 _ _ hv.1.1, h2.2 _ _ hv.1.2⟩, h3.2 _ _ hv.2⟩⟩
  convert ProofBuilderAux3.build_treeFrom3 t1 t2 t3 h1.1 h2.1 h3.1

end Async.ProofBuilderImplementation
