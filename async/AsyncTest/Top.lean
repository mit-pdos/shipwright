import AsyncTest.LatchRemoveNetwork
import Async.Linkaux.ProofBuilderAux3
import Async.Linkaux.ProofBuilderAux2
import FrameworkTest.LatchMain
import AsyncTest.PayRestriction
import Async.Link.Identity
import Async.Link.AbstractProof
import Async.Embed
import FrameworkTest.Top

open Classical

namespace Async.FrameworkTop

theorem latch_identityOk {Message Nonce : Type} :
    ProofBuilderIdentity.IdentityOk
      (AbstractLatch.spec (Message := Message) (Nonce := Nonce)) := by
  intro crypto codec pcall
  refine ⟨ProofBuilder.relation_eq, fun c => rfl,
    ProofBuilder.queryValidCompatible_eq _, fun _ _ _ => rfl, ?_⟩
  · intro st abs dest ctx l hnl
    refine ⟨rfl, ?_, fun _ => Iff.rfl⟩
    intro id n hid
    have hne : dest ≠ id := by
      rintro rfl
      exact hnl hid
    simp [AbstractLatch.spec, AbstractLatch.nextNode, hne]

def admitsTree {PP N M PC NN O : Type} {S : ProofBuilder.Sig PP PC M}
    (t : ProofBuilder.Tree N NN O S) : ProofBuilder.Tree N NN O S :=
  { t with ImplParamsOk := t.Admits }

theorem admitsTree_ok {PP N M PC NN O : Type} {S : ProofBuilder.Sig PP PC M}
    [DecidableEq M] (t : ProofBuilder.Tree N NN O S)
    (h : ProofBuilderImplementation.Ok t) :
    ProofBuilderImplementation.Ok (admitsTree t) :=
  ⟨h.1, h.2.1, fun crypto addr codec params hp =>
      h.2.2 crypto addr codec params ⟨hp.1.2, hp.2⟩⟩

def paramsDeployment {PP N M PC NN O : Type} {S : ProofBuilder.Sig PP PC M}
    (t : ProofBuilder.Tree N NN O S) :=
  ProofBuilderImplementation.treeToTopLevel (admitsTree t)
    (fun d : List (Option PP) × Runtime.Directory × S.Pub =>
      _root_.ProofBuilder.Params.PublicAt S.toPublic d.2.2 d.1 ∧
        t.Admits d.2.1 d.1)
    (fun _ => true) (·.1) (·.2.1) (·.2.2)

theorem paramsDeployment_statement {PP N M PC NN O : Type}
    {S : ProofBuilder.Sig PP PC M}
    [DecidableEq M] [Nonempty NN] (t : ProofBuilder.Tree N NN O S)
    (h : ProofBuilderImplementation.Ok t) (hc : t.ContextStep = none) :
    ProofBuilderImplementation.TopLevelStatement (paramsDeployment t) :=
  ProofBuilderImplementation.establish_topLevelStatement (admitsTree t)
    (fun d : List (Option PP) × Runtime.Directory × S.Pub =>
      _root_.ProofBuilder.Params.PublicAt S.toPublic d.2.2 d.1 ∧
        t.Admits d.2.1 d.1)
    (fun _ => true) (·.1) (·.2.1) (·.2.2) (admitsTree_ok t h)
    (fun _ _ _ _ hi => hi.1) (fun _ hd _ => hd) hc

def LatchTheorem {Nonce : Type} : Prop :=
  let lt := ProofBuilderImplementation.treeFromLeaf
    (LatchRemoveNetwork.proof (Nonce := Nonce))
  let t3 := ProofBuilderAux3.treeFrom3 lt lt lt
  let tn := ProofBuilderImplementation.treeOverNat LatchMain.pp0 LatchMain.pp lt
  let t2 := ProofBuilderAux2.treeFrom2 t3 tn
  let top := paramsDeployment t2
  let et := ProofBuilderImplementation.treeAddEdge lt
    (ProofBuilderIdentity.identityEdge lt.prog.pp0 lt.spec.ParamsOk lt.spec.vx)
  ProofBuilderImplementation.Ok et ∧
  ProofBuilderImplementation.TopLevelStatement (paramsDeployment et) ∧
  ProofBuilderImplementation.Ok lt ∧
  ProofBuilderImplementation.Ok t3 ∧
  ProofBuilderImplementation.Ok tn ∧
  ProofBuilderImplementation.TopLevelStatement top ∧
  ProgramBuilder.build top.prog =
    (Embed.program (LatchMain.build (Env := Network.Buffer)
        (LazySig := Network.LazySignature)).1,
      Embed.queryHandler (LatchMain.build (Env := Network.Buffer)
        (LazySig := Network.LazySignature)).2)

theorem latch_prog {Nonce : Type} :
    let lt := ProofBuilderImplementation.treeFromLeaf
      (LatchRemoveNetwork.proof (Nonce := Nonce))
    (ProofBuilderAux2.treeFrom2 (ProofBuilderAux3.treeFrom3 lt lt lt)
        (ProofBuilderImplementation.treeOverNat LatchMain.pp0 LatchMain.pp
          lt)).prog =
      Embed.leaf (LatchMain.folded (Env := Network.Buffer)
        (LazySig := Network.LazySignature)) := by
  intro lt
  show ProgramBuilderSum2.fold2 ⟨ProgramBuilderSum3.fold3
      ⟨Embed.leaf _, Embed.leaf _, Embed.leaf _⟩,
    ProgramBuilder.foldNat ⟨_, _, Embed.leaf _⟩⟩ = _
  rw [Embed.fold3_leaf, Embed.foldNat_leaf, Embed.fold2_leaf]
  rfl

theorem latch_proof {Nonce : Type} [Nonempty Nonce] :
    LatchTheorem (Nonce := Nonce) := by
  let lt := ProofBuilderImplementation.treeFromLeaf
      (LatchRemoveNetwork.proof (Nonce := Nonce))
  have hlt : ProofBuilderImplementation.Ok lt :=
    ProofBuilderImplementation.build_leaf _ (LatchRemoveNetwork.proof_ok)
  let t3 := ProofBuilderAux3.treeFrom3 lt lt lt
  have ht3 : ProofBuilderImplementation.Ok t3 :=
    ProofBuilderAux3.build_treeFrom3 lt lt lt hlt hlt hlt
  let tn := ProofBuilderImplementation.treeOverNat LatchMain.pp0 LatchMain.pp lt
  have htn : ProofBuilderImplementation.Ok tn :=
    ProofBuilderImplementation.build_treeOverNat LatchMain.pp0
      LatchMain.pp lt hlt
  let t2 := ProofBuilderAux2.treeFrom2 t3 tn
  have ht2 : ProofBuilderImplementation.Ok t2 :=
    ProofBuilderAux2.build_treeFrom2 t3 tn ht3 htn
  let et := ProofBuilderImplementation.treeAddEdge lt
    (ProofBuilderIdentity.identityEdge lt.prog.pp0 lt.spec.ParamsOk lt.spec.vx)
  have het : ProofBuilderImplementation.Ok et :=
    ProofBuilderIdentity.build_identityEdge lt hlt latch_identityOk rfl
  refine ⟨het, paramsDeployment_statement et het rfl, hlt, ht3, htn,
    paramsDeployment_statement t2 ht2 rfl, ?_⟩
  show ProgramBuilder.build t2.prog = _
  rw [latch_prog, Embed.build_leaf]
  rfl

noncomputable def paymentsTree {N M P Nonce O : Type}
    (t : ProofBuilder.Tree N Nonce O
        (PayRestriction.sig (PayRestriction.PrePrivateCall M P) P M)) :=
  let pt := ProofBuilderImplementation.treeAddEdge t
    (PayRestriction.proof (M := M) (P := P) (Nonce := Nonce))
  let lt := ProofBuilderImplementation.treeFromLeaf
    (LatchRemoveNetwork.proof (Nonce := Nonce))
  ProofBuilderAux2.treeFrom2 pt lt

def PaymentsTheorem {Nonce : Type} : Prop :=
  ∀ {N M P O : Type} [DecidableEq M] (t : ProofBuilder.Tree N Nonce O
        (PayRestriction.sig (PayRestriction.PrePrivateCall M P) P M)),
    ProofBuilderImplementation.Ok t →
    t.spec.vx =
      (PayRestriction.proof (M := M) (P := P) (Nonce := Nonce)).cspec.vx →
    t.spec.ParamsOk = AbstractService.ParamsOk →
    t.ContextStep = none →
    ProofBuilderImplementation.Ok (ProofBuilderImplementation.treeAddEdge t
      (PayRestriction.proof (M := M) (P := P) (Nonce := Nonce))) ∧
    ProofBuilderImplementation.Ok (paymentsTree t) ∧
    ProofBuilderImplementation.TopLevelStatement
      (paramsDeployment (paymentsTree t))

theorem payments_proof {Nonce : Type} [Nonempty Nonce] :
    PaymentsTheorem (Nonce := Nonce) := by
  intro N M P O _ t h1 h2 h3 h4
  have hpt := ProofBuilderImplementation.build_edge t
    (PayRestriction.proof (M := M) (P := P) (Nonce := Nonce)) h1
    (PayRestriction.proof_ok) h2 h3 h4
  have hlt := ProofBuilderImplementation.build_leaf _
      (LatchRemoveNetwork.proof_ok (Nonce := Nonce))
  have hjt := ProofBuilderAux2.build_treeFrom2 _ _ hpt hlt
  exact ⟨hpt, hjt, paramsDeployment_statement _ hjt rfl⟩

def CompiledTheorem : Prop :=
  @ProgramBuilder.build = @ProgramBuilder.buildImpl ∧
  @ProgramBuilder.keyCodec = @ProgramBuilder.keyCodecImpl ∧
  @ProgramBuilder.natInterface = @ProgramBuilder.natInterfaceImpl ∧
  @ProgramBuilder.foldNat = @ProgramBuilder.foldNatImpl ∧
  @JoinProgram.handleKey = @JoinProgram.handleKeyImpl ∧
  @ProgramBuilderSum2.handle2 = @ProgramBuilderSum2.handle2Impl ∧
  @ProgramBuilderSum2.interface2 = @ProgramBuilderSum2.interface2Impl ∧
  @ProgramBuilderSum3.handle3 = @ProgramBuilderSum3.handle3Impl

theorem compiled_proof : CompiledTheorem :=
  ⟨ProgramBuilder.build_eq_impl, ProgramBuilder.keyCodec_eq_impl,
   ProgramBuilder.natInterface_eq_impl, ProgramBuilder.foldNat_eq_impl,
   JoinProgram.handleKey_eq_impl, ProgramBuilderSum2.handle2_eq_impl,
   ProgramBuilderSum2.interface2_eq_impl, ProgramBuilderSum3.handle3_eq_impl⟩

def FrameworkTheorem {Nonce : Type} : Prop :=
  LatchTheorem (Nonce := Nonce) ∧ PaymentsTheorem (Nonce := Nonce) ∧
    _root_.FrameworkTop.CompiledTheorem ∧ CompiledTheorem

theorem framework_proof {Nonce : Type} [Nonempty Nonce] :
    FrameworkTheorem (Nonce := Nonce) :=
  ⟨latch_proof (Nonce := Nonce), payments_proof,
    _root_.FrameworkTop.compiled_proof, compiled_proof⟩

end Async.FrameworkTop
