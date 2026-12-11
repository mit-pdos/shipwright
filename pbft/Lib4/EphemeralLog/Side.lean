import Lib4.EphemeralLog.Measure

open Runtime (Event)
open ProtocolDefinitions (SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace EphemeralLogRestriction

theorem mapParams_identity (l : List (Option EphemeralLogAPI.Parameters)) :
    ProofBuilder.mapParams Function_.identity l = l := by
  unfold ProofBuilder.mapParams Dafny.Seq.gen
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_ofFn]
  cases l[i] <;> rfl

theorem computeParams_pp (l : List (Option EphemeralLogAPI.Parameters))
    (k : Nat) :
    JoinNetwork.computeParams l EphemeralLogImplementation.pp k = l := by
  unfold JoinNetwork.computeParams Dafny.Seq.gen
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_ofFn]
  cases l[i] <;> rfl

theorem param_refinement {M P Nonce : Type}
    (aparams : List (Option EphemeralLogAPI.Parameters))
    (h : (proof (M := M) (P := P) (Nonce := Nonce)).aspec.ParamsOk aparams) :
    (proof (M := M) (P := P) (Nonce := Nonce)).cspec.ParamsOk
      (ProofBuilder.mapParams (proof (M := M) (P := P) (Nonce := Nonce)).prog.pp
        aparams) := by
  show ProofBuilder.TreeOverNatParamsOk
    (ProofBuilder.Params.Agree
        (fun p : EphemeralBroadcastAPI.Parameters => p.toPublicParameters))
    EphemeralLogImplementation.pp
      (ProofBuilder.mapParams Function_.identity aparams)
  intro k
  rw [mapParams_identity, computeParams_pp]
  exact h

def Traverses {M P Nonce : Type} (pcall : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) : Prop :=
  let spec := AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
    (Nonce := Nonce)
  let cparams := ProofBuilder.mapParams Function_.identity aparams

  ProofBuilder.TransparentSemiReducedConditions crypto codec
    (refinement pcall aparams crypto)
    EphemeralLogImplementation.context
    EphemeralLogImplementation.interface cparams aparams
    (ProofBuilder.treeOverNatVertex EphemeralLogImplementation.pp spec) pcall
    AbstractEphemeralLog.spec (interpretPrivateCall pcall)
    (ProofBuilder.treeOverNatContextStep spec
      AbstractEphemeralBroadcast.contextStep)
    AbstractEphemeralLog.contextStep

theorem unsealEquivalence_refl (unseal_ : EphemeralLogAPI.UnsealQ) :
    AbstractEphemeralLog.UnsealEquivalence unseal_ unseal_ := by
  intro pay; rfl

theorem unsealEquivalence_eq {unseal_ unseal' : EphemeralLogAPI.UnsealQ}
    (h : AbstractEphemeralLog.UnsealEquivalence unseal_ unseal') :
      unseal_ = unseal' := by
  funext pay; ext u : 2
  cases u
  exact h pay

theorem queryEquivalence_eq {qy qy' : EphemeralLogAPI.Query}
    (h : AbstractEphemeralLog.QueryEquivalence qy qy') : qy = qy' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases qy; cases qy'
  simp only [EphemeralLogAPI.Query.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext u; cases u; exact h1
  · funext u; cases u; exact h2
  · funext c; ext u : 2; cases u; exact h3 c
  · funext u; exact h4 u u (unsealEquivalence_refl u)
  · funext u ok; exact h5 u u ok ok ⟨unsealEquivalence_refl u, rfl⟩

theorem queryEquivalence_refl (qy : EphemeralLogAPI.Query) :
    AbstractEphemeralLog.QueryEquivalence qy qy := by
  refine ⟨rfl, rfl, fun _ => rfl, ?_, ?_⟩
  · intro u u' hu; rw [unsealEquivalence_eq hu]
  · intro u u' ok ok' ⟨hu, hok⟩
    rw [unsealEquivalence_eq hu]
    have : ok = ok' := by ext x; cases x; exact hok
    rw [this]

theorem queryEquivalence_symmetric (qy : EphemeralLogAPI.Query)
    (qy' : EphemeralLogAPI.Query)
    (h : AbstractEphemeralLog.QueryEquivalence qy qy') :
    AbstractEphemeralLog.QueryEquivalence qy' qy := by
  rw [queryEquivalence_eq h]; exact queryEquivalence_refl qy'

theorem queryEquivalence_transitive (qy : EphemeralLogAPI.Query)
    (qy' : EphemeralLogAPI.Query) (qy'' : EphemeralLogAPI.Query)
    (h1 : AbstractEphemeralLog.QueryEquivalence qy qy')
    (h2 : AbstractEphemeralLog.QueryEquivalence qy' qy'') :
    AbstractEphemeralLog.QueryEquivalence qy qy'' := by
  rw [queryEquivalence_eq h1]; exact h2

theorem side_query_relation :
    Equivalence_.Relation AbstractEphemeralLog.QueryEquivalence := by
  refine ⟨fun x y =>
      ⟨queryEquivalence_symmetric x y, queryEquivalence_symmetric y x⟩, ?_⟩
  intro x y z ⟨h1, h2⟩
  exact queryEquivalence_transitive x y z h1 h2

theorem side_queryValidCompatible {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) :
    ProofBuilder.QueryValidCompatible AbstractEphemeralLog.QueryEquivalence
      (AbstractEphemeralLog.QueryValid (Private := Private P)
        (Message := Message M) (interpretPrivateCall pcall0 codec) codec) := by
  intro st id evt qy qy' h
  rw [queryEquivalence_eq h]

theorem side_queryContextCompatible {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) :
    let spec := AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    ProofBuilder.QueryContextCompatible codec EphemeralLogImplementation.context
      (ProofBuilder.TreeOverNatQueryEquiv spec)
      (ProofBuilder.TreeOverNatContextEquiv spec) := by
  intro spec evt ctx qy qy' _
  exact ⟨rfl, fun k => rfl⟩

theorem get_prepare_certificate_equivalence (qy : Query) (qy' : Query)
    (num : SeqNum) (budget : Nat)
    (h : ∀ key : Nat, AbstractEphemeralBroadcast.QueryEquivalence (qy.fn key)
        (qy'.fn key)) :
    EphemeralLogImplementation.getPrepareCertificateHelper qy num budget =
      EphemeralLogImplementation.getPrepareCertificateHelper qy'
        num budget := by
  induction budget generalizing num with
  | zero =>
    rw [EphemeralLogImplementation.getPrepareCertificateHelper.eq_def qy num,
      EphemeralLogImplementation.getPrepareCertificateHelper.eq_def qy' num]
    rfl
  | succ b ih =>
    rw [EphemeralLogImplementation.getPrepareCertificateHelper.eq_def qy num,
      EphemeralLogImplementation.getPrepareCertificateHelper.eq_def qy' num]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [ih (num+1), (h num).2.1]

theorem next_unused_equivalence (qy : Query) (qy' : Query)
    (num : SeqNum) (budget : Nat)
    (h : ∀ key : Nat, AbstractEphemeralBroadcast.QueryEquivalence (qy.fn key)
        (qy'.fn key)) :
    EphemeralLogImplementation.nextUnusedHelper qy num budget =
      EphemeralLogImplementation.nextUnusedHelper qy' num budget := by
  induction budget generalizing num with
  | zero =>
    rw [EphemeralLogImplementation.nextUnusedHelper.eq_def qy num,
      EphemeralLogImplementation.nextUnusedHelper.eq_def qy' num]
    rfl
  | succ b ih =>
    rw [EphemeralLogImplementation.nextUnusedHelper.eq_def qy num,
      EphemeralLogImplementation.nextUnusedHelper.eq_def qy' num]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [ih (num+1), (h num).2.2.2.2.2.2.1]

theorem side_next_unused_equivalence {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M))
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (evt : Event) (qy : Query) (qy' : Query)
    (h : ∀ key : Nat, AbstractEphemeralBroadcast.QueryEquivalence (qy.fn key)
        (qy'.fn key)) :
    (EphemeralLogImplementation.interface codec evt qy).nextUnused () =
      (EphemeralLogImplementation.interface codec evt qy').nextUnused () :=
  next_unused_equivalence qy qy' 0 EphemeralLogAPI.logWindow h

theorem side_queryEquivalencePreserved {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) :
    let spec := AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    ProofBuilder.QueryEquivalencePreserved codec
      (ProofBuilder.TreeOverNatQueryEquiv spec)
      AbstractEphemeralLog.QueryEquivalence
      EphemeralLogImplementation.interface := by
  intro spec evt qy qy' heq
  have hk : ∀ key : Nat,
      AbstractEphemeralBroadcast.QueryEquivalence (qy.fn key) (qy'.fn key) :=
        fun key => heq key
  refine ⟨side_next_unused_equivalence pcall0 codec
    (ProofBuilder.mapParams Function_.identity aparams) evt qy qy' hk,
    get_prepare_certificate_equivalence qy qy' 0 EphemeralLogAPI.logWindow
      hk, ?_, ?_, ?_⟩
  · intro cert
    show EphemeralLogImplementation.checkPrepareCertificateHelper
      codec qy cert () =
      EphemeralLogImplementation.checkPrepareCertificateHelper codec qy' cert ()
    unfold EphemeralLogImplementation.checkPrepareCertificateHelper
    simp only [RuntimeLibrary.FutureOption.get_ite]
    split
    · exact (hk _).2.2.1 cert
    · rfl
  · intro u u' hu
    rw [← unsealEquivalence_eq hu]
    have hc :
        ∀ k, (qy.fn k).nowCommit (EphemeralBroadcastAPI.checkViewProof u) =
        (qy'.fn k).nowCommit (EphemeralBroadcastAPI.checkViewProof u) :=
      fun k => (hk k).2.2.2.2.1 _ _ (fun _ => rfl)
    show EphemeralLogImplementation.nowCommitHelper codec evt qy u =
      EphemeralLogImplementation.nowCommitHelper codec evt qy' u
    unfold EphemeralLogImplementation.nowCommitHelper
    simp only [hc]
  · intro u u' ok ok' ⟨hu, hok⟩
    rw [← unsealEquivalence_eq hu]
    have hok' : ok = ok' := by ext x; cases x; exact hok
    rw [← hok']
    have hc : ∀ k, (qy.fn k).nowEnterView u ok = (qy'.fn k).nowEnterView u ok :=
      fun k => (hk k).2.2.2.2.2.1 _ _ _ _ ⟨fun _ => rfl, rfl⟩
    show EphemeralLogImplementation.nowEnterViewHelper codec evt qy u ok =
      EphemeralLogImplementation.nowEnterViewHelper codec evt qy' u ok
    unfold EphemeralLogImplementation.nowEnterViewHelper
    simp only [hc]

theorem side_contextEquivalencePreserved {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option EphemeralLogAPI.Parameters)) :
    let spec := AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    ProofBuilder.ContextEquivalencePreserved codec
      EphemeralLogImplementation.context
      (ProofBuilder.TreeOverNatQueryEquiv spec)
      (ProofBuilder.TreeOverNatContextEquiv spec)
      Eq := by
  intro spec evt qy ctx ctx' h
  obtain ⟨-, hctx⟩ := h
  subst hctx
  exact ⟨rfl, fun k => rfl⟩

end EphemeralLogRestriction
