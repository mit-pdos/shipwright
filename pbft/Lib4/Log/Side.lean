import Lib4.Log.Defs

open ProtocolDefinitions (SeqNum ViewValue)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogRestriction

theorem mapParams_identity (l : List (Option LogAPI.Parameters)) :
    ProofBuilder.mapParams Function_.identity l = l := by
  unfold ProofBuilder.mapParams Dafny.Seq.gen
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_ofFn]
  cases l[i] <;> rfl

theorem computeParams_pp (l : List (Option LogAPI.Parameters)) (k : Nat) :
    JoinNetwork.computeParams l LogImplementation.pp k = l := by
  unfold JoinNetwork.computeParams Dafny.Seq.gen
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_ofFn]
  cases l[i] <;> rfl

theorem param_refinement {M P Nonce : Type}
    (aparams : List (Option LogAPI.Parameters))
    (h1 : (proof (M := M) (P := P) (Nonce := Nonce)).aspec.ParamsOk aparams) :
    (proof (M := M) (P := P) (Nonce := Nonce)).cspec.ParamsOk
      (ProofBuilder.mapParams (proof (M := M) (P := P) (Nonce := Nonce)).prog.pp
        aparams) := by
  show ProofBuilder.TreeOverNatParamsOk
    (ProofBuilder.Params.Agree SlotMultiviewAPI.Parameters.toPublicParameters)
    LogImplementation.pp (ProofBuilder.mapParams Function_.identity aparams)
  intro k
  rw [mapParams_identity, computeParams_pp]
  exact h1

theorem checksEquivalent_refl (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ)
    (m : LogAPI.MergeQ) : AbstractLog.ChecksEquivalent u c m u c m :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem checksEquivalent_eq {u : LogAPI.UnsealQ} {c : LogAPI.CheckEpochQ}
    {m : LogAPI.MergeQ}
    {u' : LogAPI.UnsealQ} {c' : LogAPI.CheckEpochQ} {m' : LogAPI.MergeQ}
    (h : AbstractLog.ChecksEquivalent u c m u' c' m') : u = u' ∧
      c = c' ∧ m = m' := by
  obtain ⟨a, b, d⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · funext x; ext y : 2; cases y; exact a x
  · funext x y; ext z; cases z; exact b x y
  · funext x y; exact d x y

theorem queryEquivalence_eq {qy qy' : LogAPI.Query}
    (h : AbstractLog.QueryEquivalence qy qy') : qy = qy' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases qy; cases qy'
  simp only [LogAPI.Query.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext u c m; exact h1 u c m u c m (checksEquivalent_refl u c m)
  · funext lo hi b; exact h2 lo hi b
  · funext n b; exact h3 n b
  · funext n e k cert; ext x : 2; cases x; exact h4 n e k cert
  · funext u c m; exact h5 u c m u c m (checksEquivalent_refl u c m)

theorem queryEquivalence_refl (qy : LogAPI.Query) :
    AbstractLog.QueryEquivalence qy qy := by
  refine ⟨?_, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, ?_⟩
  · intro u c m u' c' m' h
    obtain ⟨rfl, rfl, rfl⟩ := checksEquivalent_eq h; rfl
  · intro u c m u' c' m' h
    obtain ⟨rfl, rfl, rfl⟩ := checksEquivalent_eq h; rfl

theorem queryEquivalence_symmetric (qy : LogAPI.Query) (qy' : LogAPI.Query)
    (h1 : AbstractLog.QueryEquivalence qy qy') :
    AbstractLog.QueryEquivalence qy' qy := by
  rw [queryEquivalence_eq h1]; exact queryEquivalence_refl qy'

theorem queryEquivalence_transitive (qy : LogAPI.Query) (qy' : LogAPI.Query)
    (qy'' : LogAPI.Query) (h1 : AbstractLog.QueryEquivalence qy qy')
    (h2 : AbstractLog.QueryEquivalence qy' qy'') :
    AbstractLog.QueryEquivalence qy qy'' := by
  rw [queryEquivalence_eq h1]; exact h2

theorem side_query_relation :
    Equivalence_.Relation AbstractLog.QueryEquivalence := by
  refine ⟨fun x y =>
      ⟨queryEquivalence_symmetric x y, queryEquivalence_symmetric y x⟩, ?_⟩
  intro x y z ⟨h1, h2⟩
  exact queryEquivalence_transitive x y z h1 h2

theorem side_queryValidCompatible {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) :
    ProofBuilder.QueryValidCompatible AbstractLog.QueryEquivalence
      (AbstractLog.QueryValid (Private := Private P) (M := M)
        (interpretPrivateCall pcall0 codec) codec) := by
  intro st id evt qy qy' h
  rw [queryEquivalence_eq h]

theorem slot_queries_equivalent {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (qy : Query) (qy' : Query) (h1 : ProofBuilder.TreeOverNatQueryEquiv
      (AbstractSlotMultiview.spec (Private := P) (Message := M)
      (Nonce := Nonce)) qy qy') :
    ∀ key : Nat, AbstractSlotMultiview.QueryEquivalence (qy.fn key)
      (qy'.fn key) := by
  intro key
  have := h1 key
  simp only [ProofBuilder.TreeOverNatQueryEquivAt] at this
  exact this

theorem side_queryContextCompatible {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option LogAPI.Parameters)) :
    let spec := AbstractSlotMultiview.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    ProofBuilder.QueryContextCompatible codec LogImplementation.context
      (ProofBuilder.TreeOverNatQueryEquiv spec)
      (ProofBuilder.TreeOverNatContextEquiv spec) := by
  intro spec evt ctx qy qy' _
  exact ⟨rfl, fun k => rfl⟩

theorem summary_equivalence (qy : Query) (qy' : Query) (num : SeqNum)
    (hi : SeqNum) (bound : Nat)
    (h1 : ∀ key : Nat, (qy.fn key).highest bound = (qy'.fn key).highest bound) :
    LogImplementation.summaryHelper qy num hi bound =
      LogImplementation.summaryHelper qy' num hi bound := by
  suffices hs : ∀ (d n : Nat), @HSub.hSub Nat Nat Nat _ (hi + 1) n = d →
      LogImplementation.summaryHelper qy n hi bound =
        LogImplementation.summaryHelper qy' n hi bound from hs _ num rfl
  intro d
  induction d with
  | zero =>
    intro n hd
    have hn : n > hi := by unfold SeqNum at *; omega
    rw [LogImplementation.summaryHelper.eq_def qy,
        LogImplementation.summaryHelper.eq_def qy']
    simp only [hn, ↓reduceDIte]
  | succ d ih =>
    intro n hd
    have hn : ¬ n > hi := by unfold SeqNum at *; omega
    rw [LogImplementation.summaryHelper.eq_def qy,
        LogImplementation.summaryHelper.eq_def qy']
    simp only [hn, ↓reduceDIte]
    rw [h1 n, ih (n + 1) (by unfold SeqNum at *; omega)]

theorem slot_queryEquivalence_eq {qy qy' : SlotMultiviewAPI.Query}
    (h : AbstractSlotMultiview.QueryEquivalence qy qy') : qy = qy' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hr : ∀ c :
      SlotMultiviewAPI.Checks, AbstractSlotMultiview.ChecksEquivalent c c :=
    fun _ => ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  cases qy; cases qy'
  simp only [SlotMultiviewAPI.Query.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext c; exact h1 c c (hr c)
  · funext b; exact h2 b
  · funext b; exact h3 b
  · funext e k cert; ext x : 2; cases x; exact h4 e k cert
  · funext c; exact h5 c c (hr c)

theorem side_queryEquivalencePreserved {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option LogAPI.Parameters)) :
    let spec := AbstractSlotMultiview.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    ProofBuilder.QueryEquivalencePreserved codec
      (ProofBuilder.TreeOverNatQueryEquiv spec)
      AbstractLog.QueryEquivalence
      LogImplementation.interface := by
  intro spec evt qy qy' h
  have hfn : qy.fn = qy'.fn := by
    funext key
    exact slot_queryEquivalence_eq
        (slot_queries_equivalent pcall0
            (ProofBuilder.mapParams Function_.identity aparams) crypto
            codec qy qy' h key)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u c m u' c' m' hc
    obtain ⟨rfl, rfl, rfl⟩ := checksEquivalent_eq hc
    show LogImplementation.nowCommitHelper codec evt qy u c m =
      LogImplementation.nowCommitHelper codec evt qy' u c m
    unfold LogImplementation.nowCommitHelper
    rw [hfn]
  · intro lo hi bound
    exact summary_equivalence qy qy' lo hi bound (fun key => by rw [hfn])
  · intro num bound
    show (qy.fn num).commitCert bound = (qy'.fn num).commitCert bound
    rw [hfn]
  · intro num e kind cert
    show (qy.fn num).checkCert e kind cert () =
        (qy'.fn num).checkCert e kind cert ()
    rw [hfn]
  · intro u c m u' c' m' hc
    obtain ⟨rfl, rfl, rfl⟩ := checksEquivalent_eq hc
    show LogImplementation.nowEnteredHelper codec evt qy u c m =
      LogImplementation.nowEnteredHelper codec evt qy' u c m
    unfold LogImplementation.nowEnteredHelper
    rw [hfn]

theorem side_contextEquivalencePreserved {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option LogAPI.Parameters)) :
    let spec := AbstractSlotMultiview.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    ProofBuilder.ContextEquivalencePreserved codec LogImplementation.context
      (ProofBuilder.TreeOverNatQueryEquiv spec)
      (ProofBuilder.TreeOverNatContextEquiv spec)
      Eq := by
  intro spec evt qy ctx ctx' h
  obtain ⟨-, hctx⟩ := h
  subst hctx
  exact ⟨rfl, fun k => rfl⟩

end LogRestriction
