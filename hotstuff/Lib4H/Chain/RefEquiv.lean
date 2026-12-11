import Lib4H.Chain.RefParams
import Framework.Link.AbstractProof

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)

namespace ChainRestriction

theorem viewReadsEquivalence_refl (r : HotStuffViewAPI.Reads) :
    AbstractHotStuffView.ReadsEquivalence r r :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, rfl, rfl, fun _ => rfl⟩

theorem viewContextEquivalence_refl (c : HotStuffViewAPI.Context) :
    AbstractHotStuffView.ContextEquivalence c c :=
  ⟨rfl, viewReadsEquivalence_refl _⟩

theorem viewQuery_eq_of_eqv {q q' : HotStuffViewAPI.Query}
    (h : AbstractHotStuffView.QueryEquivalence q q') : q = q' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hr := fun r => h1 r r (viewReadsEquivalence_refl r)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := q
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := q'
  simp only at hr h2 h3 h4
  have e1 : a1 = b1 := funext fun r => (hr r).1
  have e2 : a2 = b2 := funext fun r => (hr r).2.1
  have e3 : a3 = b3 := funext fun r => (hr r).2.2.1
  have e4 : a4 = b4 := funext fun r => (hr r).2.2.2.1
  have e5 : a5 = b5 := funext fun r => funext fun pf =>
    RuntimeLibrary.FutureOption.ext <| funext fun _ => (hr r).2.2.2.2.1 pf
  have e8 : a8 = b8 := funext fun r => (hr r).2.2.2.2.2.1
  have e9 : a9 = b9 := funext fun r => (hr r).2.2.2.2.2.2
  have e6 : a6 = b6 := funext fun c =>
    RuntimeLibrary.FutureOption.ext <| funext fun _ => h2 c
  have e7 : a7 = b7 := funext fun c =>
    RuntimeLibrary.FutureOption.ext <| funext fun _ => h3 c
  have e10 : a10 = b10 := Runtime.Future.ext <| funext fun _ => h4
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  rfl

theorem natQuery_fn_eq {M P Nonce : Type} {qy qy' : Query}
    (h : (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Eqvqy qy qy') :
    qy.fn = qy'.fn :=
  funext fun k => viewQuery_eq_of_eqv (h k)

theorem childEqvctx_refl {M P Nonce : Type} (c : Context) :
    (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Eqvctx c c :=
  ⟨rfl, fun _ => viewContextEquivalence_refl _⟩

theorem context_congr {M : Type} (codec : Codec.Bytes (View × M))
    (evt : Runtime.Event) {qy qy' : Query} (h : qy.fn = qy'.fn)
    (ctx : ChainAPI.Context) :
    ChainImplementation.context codec evt qy ctx =
      ChainImplementation.context codec evt qy' ctx := by
  obtain ⟨f, d⟩ := qy
  obtain ⟨f', d'⟩ := qy'
  simp only at h
  subst h
  rfl

theorem interface_congr {M : Type} (codec : Codec.Bytes (View × M))
    (evt : Runtime.Event) {qy qy' : Query} (h : qy.fn = qy'.fn) :
    ChainImplementation.interface codec evt qy =
      ChainImplementation.interface codec evt qy' := by
  obtain ⟨f, d⟩ := qy
  obtain ⟨f', d'⟩ := qy'
  simp only at h
  subst h
  rfl

theorem chainReadsEquivalence_refl (r : ChainAPI.Reads) :
    AbstractChain.ReadsEquivalence r r :=
  ⟨rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩

theorem chainReads_eq {r r' : ChainAPI.Reads}
    (h : AbstractChain.ReadsEquivalence r r') : r = r' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := r
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := r'
  simp only at h1 h2 h3 h4 h5 h6 h7
  have e1 : a1 = b1 := funext fun _ => h1
  have e2 : a2 = b2 := funext h2
  have e3 : a3 = b3 := funext fun _ => h3
  have e4 : a4 = b4 := funext fun _ => h4
  have e5 : a5 = b5 := funext fun rq =>
    RuntimeLibrary.FutureOption.ext <| funext fun _ => h5 rq
  have e6 : a6 = b6 := funext fun _ => h6
  have e7 : a7 = b7 := funext fun _ => h7
  subst e1 e2 e3 e4 e5 e6 e7
  rfl

theorem chainContext_eq {c c' : ChainAPI.Context}
    (h : AbstractChain.ContextEquivalence c c') : c = c' := by
  obtain ⟨h1, h2⟩ := h
  have hr := chainReads_eq h2
  obtain ⟨r, i⟩ := c
  obtain ⟨r', i'⟩ := c'
  simp only at h1 hr
  have hi : i = i' := funext fun _ => h1
  subst hr hi
  rfl

theorem chainQuery_eq_of_eqv {q q' : ChainAPI.Query}
    (h : AbstractChain.QueryEquivalence q q') : q = q' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hr := fun r => h1 r r (chainReadsEquivalence_refl r)
  cases q
  cases q'
  simp only at hr h2 h3 h4
  congr 1
  · exact funext fun r => (hr r).1
  · exact funext fun r => (hr r).2.1
  · exact funext fun r => (hr r).2.2.1
  · exact funext fun r => (hr r).2.2.2.1
  · exact funext fun r => (hr r).2.2.2.2.1
  · exact funext fun r => (hr r).2.2.2.2.2
  · exact funext fun w => funext fun p =>
      Runtime.Future.ext <| funext fun u => h2 w p
  · exact funext fun w => funext fun p =>
      RuntimeLibrary.FutureOption.ext <| funext fun u => h3 w p
  · exact funext fun c =>
      RuntimeLibrary.FutureOption.ext <| funext fun u => h4 c

theorem chainQueryEquivalence_refl (q : ChainAPI.Query) :
    AbstractChain.QueryEquivalence q q := by
  refine ⟨fun r r' hr => ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  rw [chainReads_eq hr]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem aEqvqy_relation :
    Equivalence_.Relation AbstractChain.QueryEquivalence := by
  refine ⟨fun x y => ⟨fun h => ?_, fun h => ?_⟩, fun x y z ⟨h1, h2⟩ => ?_⟩
  · rw [chainQuery_eq_of_eqv h]; exact chainQueryEquivalence_refl _
  · rw [chainQuery_eq_of_eqv h]; exact chainQueryEquivalence_refl _
  · rw [chainQuery_eq_of_eqv h1, chainQuery_eq_of_eqv h2]
    exact chainQueryEquivalence_refl _

theorem aQueryValidCompatible {M P Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (apcall : Codec.Bytes (View × M) → AbstractChain.PrivateCall (Private P)) :
    ProofBuilder.QueryValidCompatible
      (AbstractChain.proofSpec (Private := Private P) (Message := View × M)
        (Nonce := Nonce)).vx.Eqvqy
      ((AbstractChain.proofSpec (Private := Private P) (Message := View × M)
        (Nonce := Nonce)).vx.Qyp crypto codec apcall) := by
  intro st id evt qy qy' h
  have h' : qy = qy' := chainQuery_eq_of_eqv h
  subst h'
  exact Iff.rfl

theorem ctxCompat {M P Nonce : Type} (codec : Codec.Bytes (View × M)) :
    ProofBuilder.QueryContextCompatible codec ChainImplementation.context
      (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Eqvqy
      (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Eqvctx := by
  intro evt ctx qy qy' h
  show (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Eqvctx
    (ChainImplementation.context codec evt qy ctx)
    (ChainImplementation.context codec evt qy' ctx)
  rw [context_congr codec evt (natQuery_fn_eq h)]
  exact childEqvctx_refl _

theorem qyPreserved {M P Nonce : Type} (codec : Codec.Bytes (View × M)) :
    ProofBuilder.QueryEquivalencePreserved codec
      (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Eqvqy
      (AbstractChain.proofSpec (Private := Private P) (Message := View × M)
        (Nonce := Nonce)).vx.Eqvqy
      ChainImplementation.interface := by
  intro evt qy qy' h
  show AbstractChain.QueryEquivalence
    (ChainImplementation.interface codec evt qy)
    (ChainImplementation.interface codec evt qy')
  rw [interface_congr codec evt (natQuery_fn_eq h)]
  exact chainQueryEquivalence_refl _

theorem ctxPreserved {M P Nonce : Type} (codec : Codec.Bytes (View × M)) :
    ProofBuilder.ContextEquivalencePreserved codec ChainImplementation.context
      (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Eqvqy
      (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Eqvctx
      (AbstractChain.proofSpec (Private := Private P) (Message := View × M)
        (Nonce := Nonce)).vx.Eqvctx := by
  intro evt qy ctx ctx' ⟨_, h⟩
  have h' : ctx = ctx' := chainContext_eq h
  subst h'
  exact childEqvctx_refl _

end ChainRestriction
