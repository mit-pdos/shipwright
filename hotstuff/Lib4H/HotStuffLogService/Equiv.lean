import Lib4H.HotStuffLogService.Defs

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)

namespace HotStuffLogServiceRestriction

theorem readsEquivalence_refl (r : ChainAPI.Reads) :
    AbstractChain.ReadsEquivalence r r :=
  ⟨rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩

theorem chainContextEquivalence_refl (c : ChainAPI.Context) :
    AbstractChain.ContextEquivalence c c :=
  ⟨rfl, readsEquivalence_refl _⟩

theorem chainQuery_eq_of_eqv {q q' : ChainAPI.Query}
    (h : AbstractChain.QueryEquivalence q q') : q = q' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hr := fun r => h1 r r (readsEquivalence_refl r)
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

theorem query_eq_of_eqv {M CS P1 P2 Nonce : Type} {q q' : Query}
    (h : (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).Eqvqy q q') : q = q' := by
  obtain ⟨⟨hch, hcs⟩, hcl⟩ := h
  obtain ⟨⟨ch, cs⟩, cl⟩ := q
  obtain ⟨⟨ch', cs'⟩, cl'⟩ := q'
  have hch' : ch = ch' := chainQuery_eq_of_eqv hch
  change cs = cs' at hcs
  change cl = cl' at hcl
  subst hch' hcs hcl
  rfl

theorem eqvctx_refl {M CS P1 P2 Nonce : Type} (c : Context) :
    (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).Eqvctx c c :=
  ⟨⟨chainContextEquivalence_refl _, (rfl : c.first.second = _)⟩,
    (rfl : c.second = _)⟩

theorem ctxCompat {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M CS CL)) :
    ProofBuilder.QueryContextCompatible codec
      (HotStuffLogServiceImplementation.context wf)
      (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Eqvqy
      (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Eqvctx := by
  intro evt ctx qy qy' h
  rw [query_eq_of_eqv h]
  exact eqvctx_refl _

theorem qyPreserved {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M CS CL)) :
    ProofBuilder.QueryEquivalencePreserved codec
      (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Eqvqy
      (aVx (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce) wf).Eqvqy
      (HotStuffLogServiceImplementation.interface wf) := by
  intro evt qy qy' h
  rw [query_eq_of_eqv h]
  rfl

theorem ctxPreserved {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M CS CL)) :
    ProofBuilder.ContextEquivalencePreserved codec
      (HotStuffLogServiceImplementation.context wf)
      (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Eqvqy
      (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Eqvctx
      (aVx (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce) wf).Eqvctx := by
  intro evt qy ctx ctx' ⟨_, h⟩
  have h' : ctx = ctx' := h
  subst h'
  exact eqvctx_refl _

end HotStuffLogServiceRestriction
