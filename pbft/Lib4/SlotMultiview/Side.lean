import Lib4.SlotMultiview.Defs
import Framework.Std.Lemmas

open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace SlotMultiviewRestriction

theorem unsealImpl_value (qy : Query) (epoch : Nat)
    (checks : SlotMultiviewAPI.Checks) (pay : ViewProof) :
    SlotMultiviewImplementation.unsealAt qy epoch checks pay () =
      SlotMultiviewAPI.epochUnseal (implCC qy) checks epoch pay := by
  unfold SlotMultiviewImplementation.unsealAt SlotMultiviewAPI.epochUnseal
  rcases hd : EpochProofCodec.decode pay with _ | ep
  · simp [RuntimeLibrary.futureNone]
  · simp only [Option.isNone_some, Bool.false_or, Option.get!_some]
    by_cases he : ep.epoch = epoch
    · simp only [he, ne_eq, not_true_eq_false, ↓reduceIte, bne_self_eq_false]
      obtain ⟨om, hom⟩ : ∃ om, checks.merge epoch ep.cert = om := ⟨_, rfl⟩
      rcases om with _ | md
      · simp only [hom]; simp [RuntimeLibrary.futureNone]
      · simp only [hom]
        by_cases hw : checks.num < md.low ∨ md.limit ≤ checks.num
        · rcases hw with hw | hw <;> simp [hw, RuntimeLibrary.futureNone]
        have hw1 : ¬ checks.num < md.low := fun h => hw (Or.inl h)
        have hw2 : ¬ md.limit ≤ checks.num := fun h => hw (Or.inr h)
        cases hc : checks.checkEpoch epoch ep.cert () <;>
          by_cases hn : checks.num ∈ md.m <;>
          by_cases hr : ep.request.isSome = true <;>
          simp [hw1, hw2, hn, hr, RuntimeLibrary.futureNone,
              Dafny.Map.get_eq_get!, implCC] <;>
          split_ifs <;> simp_all
    · simp [he, RuntimeLibrary.futureNone]

theorem unseal_with_ext (cc : Nat → Nat → ValueCertificate → Option ViewValue)
    (cc' : Nat → Nat → ValueCertificate → Option ViewValue)
    (checks : SlotMultiviewAPI.Checks) (checks' : SlotMultiviewAPI.Checks)
    (epoch : Nat) (pay : ViewProof)
    (h1 : ∀ (ep k : Nat) (c : ValueCertificate), cc ep k c = cc' ep k c)
    (h2 : AbstractSlotMultiview.ChecksEquivalent checks checks') :
    SlotMultiviewAPI.epochUnseal cc checks epoch pay =
      SlotMultiviewAPI.epochUnseal cc' checks' epoch pay := by
  have hcc : cc = cc' :=
      funext fun ep => funext fun k => funext fun c => h1 ep k c
  subst hcc
  obtain ⟨hu, hce, hm, hn⟩ := h2
  simp only [SlotMultiviewAPI.epochUnseal, hu, hce, hm, hn]

theorem implCC_equivalent (qy qy' : Query)
    (h1 : ∀ key : Nat, AbstractEphemeralBroadcast.QueryEquivalence (qy.fn key)
        (qy'.fn key)) :
    ∀ (ep k : Nat) (c : ValueCertificate),
      implCC qy ep k c = implCC qy' ep k c := by
  intro ep k c
  obtain ⟨_, _, hp, hc, _⟩ := h1 ep
  simp only [implCC, SlotMultiviewImplementation.checkCertAt]
  split
  · exact hp c
  · exact hc c

theorem unsealImpl_equivalent (qy qy' : Query) (epoch : Nat)
    (checks checks' : SlotMultiviewAPI.Checks)
    (h1 : ∀ key : Nat, AbstractEphemeralBroadcast.QueryEquivalence
        (qy.fn key) (qy'.fn key))
    (h2 : AbstractSlotMultiview.ChecksEquivalent checks checks') :
    AbstractEphemeralBroadcast.UnsealEquivalence
        (SlotMultiviewImplementation.unsealImpl qy epoch checks)
        (SlotMultiviewImplementation.unsealImpl qy' epoch checks') ∧
    AbstractEphemeralBroadcast.CheckViewProofEquivalence
        (EphemeralBroadcastAPI.checkViewProof
            (SlotMultiviewImplementation.unsealImpl qy epoch checks))
        (EphemeralBroadcastAPI.checkViewProof
          (SlotMultiviewImplementation.unsealImpl qy' epoch checks')) := by
  have hcc := implCC_equivalent qy qy' h1
  have hpay :
      ∀ pay, SlotMultiviewImplementation.unsealAt qy epoch checks pay () =
      SlotMultiviewImplementation.unsealAt qy' epoch checks' pay () := by
    intro pay
    rw [unsealImpl_value, unsealImpl_value]
    exact unseal_with_ext _ _ _ _ _ _ hcc h2
  refine ⟨fun pay => hpay pay, fun pf => ?_⟩
  simp only [AbstractEphemeralBroadcast.CheckViewProofEquivalenceAt,
    EphemeralBroadcastAPI.checkViewProof, EphemeralVoteAPI.checkViewProof,
    RuntimeLibrary.futureOptionBool, SlotMultiviewImplementation.unsealImpl,
      hpay pf]

theorem checksEquivalent_refl (c : SlotMultiviewAPI.Checks) :
    AbstractSlotMultiview.ChecksEquivalent c c :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem checksEquivalent_eq (c c' : SlotMultiviewAPI.Checks)
    (h : AbstractSlotMultiview.ChecksEquivalent c c') : c = c' := by
  obtain ⟨hu, hce, hm, hn⟩ := h
  cases c; cases c'
  simp only at hu hce hm hn
  congr
  · funext pf; ext u : 2; cases u; exact hu pf
  · funext e pf; ext u; cases u; exact hce e pf
  · funext e pf; exact hm e pf

theorem queryEquivalence_eq (qy qy' : SlotMultiviewAPI.Query)
    (h : AbstractSlotMultiview.QueryEquivalence qy qy') : qy = qy' := by
  obtain ⟨hc, hh, hcc, hk, he⟩ := h
  cases qy; cases qy'
  simp only at hc hh hcc hk he
  congr
  · funext c; exact hc c c (checksEquivalent_refl c)
  · funext b; exact hh b
  · funext b; exact hcc b
  · funext e k c; ext u : 2; cases u; exact hk e k c
  · funext c; exact he c c (checksEquivalent_refl c)

theorem queryEquivalence_iff (qy qy' : SlotMultiviewAPI.Query) :
    AbstractSlotMultiview.QueryEquivalence qy qy' ↔ qy = qy' := by
  refine ⟨queryEquivalence_eq qy qy', fun h => ?_⟩
  subst h
  refine ⟨fun c c' hc => ?_, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
      fun c c' hc => ?_⟩
  · rw [checksEquivalent_eq c c' hc]
  · rw [checksEquivalent_eq c c' hc]

theorem side_query_relation :
    Equivalence_.Relation AbstractSlotMultiview.QueryEquivalence := by
  refine ⟨fun x y => ?_, fun x y z h => ?_⟩
  · rw [queryEquivalence_iff, queryEquivalence_iff]; exact eq_comm
  · simp only [queryEquivalence_iff] at h ⊢; exact h.1.trans h.2

theorem side_queryValidCompatible {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) :
    ProofBuilder.QueryValidCompatible AbstractSlotMultiview.QueryEquivalence
      (AbstractSlotMultiview.QueryValid (Private := Private P)
        (Message := Message M) (interpretPrivateCall pcall0 codec) codec) := by
  intro st id evt qy qy' h
  rw [queryEquivalence_eq qy qy' h]

theorem child_queries_equivalent {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (qy qy' : Query)
    (h1 : ProofBuilder.TreeOverNatQueryEquiv
        (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
        (Nonce := Nonce)) qy qy') :
    ∀ key : Nat, AbstractEphemeralBroadcast.QueryEquivalence (qy.fn key)
      (qy'.fn key) := by
  intro key
  exact h1 key

theorem contextMap_equivalent (qy qy' : Query)
    (ctx ctx' : SlotMultiviewAPI.Context) (key : Nat)
    (h1 : ∀ k : Nat, AbstractEphemeralBroadcast.QueryEquivalence
        (qy.fn k) (qy'.fn k))
    (h2 : ctx = ctx') : SlotMultiviewImplementation.contextMap qy ctx key =
      SlotMultiviewImplementation.contextMap qy' ctx' key := by
  subst h2
  have hu := (unsealImpl_equivalent qy qy' key ctx.checks ctx.checks h1
    (checksEquivalent_refl _)).1
  have e : SlotMultiviewImplementation.unsealImpl qy key ctx.checks =
      SlotMultiviewImplementation.unsealImpl qy' key ctx.checks :=
    funext fun pay => RuntimeLibrary.FutureOption.ext (funext fun u => by
      cases u; exact hu pay)
  simp only [SlotMultiviewImplementation.contextMap, e]

theorem side_queryContextCompatible {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option SlotMultiviewAPI.Parameters)) :
    let spec := AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    ProofBuilder.QueryContextCompatible
      codec SlotMultiviewImplementation.context
      (ProofBuilder.TreeOverNatQueryEquiv spec)
      (ProofBuilder.TreeOverNatContextEquiv spec) := by
  intro spec evt ctx qy qy' h
  have hq := child_queries_equivalent pcall0
      (ProofBuilder.mapParams Function_.identity aparams) crypto codec qy qy' h
  refine ⟨rfl, fun key => ?_⟩
  exact contextMap_equivalent qy qy' ctx ctx key hq rfl

theorem side_contextEquivalencePreserved {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option SlotMultiviewAPI.Parameters)) :
    let spec := AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    ProofBuilder.ContextEquivalencePreserved codec
      SlotMultiviewImplementation.context
      (ProofBuilder.TreeOverNatQueryEquiv spec)
      (ProofBuilder.TreeOverNatContextEquiv spec)
      Eq := by
  intro spec evt qy ctx ctx' h
  have hq := child_queries_equivalent pcall0
      (ProofBuilder.mapParams Function_.identity aparams) crypto codec qy qy h.1
  have := h.2
  subst this
  refine ⟨rfl, fun key => ?_⟩
  exact contextMap_equivalent qy qy ctx ctx key hq rfl

theorem commit_certificates_equivalent (qy qy' : Query)
    (h1 : ∀ key : Nat, AbstractEphemeralBroadcast.QueryEquivalence (qy.fn key)
        (qy'.fn key)) :
    ∀ key : Nat, (qy.fn key).getCommitCertificate () =
      (qy'.fn key).getCommitCertificate () := by
  intro key
  exact (h1 key).2.2.2.2.2.2.2

theorem highest_equivalent (qy qy' : Query) (epoch : Nat)
    (h1 : ∀ key : Nat, AbstractEphemeralBroadcast.QueryEquivalence (qy.fn key)
        (qy'.fn key)) : SlotMultiviewImplementation.highestHelper qy epoch =
      SlotMultiviewImplementation.highestHelper qy' epoch ∧
    SlotMultiviewImplementation.commitCertHelper qy epoch =
      SlotMultiviewImplementation.commitCertHelper qy' epoch := by
  induction epoch with
  | zero =>
    have hc := commit_certificates_equivalent qy qy' h1 0
    have hp := (h1 0).2.1
    constructor
    · rw [SlotMultiviewImplementation.highestHelper.eq_1 qy 0,
        SlotMultiviewImplementation.highestHelper.eq_1 qy' 0]
      simp only [hc, hp, dite_true]
    · rw [SlotMultiviewImplementation.commitCertHelper.eq_1 qy 0,
        SlotMultiviewImplementation.commitCertHelper.eq_1 qy' 0]
      simp only [hc, dite_true]
  | succ n ih =>
    have hc := commit_certificates_equivalent qy qy' h1 (n + 1)
    have hp := (h1 (n + 1)).2.1
    constructor
    · rw [SlotMultiviewImplementation.highestHelper.eq_1 qy (n + 1),
        SlotMultiviewImplementation.highestHelper.eq_1 qy' (n + 1)]
      simp only [hc, hp, Nat.add_sub_cancel, ih.1]
    · rw [SlotMultiviewImplementation.commitCertHelper.eq_1 qy (n + 1),
        SlotMultiviewImplementation.commitCertHelper.eq_1 qy' (n + 1)]
      simp only [hc, Nat.add_sub_cancel, ih.2]

theorem side_queryEquivalencePreserved {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option SlotMultiviewAPI.Parameters)) :
    let spec := AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    ProofBuilder.QueryEquivalencePreserved codec
      (ProofBuilder.TreeOverNatQueryEquiv spec)
      AbstractSlotMultiview.QueryEquivalence
      SlotMultiviewImplementation.interface := by
  intro spec evt qy qy' h
  have hq := child_queries_equivalent pcall0
      (ProofBuilder.mapParams Function_.identity aparams) crypto codec qy qy' h
  refine ⟨fun c c' hc => ?_, fun b => (highest_equivalent qy qy' b hq).1,
    fun b => (highest_equivalent qy qy' b hq).2, fun e k c =>
      implCC_equivalent qy qy' hq e k c,
    fun c c' hc => ?_⟩
  · have := checksEquivalent_eq c c' hc
    subst this
    simp only [SlotMultiviewImplementation.interface,
      SlotMultiviewImplementation.nowCommitImpl,
      SlotMultiviewImplementation.nowCommitHelper]
    split
    · split
      next m _ =>
        exact (hq m.1).2.2.2.2.1 _ _
            (unsealImpl_equivalent qy qy' m.1 c c hq hc).2
      · rfl
    · rfl
  · have := checksEquivalent_eq c c' hc
    subst this
    simp only [SlotMultiviewImplementation.interface,
      SlotMultiviewImplementation.nowEnteredImpl,
      SlotMultiviewImplementation.nowEnteredHelper]
    split
    · split
      next m _ =>
        rw [(hq m.1).2.2.2.2.2.1 _ _ _ _
            ⟨(unsealImpl_equivalent qy qy' m.1 c c hq hc).1, rfl⟩]
      · rfl
    · rfl

end SlotMultiviewRestriction
