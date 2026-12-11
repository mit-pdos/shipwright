import Lib4H.HotStuffView.Spec

open Runtime (NodeID Time Event Signature Future)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractHotStuffView

variable {Private Message Nonce : Type}

theorem nextNodeLocal_keeps (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : StateProxy Private) (tr : Transition Private Nonce) :
    (sp.node.lock.isSome = true →
      (nextNodeLocal pcall crypto codec sp tr).lock.isSome = true) ∧
    (sp.node.ccert.isSome = true →
      (nextNodeLocal pcall crypto codec sp tr).ccert.isSome = true) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  all_goals
    unfold nextNodeLocal
    dsimp only
    generalize tr.base = b
    cases b with
    | global g => exact h
    | local_ dest ctx l =>
      dsimp only
      split_ifs <;> (try split) <;> (try split_ifs) <;>
        first | exact h | rfl | (simp_all; done)

theorem nowPrecommit_stores (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (node : Node) (tr : Transition Private Nonce)
    (id : NodeID)
    (check : HotStuffViewAPI.Reads → Option (ValueCertificate × ViewValue))
    (hS : NowPrecommitStores pcall codec st node id
      (EnumeratedNetwork.transitionEvent crypto tr.base) check)
    (r : HotStuffViewAPI.Reads) (hq : (check r).isSome = true)
    (hloc : ∃ ctx l, tr.base = .local_ id ctx l ∧ r.unseal_ = ctx.unseal_) :
    (nextNodeLocal pcall crypto codec (proxy st node) tr).lock.isSome = true ∨
    (nextNodeLocal pcall crypto codec (proxy st node) tr).ccert.isSome =
      true := by
  obtain ⟨ctx, l, hb, hru⟩ := hloc
  have hk := nextNodeLocal_keeps pcall crypto codec (proxy st node) tr
  have hS' := hS r hq
  rw [hru] at hS'
  rcases hS' with hL | hC | hCo | ⟨hP, hNV, hVP, hCx⟩
  · exact Or.inl (hk.1 hL)
  · exact Or.inr (hk.2 hC)
  · right
    unfold nextNodeLocal
    simp only [hb] at hCo ⊢
    rw [if_pos hCo]
    cases l <;> simp_all [EnumeratedNetwork.transitionEvent,
      CommitReceiveTransitionOk]
  · by_cases hc : CommitReceiveTransitionOk codec pcall (proxy st node) id
        (EnumeratedNetwork.transitionEvent crypto tr.base) ctx.unseal_
    · right
      unfold nextNodeLocal
      simp only [hb] at hc ⊢
      rw [if_pos hc]
      cases l <;> simp_all [EnumeratedNetwork.transitionEvent,
        CommitReceiveTransitionOk]
    · left
      have hvp : (nextNodeViewProof pcall crypto (proxy st node) tr).isSome =
          true := by
        unfold nextNodeViewProof
        simp only [hb] at hVP hCx hP ⊢
        cases l <;> simp only [EnumeratedNetwork.transitionEvent] at hVP
        all_goals first
          | exact hVP.elim
          | (by_cases h0 : node.vproof.isSome = true
             · simp [proxy, h0]
             · have h0' : (proxy st node).node.vproof.isSome = false := by
                 simpa [proxy] using h0
               by_cases h2 : InterruptWakeTransitionOk pcall crypto
                   (proxy st node) tr
               · have h2' := h2
                 unfold InterruptWakeTransitionOk at h2'
                 rw [hb] at h2'
                 simp only [h0', h2, ↓reduceIte, Bool.false_eq_true]
                 split
                 · rfl
                 · rename_i hint
                   simp [hint] at h2'
               · simp only [h0', h2, ↓reduceIte, Bool.false_eq_true]
                 rcases hVP with h | h
                 · exact absurd h h0
                 · have := h (decide (¬ NotStopped node ctx))
                   simp only [EnumeratedNetwork.transitionEvent, proxy] at this ⊢
                   split
                   · rfl
                   · rename_i hn
                     obtain ⟨S, hS⟩ : ∃ S, messageViewProof pcall ctx.unseal_ S
                         st.extra.priv id _ _ = none := ⟨_, hn⟩
                     have hx := h S
                     try simp only [EnumeratedNetwork.transitionEvent] at hx
                     rw [hS] at hx
                     cases hx)
      unfold nextNodeLocal
      cases l
      all_goals
        try (simp only [hb, EnumeratedNetwork.transitionEvent] at hVP; done)
      simp only [hb, EnumeratedNetwork.transitionEvent] at hc hP hNV hCx ⊢
      have hP' := hP
      unfold PrecommitReceiveTransitionOk at hP'
      obtain ⟨-, hsend, hlock, -, hrcv, -⟩ := hP'
      rw [if_neg hc, if_pos, if_pos]
      all_goals first
        | (simp [setCertificateView, hrcv]; done)
        | exact ⟨trivial, hvp, hP, hNV _ _⟩
        | exact ⟨hvp, hP, hNV _ _⟩
        | (refine ⟨hlock, hsend, ?_, hCx.1⟩
           by_cases hm : NextCheckCertificateValid pcall (proxy st node).extra.priv
               tr.abs.priv
           · rw [if_pos hm, ← hm.2.1]
             all_goals (erw [hCx.1]; try erw [hCx.2]; try rfl; try simp)
             all_goals exact Option.isSome_some
           · rw [if_neg hm]
             erw [hCx.1]; try erw [hCx.2]; try rfl)

end AbstractHotStuffView
