import Lib4.Payments.Spec

open Runtime (NodeID PublicKey Event Signature)
open ProtocolDefinitions (Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractPayments

variable {Private Message Nonce : Type}

theorem apply_conserves (dir : Runtime.Members) (st : State Private)
    (ledger : Ledger) (src : PublicKey) (txn : PaymentsAPI.Transaction)
    (h : (apply dir st ledger src txn).isSome = true) :
    PaymentsAPI.total ((apply dir st ledger src txn).get h).balances =
      PaymentsAPI.total ledger.balances := by
  have key : ∀ l, apply dir st ledger src txn = some l →
      PaymentsAPI.total l.balances = PaymentsAPI.total ledger.balances := by
    intro l hl
    unfold apply at hl
    split at hl
    · split_ifs at hl
      dsimp only at hl
      split_ifs at hl
      all_goals
        split at hl
        all_goals
          cases hl
          exact (PaymentsAPI.total_stable _ _ _).symm
    · cases hl
  exact key _ (Option.some_get h).symm

theorem batch_conserves (dir : Runtime.Members) (st : State Private)
    (ledger : Ledger) (batch : List (PublicKey × PaymentsAPI.Transaction))
    (h : (applyBatch dir st ledger batch).isSome = true) :
    PaymentsAPI.total ((applyBatch dir st ledger batch).get h).balances =
      PaymentsAPI.total ledger.balances := by
  have key : ∀ (n : Nat) (ledger : Ledger)
      (batch : List (PublicKey × PaymentsAPI.Transaction)),
      batch.length = n → ∀ l, applyBatch dir st ledger batch = some l →
      PaymentsAPI.total l.balances = PaymentsAPI.total ledger.balances := by
    intro n
    induction n with
    | zero =>
      intro ledger batch hn l hl
      rw [applyBatch] at hl
      simp only [hn, ↓reduceDIte, Option.some.injEq] at hl
      subst hl
      rfl
    | succ n ih =>
      intro ledger batch hn l hl
      rw [applyBatch] at hl
      simp only [hn, Nat.add_one_ne_zero, ↓reduceDIte] at hl
      split at hl
      next v hv =>
        have e1 := apply_conserves dir st ledger _ _ (by rw [hv]; rfl)
        simp only [hv, Option.get_some] at e1
        rw [ih v (batch.drop 1) (by simp [hn]) l hl, e1]
      · simp at hl
  exact key _ ledger batch rfl _ (Option.some_get h).symm

theorem nextBase_conserves (pcall : PrivateCall Private)
    (crypto : EnumeratedNetwork.Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) : PaymentsAPI.total
      (nextBase pcall crypto st tr).ledger.balances =
      PaymentsAPI.total st.extra.ledger.balances := by
  unfold nextBase
  split
  · rfl
  · dsimp only
    split
    next v hv =>
      have e :=
          batch_conserves crypto.members st st.extra.ledger tr.abs.batch
            (by rw [hv]; rfl)
      simp only [hv, Option.get_some] at e
      exact e
    · rfl

end AbstractPayments
