import Lib4H.HotStuffLogService.QueryCond

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

variable {P1 P2 : Type}

theorem logOf_some_iff (value : ViewProof → ProtocolDefinitions.Value)
    (st : State P1 P2) (n : Nat) :
    (logOf value st n).isSome = true ↔
      n ≤ frontierMax st.nodes ∧
        (decidedBlock st.extra.first.first n).isSome = true := by
  unfold logOf
  by_cases h : n ≤ frontierMax st.nodes
  · simp [h]
  · simp [h]

theorem decidedBlock_stable {ch ch' : AbstractChain.ExtraState P1}
    (hstab : ∀ n b, DecidedBlock ch n b → DecidedBlock ch' n b)
    (huniq' : ∀ n b b', DecidedBlock ch' n b → DecidedBlock ch' n b' → b = b')
    (n : Nat) (b : HotStuffBlock.Block) (hb : decidedBlock ch n = some b) :
    decidedBlock ch' n = some b := by
  unfold decidedBlock at hb
  split at hb
  · rename_i hex
    cases hb
    exact decidedBlock_eq huniq' (hstab n _ (Classical.choose_spec hex))
  · cases hb

theorem logOf_mono (value : ViewProof → ProtocolDefinitions.Value)
    (st st' : State P1 P2)
    (hstab : ∀ n b, DecidedBlock st.extra.first.first n b →
      DecidedBlock st'.extra.first.first n b)
    (huniq' : ∀ n b b', DecidedBlock st'.extra.first.first n b →
      DecidedBlock st'.extra.first.first n b' → b = b')
    (hfm : frontierMax st.nodes ≤ frontierMax st'.nodes)
    (n : Nat) (v : ViewValue) (h : logOf value st n = some v) :
    logOf value st' n = some v := by
  unfold logOf at h ⊢
  split at h
  · rename_i hn
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [if_pos (Nat.le_trans hn hfm),
      decidedBlock_stable hstab huniq' n b hb]
    rfl
  · cases h

theorem logOf_new_unique (value : ViewProof → ProtocolDefinitions.Value)
    (st st' : State P1 P2)
    (hstab : ∀ n b, DecidedBlock st.extra.first.first n b →
      DecidedBlock st'.extra.first.first n b)
    (huniq' : ∀ n b b', DecidedBlock st'.extra.first.first n b →
      DecidedBlock st'.extra.first.first n b' → b = b')
    (hfm0 : frontierMax st.nodes ≤ frontierMax st'.nodes)
    (hfm1 : frontierMax st'.nodes ≤ frontierMax st.nodes + 1)
    (hfm2 : frontierMax st'.nodes = frontierMax st.nodes + 1 →
      (decidedBlock st.extra.first.first (frontierMax st.nodes)).isSome = true)
    (hbelow : ∀ n, n < frontierMax st.nodes →
      (decidedBlock st.extra.first.first n).isSome = true)
    (n m : Nat)
    (hn : logOf value st n = none) (hn' : (logOf value st' n).isSome = true)
    (hm : logOf value st m = none) (hm' : (logOf value st' m).isSome = true) :
    n = m := by
  have key : ∀ k : Nat, logOf value st k = none → (logOf value st' k).isSome = true →
      (k = frontierMax st.nodes ∧
        frontierMax st'.nodes = frontierMax st.nodes) ∨
      (k = frontierMax st.nodes + 1 ∧
        frontierMax st'.nodes = frontierMax st.nodes + 1) := by
    intro k hk hk'
    obtain ⟨hle', hdk'⟩ := (logOf_some_iff value st' k).1 hk'
    have hnot : ¬ (k ≤ frontierMax st.nodes ∧
        (decidedBlock st.extra.first.first k).isSome = true) := by
      rw [← logOf_some_iff value st k, hk]; simp
    by_cases hlt : k < frontierMax st.nodes
    · exact absurd ⟨Nat.le_of_lt hlt, hbelow k hlt⟩ hnot
    · by_cases heq : k = frontierMax st.nodes
      · by_cases hr : frontierMax st'.nodes = frontierMax st.nodes + 1
        · exact absurd ⟨Nat.le_of_eq heq, heq ▸ hfm2 hr⟩ hnot
        · left; exact ⟨heq, by omega⟩
      · right
        have hgt : frontierMax st.nodes < k :=
          Nat.lt_of_le_of_ne (Nat.not_lt.1 hlt) (Ne.symm heq)
        have hle2 : k ≤ frontierMax st'.nodes := hle'
        have hk1 : k = frontierMax st.nodes + 1 := by omega
        exact ⟨hk1, Nat.le_antisymm hfm1 (hk1 ▸ hle2)⟩
  rcases key n hn hn' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases key m hm hm' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact h1.trans h3.symm
  · rw [h2] at h4; exact absurd h4 (by omega)
  · rw [h2] at h4; exact absurd h4 (by omega)
  · exact h1.trans h3.symm

theorem newEntry_spec (value : ViewProof → ProtocolDefinitions.Value)
    (st st' : State P1 P2) :
    (newEntry value st st' = none →
      ∀ n, logOf value st n = none → logOf value st' n = none) ∧
    (∀ n v, newEntry value st st' = some (n, v) →
      logOf value st n = none ∧ logOf value st' n = some v) := by
  unfold newEntry
  split
  · rename_i hex
    refine ⟨fun h => (by cases h), fun n v h => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := Classical.choose_spec hex
    refine ⟨h1, ?_⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h2
    rw [hx]; rfl
  · rename_i hex
    refine ⟨fun _ n hn => ?_, fun n v h => by cases h⟩
    cases h : logOf value st' n with
    | none => rfl
    | some x => exact absurd ⟨n, hn, by rw [h]; rfl⟩ hex

theorem nextLog_eq {Nonce : Type} (value : ViewProof → ProtocolDefinitions.Value)
    (st st' : State P1 P2)
    (ast : HSLedgerLogService.State (Private P1 P2))
    (atr : AbstractReplicatedLogService.Transition (Private P1 P2) Nonce)
    (hlog : ast.extra.log = logOf value st)
    (hentry : atr.abs.entry = newEntry value st st')
    (hmono : ∀ n v, logOf value st n = some v → logOf value st' n = some v)
    (huniq : ∀ n m, logOf value st n = none →
      (logOf value st' n).isSome = true → logOf value st m = none →
      (logOf value st' m).isSome = true → n = m)
    (hlocal : ∀ g, atr.base ≠ .global g)
    (hauth : ∀ n v, newEntry value st st' = some (n, v) →
      ∀ h : v.isSome = true, ∀ cv ∈ ClientValueCodec.decodeBatch (v.get h),
        ∃ x ∈ AbstractReplicatedLogService.nextVouchedVals ast atr,
          cv ∈ ClientValueCodec.decodeBatch x) :
    AbstractReplicatedLogService.nextLog ast atr = logOf value st' := by
  obtain ⟨hnone, hsome⟩ := newEntry_spec value st st'
  unfold AbstractReplicatedLogService.nextLog
  cases hb : atr.base with
  | global g => exact absurd hb (hlocal g)
  | local_ d c l =>
    simp only [hentry]
    cases he : newEntry value st st' with
    | none =>
      simp only
      rw [hlog]
      funext n
      cases h : logOf value st n with
      | none => exact (hnone he n h).symm
      | some v => exact (hmono n v h).symm
    | some ev =>
      obtain ⟨n, v⟩ := ev
      obtain ⟨h1, h2⟩ := hsome n v he
      have hm : ¬ Dafny.IMap.Mem ast.extra.log n := by
        rw [hlog]; simp [Dafny.IMap.Mem, h1]
      simp only
      rw [if_pos ⟨hm, hauth n v he⟩, hlog]
      funext k
      simp only [Dafny.IMap.update, Function.update]
      by_cases hk : k = n
      · subst hk; simp [h2]
      · simp only [hk, dite_false]
        cases h : logOf value st k with
        | none =>
          cases h' : logOf value st' k with
          | none => rfl
          | some x =>
            exact absurd (huniq k n h (by rw [h']; rfl) h1 (by rw [h2]; rfl))
              hk
        | some x => exact (hmono k x h).symm

theorem nextVouched_eq {Nonce : Type} {M CS : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (params : List (Option ImplParameters)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (ast : HSLedgerLogService.State (Private P1 P2))
    (hast : ast.extra = interpretExtra pcall0 params codec st)
    (atr : AbstractReplicatedLogService.Transition (Private P1 P2) Nonce)
    (habs : atr.abs = interpretTransition wf pcall0 crypto codec st tr qy)
    (hsub : vouchedOf (nextState wf pcall0 crypto codec st tr qy) ⊆
      vouchedOf st ∪ AbstractReplicatedLogService.checkedAt ast atr) :
    AbstractReplicatedLogService.nextVouched ast atr =
      vouchedOf (nextState wf pcall0 crypto codec st tr qy) := by
  unfold AbstractReplicatedLogService.nextVouched
  rw [habs, hast]
  exact if_pos hsub

theorem nextVouchedVals_eq {Nonce : Type} {M CS : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (params : List (Option ImplParameters)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (ast : HSLedgerLogService.State (Private P1 P2))
    (hast : ast.extra = interpretExtra pcall0 params codec st)
    (atr : AbstractReplicatedLogService.Transition (Private P1 P2) Nonce)
    (habs : atr.abs = interpretTransition wf pcall0 crypto codec st tr qy)
    (hsub : vouchedValsOf (nextState wf pcall0 crypto codec st tr qy) ⊆
      vouchedValsOf st ∪ AbstractReplicatedLogService.checkedValsAt ast atr) :
    AbstractReplicatedLogService.nextVouchedVals ast atr =
      vouchedValsOf (nextState wf pcall0 crypto codec st tr qy) := by
  unfold AbstractReplicatedLogService.nextVouchedVals
  rw [habs, hast]
  exact if_pos hsub

theorem extra_step {M CS Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL))
    (params : List (Option ImplParameters)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (ast : HSLedgerLogService.State (Private P1 P2))
    (hast : ast.extra = interpretExtra pcall0 params codec st) :
    let st' := nextState wf pcall0 crypto codec st tr qy
    let value := reqValue
    let atr : AbstractReplicatedLogService.Transition (Private P1 P2) Nonce :=
      { base := tr.base,
        abs := interpretTransition wf pcall0 crypto codec st tr qy }
    (∀ n b, DecidedBlock st.extra.first.first n b →
      DecidedBlock st'.extra.first.first n b) →
    (∀ n b b', DecidedBlock st'.extra.first.first n b →
      DecidedBlock st'.extra.first.first n b' → b = b') →
    frontierMax st.nodes ≤ frontierMax st'.nodes →
    frontierMax st'.nodes ≤ frontierMax st.nodes + 1 →
    (frontierMax st'.nodes = frontierMax st.nodes + 1 →
      (decidedBlock st.extra.first.first (frontierMax st.nodes)).isSome =
        true) →
    (∀ n, n < frontierMax st.nodes →
      (decidedBlock st.extra.first.first n).isSome = true) →
    (∀ g, tr.base = .global g → logOf value st' = logOf value st) →
    st'.extra.second = st.extra.second →
    vouchedOf st' ⊆ vouchedOf st ∪
      AbstractReplicatedLogService.checkedAt ast atr →
    vouchedValsOf st' ⊆ vouchedValsOf st ∪
      AbstractReplicatedLogService.checkedValsAt ast atr →
    HSLedgerLogService.nextCheckpoints wf
        ((interpretPrivateCall wf pcall0) codec) crypto ast atr =
      checkpointsOf st' →
    interpretExtra pcall0 params codec st' =
      HSLedgerLogService.nextBase wf ((interpretPrivateCall wf pcall0) codec)
        crypto ast atr := by
  intro st' value atr hstab huniq' hfm0 hfm1 hfm2 hbelow hglob hcl hvch hvv
    hck
  have hvvEq := nextVouchedVals_eq wf pcall0 crypto codec params st tr qy ast
    hast atr rfl hvv
  have hvEq := nextVouched_eq wf pcall0 crypto codec params st tr qy ast
    hast atr rfl hvch
  have hlog : AbstractReplicatedLogService.nextLog ast atr =
      logOf value st' := by
    cases hb : tr.base with
    | global g =>
      unfold AbstractReplicatedLogService.nextLog
      have : atr.base = .global g := hb
      rw [this, hglob g hb, hast]
      rfl
    | local_ d c l =>
      refine nextLog_eq value st st' ast atr (by rw [hast]; rfl) rfl
        (logOf_mono value st st' hstab huniq' hfm0)
        (logOf_new_unique value st st' hstab huniq' hfm0 hfm1 hfm2 hbelow)
        (fun g h => ?_) ?_
      · have : atr.base = .local_ d c l := hb
        rw [this] at h; cases h
      · intro n v he hv cv hcv
        refine ⟨v.get hv, ?_, hcv⟩
        rw [hvvEq]
        refine Or.inr ⟨n, ?_⟩
        rw [((newEntry_spec value st st').2 n v he).2]
        simp
  unfold HSLedgerLogService.nextBase
  rw [hlog, hvEq, hvvEq, hck, hast]
  simp only [interpretExtra, interpretParams, hcl]
  rfl

end HotStuffLogServiceRestriction
