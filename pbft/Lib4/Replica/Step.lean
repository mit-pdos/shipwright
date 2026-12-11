import Lib4.Replica.Cmds

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum ViewValue Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ReplicationServiceRestriction

theorem option_get!_of_isSome {α : Type} [Inhabited α] (o : Option α)
    (h : o.isSome = true) : o.get! = o.get h := by
  cases o
  · cases h
  · rfl

theorem nextLog_facts {P Nonce : Type}
    (st : AbstractReplicatedLogService.State P)
    (tr : AbstractReplicatedLogService.Transition P Nonce) :
    let lg := st.extra.log
    let lg' := AbstractReplicatedLogService.nextLog st tr
    LogExtends lg lg' ∧
    (∀ n, ∀ h : Dafny.IMap.Mem lg' n, ¬ Dafny.IMap.Mem lg n →
      ∀ hs : (Dafny.IMap.get lg' n h).isSome = true,
        ∀ cv ∈ ClientValueCodec.decodeBatch ((Dafny.IMap.get lg' n h).get hs),
          ∃ x ∈ AbstractReplicatedLogService.nextVouchedVals st tr,
            cv ∈ ClientValueCodec.decodeBatch x) ∧
    (∀ n n', Dafny.IMap.Mem lg' n ∧ ¬ Dafny.IMap.Mem lg n ∧
      Dafny.IMap.Mem lg' n' ∧ ¬ Dafny.IMap.Mem lg n' → n = n') := by
  intro lg lg'
  have key : lg' = lg ∨ (∃ k v, ¬ Dafny.IMap.Mem lg k ∧
      (∀ h : v.isSome = true, ∀ cv ∈ ClientValueCodec.decodeBatch (v.get h),
        ∃ x ∈ AbstractReplicatedLogService.nextVouchedVals st tr,
          cv ∈ ClientValueCodec.decodeBatch x) ∧
      lg' = Dafny.IMap.update lg k v) := by
    simp only [lg', lg, AbstractReplicatedLogService.nextLog]
    split
    next ev _ _ =>
      split
      next hc => exact Or.inr ⟨ev.1, ev.2, hc.1, hc.2, rfl⟩
      · exact Or.inl rfl
    · exact Or.inl rfl
  rcases key with e | ⟨k, v, hk, hauth, e⟩
  · rw [e]
    refine ⟨fun n h => ⟨h, rfl⟩, fun n h hn => absurd h hn, fun n n' h =>
        absurd h.1 h.2.1⟩
  · have hmem : ∀ n, Dafny.IMap.Mem lg' n ↔ n = k ∨ Dafny.IMap.Mem lg n := by
      intro n; rw [e]; exact Dafny.IMap.mem_update lg k n v
    refine ⟨?_, ?_, ?_⟩
    · intro n h
      have hne : n ≠ k := fun he => hk (he ▸ h)
      refine ⟨(hmem n).mpr (Or.inr h), ?_⟩
      unfold Dafny.IMap.get
      simp only [e, Dafny.IMap.update_ne lg k n v hne]
    · intro n h hn hs
      have he : n = k := by
        rcases (hmem n).mp h with h' | h'
        · exact h'
        · exact absurd h' hn
      subst he
      have : Dafny.IMap.get lg' n h = v := by
        unfold Dafny.IMap.get
        simp only [e, Dafny.IMap.update_same, Option.get_some]
      simp only [this]
      exact hauth _
    · intro n n' ⟨h1, h2, h3, h4⟩
      have a := (hmem n).mp h1
      have b := (hmem n').mp h3
      rcases a with a | a
      · rcases b with b | b
        · rw [a, b]
        · exact absurd b h4
      · exact absurd a h2

theorem nextNodeLocal_timeout {Private Nonce : Type}
    (wf : Runtime.Message → Bool)
    (pcall : AbstractReplicatedLogService.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (st : AbstractReplicatedLogService.State Private) (d : NodeID)
    (c : ReplicatedLogServiceAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (a : AbstractReplicatedLogService.ExtraTransition Private)
    (node : AbstractReplicatedLogService.Node)
    (h : match l with | .timeout _ => True | _ => False) :
    AbstractReplicatedLogService.nextNodeLocal wf pcall crypto st
      { base := .local_ d c l, abs := a } node = node := by
  cases l <;> simp_all [AbstractReplicatedLogService.nextNodeLocal]

theorem castsOk_extend (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (lg : SeqNum → Option ViewValue) (lg' : SeqNum → Option ViewValue)
    (cps : Set (SeqNum × List Counter ×
        Runtime.Message)) (size : Nat) (init : A.Machine) (allot : Nat)
    (h1 : CastsOk A dir lg cps size init allot) (h2 : LogExtends lg lg') :
    CastsOk A dir lg' cps size init allot :=
  fun c hc => castOk_extend A dir lg lg' size init allot c (h1 c hc) h2

theorem nextNodeLocal_exec {Private Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall : AbstractReplicatedLogService.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (st : AbstractReplicatedLogService.State Private) (d : NodeID)
    (c : ReplicatedLogServiceAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (a : AbstractReplicatedLogService.ExtraTransition Private)
    (node : AbstractReplicatedLogService.Node)
    (h : ¬ (match l with | .timeout _ => True | _ => False)) :
    (AbstractReplicatedLogService.nextNodeLocal wf pcall crypto st
      { base := .local_ d c l, abs := a } node).exec =
      AbstractReplicatedLogService.reachOf (AbstractReplicatedLogService.advancedAt pcall st d
        (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) c.checkRequest node)
        node := by
  cases l with
  | timeout t => exact absurd trivial h
  | interrupt => rfl
  | message cr sm m p => rfl

theorem cast_some {Private Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall : AbstractReplicatedLogService.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (st : AbstractReplicatedLogService.State Private) (d : NodeID)
    (c : ReplicatedLogServiceAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (a : AbstractReplicatedLogService.ExtraTransition Private)
    (cv : SeqNum × List Counter × Runtime.Message)
    (h : AbstractReplicatedLogService.cast_ wf pcall crypto st
      { base := .local_ d c l, abs := a } = some cv) :
    ¬ (match (generalizing := false) l with | .timeout _ => True | _ => False) ∧
    ∃ hd : d < st.nodes.length ∧ st.nodes[d]!.isSome = true,
      let node := st.nodes[d]!.get hd.2
      let s := AbstractReplicatedLogService.steppedOf
        (AbstractReplicatedLogService.advancedAt pcall st d
          (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) c.checkRequest node)
        node
      node.exec < s ∧
      cv = (s, AbstractReplicatedLogService.counterList
          (AbstractReplicatedLogService.frontierAt wf st s) st.extra.params.issuers,
        c.snapshot ()) := by
  by_cases hc :
      (match (generalizing := false) l with | .timeout _ => True | _ => False)
  · have e : AbstractReplicatedLogService.cast_ wf pcall crypto st
        { base := .local_ d c l, abs := a } = none := by
      show ite _ _ _ = none
      exact ite_eq_left hc
    rw [e] at h; cases h
  · by_cases hg : d < st.nodes.length ∧ st.nodes[d]!.isSome = true
    · have e : AbstractReplicatedLogService.cast_ wf pcall crypto st
          { base := .local_ d c l, abs := a } =
          (let node := st.nodes[d]!.get hg.2
           let s := AbstractReplicatedLogService.steppedOf
             (AbstractReplicatedLogService.advancedAt pcall st d
               (EnumeratedNetwork.transitionEvent crypto (.local_ d c l))
               c.checkRequest node) node
           if 0 < st.extra.params.period ∧ node.exec < s ∧
               s % st.extra.params.period = 0 then
             some (s, AbstractReplicatedLogService.counterList
                 (AbstractReplicatedLogService.frontierAt wf st s)
                 st.extra.params.issuers, c.snapshot ())
           else none) := by
        show ite _ _ _ = _
        exact (ite_eq_right hc).trans
            (ifHonest_of_honestNode (honestNode_of_guard hg) _ _)
      rw [e] at h
      refine ⟨hc, hg, ?_⟩
      simp only at h
      split at h
      next hr => exact ⟨hr.2.1, (Option.some.inj h).symm⟩
      · cases h
    · have e : AbstractReplicatedLogService.cast_ wf pcall crypto st
          { base := .local_ d c l, abs := a } = none := by
        show ite _ _ _ = none
        exact (ite_eq_right hc).trans (ifHonest_of_not hg _ _)
      rw [e] at h; cases h

end ReplicationServiceRestriction
