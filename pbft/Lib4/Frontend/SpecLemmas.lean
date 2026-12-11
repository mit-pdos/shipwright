import Lib4.Frontend.Spec

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractFrontend

variable {T Private Message Nonce K : Type}

@[simp] theorem replyAfter_issued (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (node node1 : Node) :
    (replyAfter pcall crypto st tr node node1).issued = node1.issued := by
  unfold replyAfter; split <;> (try split) <;> rfl

@[simp] theorem replyAfter_submitted (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (node node1 : Node) :
    (replyAfter pcall crypto st tr node node1).submitted = node1.submitted := by
  unfold replyAfter; split <;> (try split) <;> rfl

@[simp] theorem replyAfter_time (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (node node1 : Node) :
    (replyAfter pcall crypto st tr node node1).time = node1.time := by
  unfold replyAfter; split <;> (try split) <;> rfl

@[simp] theorem replyAfter_sent (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (node node1 : Node) :
    (replyAfter pcall crypto st tr node node1).sent = node1.sent := by
  unfold replyAfter; split <;> (try split) <;> rfl

@[simp] theorem replyAfter_low (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (node node1 : Node) :
    (replyAfter pcall crypto st tr node node1).low = node1.low := by
  unfold replyAfter; split <;> (try split) <;> rfl

theorem acceptLoop_count (rl : List NodeID) (b n : Nat) (rs : FrontendAPI.Replies)
    (acc : List (Counter × Runtime.Message)) :
    (FrontendAPI.acceptLoop rl b n rs acc).1 + acc.length =
      n + (FrontendAPI.acceptLoop rl b n rs acc).2.2.length := by
  induction b generalizing n rs acc with
  | zero => simp [FrontendAPI.acceptLoop]
  | succ b ih =>
    simp only [FrontendAPI.acceptLoop]
    split
    · next r0 _ =>
      have hih := ih (n + 1) (rs.erase n) (acc ++ [(n, r0)])
      simp only [List.length_append, List.length_singleton] at hih
      rcases hx : FrontendAPI.acceptLoop rl b (n + 1)
        (Dafny.Map.erase rs n) (acc ++ [(n, r0)]) with ⟨a, rs', l⟩
      rw [hx] at hih
      have h3 : @Eq Nat (a + (acc.length + 1)) (n + 1 + l.length) := hih
      show @Eq Nat (a + acc.length) (n + l.length)
      omega
    · simp

theorem collect_count (rl : List NodeID) (self no sub : Nat)
    (reps : FrontendAPI.Replies)
    (rd : Option FrontendAPI.ReplyReading) :
    (FrontendAPI.collect rl self no sub reps rd).1 =
      no + (FrontendAPI.collect rl self no sub reps rd).2.2.length := by
  unfold FrontendAPI.collect
  split
  · dsimp only
    split
    · next h0 i0 c0 r0 _ =>
      have := acceptLoop_count rl (sub - no) no
        (reps.insert c0 ((reps.getD c0 Dafny.Map.empty).insert h0 r0)) []
      simp only [List.length_nil, Nat.add_zero] at this
      exact this
    · simp
  · simp

theorem winner_super (rl : List NodeID) (m : Dafny.Map NodeID Runtime.Message)
    (r : Runtime.Message) (h : FrontendAPI.winner rl m = some r) :
    Quorum.superminority rl.length (FrontendAPI.countFor rl m r) =
      true := by
  unfold FrontendAPI.winner at h
  obtain ⟨a, -, hf⟩ := List.exists_of_findSome?_eq_some h
  split at hf
  · next r' _ =>
    split at hf
    · next hs => cases hf; exact hs
    · cases hf
  · cases hf

theorem winner_empty (rl : List NodeID) :
    FrontendAPI.winner rl Dafny.Map.empty = none := by
  unfold FrontendAPI.winner
  rw [List.findSome?_eq_none_iff]
  intro a _
  simp [Dafny.Map.empty]

theorem acceptLoop_mem (rl : List NodeID) (b n : Nat) (rs : FrontendAPI.Replies)
    (acc : List (Counter × Runtime.Message)) (c : Counter) (r : Runtime.Message)
    (hx : (c, r) ∈ (FrontendAPI.acceptLoop rl b n rs acc).2.2) :
    (c, r) ∈ acc ∨
      FrontendAPI.winner rl (rs.getD c Dafny.Map.empty) = some r := by
  induction b generalizing n rs acc with
  | zero => exact Or.inl (by simpa [FrontendAPI.acceptLoop] using hx)
  | succ b ih =>
    simp only [FrontendAPI.acceptLoop] at hx
    split at hx
    · next r0 hw =>
      rcases ih _ _ _ hx with h | h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inl h
        · simp only [List.mem_singleton, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact Or.inr hw
      · right
        by_cases hc : c = n
        · subst hc
          have he : (rs.erase c).getD c Dafny.Map.empty = Dafny.Map.empty := by
            unfold Dafny.Map.getD; simp
          rw [he, winner_empty] at h
          cases h
        · have he : (rs.erase n).getD c Dafny.Map.empty =
              rs.getD c Dafny.Map.empty := by
            unfold Dafny.Map.getD
            rw [Dafny.Map.get?_erase_of_ne _ _ _ hc]
          rwa [he] at h
    · exact Or.inl hx

theorem collect_accepted_replied (rl : List NodeID) (self no sub : Nat)
    (reps : FrontendAPI.Replies)
    (rd : Option FrontendAPI.ReplyReading)
    (P : NodeID → Prop)
    (R : Set (NodeID × NodeID × Counter × Runtime.Message))
    (hP : ∀ (m : Dafny.Map NodeID Runtime.Message) (r : Runtime.Message),
      Quorum.superminority rl.length (FrontendAPI.countFor rl m r) =
        true → ∃ h, m.get? h = some r ∧ P h)
    (hsound : ∀ (c : Counter) (h : NodeID) (r : Runtime.Message),
      (reps.getD c Dafny.Map.empty).get? h = some r → P h →
        (h, self, c, r) ∈ R)
    (hauth : ∀ (h i : NodeID) (c : Counter) (r : Runtime.Message),
      rd = some (h, i, c, r) → P h → (h, i, c, r) ∈ R)
    (c : Counter) (r : Runtime.Message)
    (hx : (c, r) ∈
      (FrontendAPI.collect rl self no sub reps rd).2.2) :
    ∃ h, P h ∧ (h, self, c, r) ∈ R := by
  unfold FrontendAPI.collect at hx
  split at hx
  · next h0 i0 c0 r0 =>
    dsimp only at hx
    split at hx
    · next hcond =>
      rcases acceptLoop_mem _ _ _ _ _ _ _ hx with hm | hw
      · cases hm
      · obtain ⟨h, hget, hPh⟩ := hP _ _ (winner_super _ _ _ hw)
        refine ⟨h, hPh, ?_⟩
        unfold Dafny.Map.getD at hget
        by_cases hc : c = c0
        · subst hc
          rw [Dafny.Map.get?_insert] at hget
          simp only [Option.getD_some] at hget
          by_cases hh : h = h0
          · subst hh
            rw [Dafny.Map.get?_insert] at hget
            cases hget
            have := hauth h i0 c r rfl hPh
            rwa [hcond.1] at this
          · rw [Dafny.Map.get?_insert_of_ne _ _ _ _ hh] at hget
            exact hsound c h r (by unfold Dafny.Map.getD; exact hget) hPh
        · rw [Dafny.Map.get?_insert_of_ne _ _ _ _ hc] at hget
          exact hsound c h r (by unfold Dafny.Map.getD; exact hget) hPh
    · cases hx
  · cases hx

theorem acceptLoop_keys (rl : List NodeID) (b n : Nat) (rs : FrontendAPI.Replies)
    (acc : List (Counter × Runtime.Message)) (m : Nat)
    (hacc : acc.map (·.1) = List.range' m acc.length)
    (hn : m + acc.length = n) :
    (FrontendAPI.acceptLoop rl b n rs acc).2.2.map (·.1) =
      List.range' m (FrontendAPI.acceptLoop rl b n rs acc).2.2.length := by
  induction b generalizing n rs acc with
  | zero => simpa [FrontendAPI.acceptLoop] using hacc
  | succ b ih =>
    simp only [FrontendAPI.acceptLoop]
    split
    · next r0 _ =>
      apply ih
      · rw [List.map_append, hacc, List.length_append, List.length_singleton,
          List.range'_1_concat]
        simp [hn]
      · simp only [List.length_append, List.length_singleton]; omega
    · exact hacc

theorem collect_keys (rl : List NodeID) (self no sub : Nat)
    (reps : FrontendAPI.Replies)
    (rd : Option FrontendAPI.ReplyReading) :
    (FrontendAPI.collect rl self no sub reps rd).2.2.map (·.1) =
      List.range' no
        (FrontendAPI.collect rl self no sub reps rd).2.2.length := by
  unfold FrontendAPI.collect
  split
  · dsimp only
    split
    · exact acceptLoop_keys _ _ _ _ _ _ rfl rfl
    · simp
  · simp

theorem nextNodeLocal_notified (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (node : Node) (e : Counter) :
    (nextNodeLocal crypto st tr node e).notified = node.notified := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => rfl
  | local_ dest ctx l =>
    cases l with
    | timeout t =>
      simp only [nextNodeLocal]
      split_ifs <;> rfl
    | interrupt =>
      have hi : ∀ tr : Transition Private Nonce, (issue node tr).notified =
          node.notified := by
        intro tr; unfold issue; split
        · split <;> rfl
        · rfl
      simp only [nextNodeLocal]
      split_ifs <;> exact hi _
    | message c s m p =>
      simp only [nextNodeLocal]
      split_ifs <;> rfl

theorem replyAfter_notified (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (node node1 : Node)
    (h : node1.notified = node.notified) :
    (replyAfter pcall crypto st tr node node1).notified =
      notifiedAfter pcall crypto st tr node := by
  unfold notifiedAfter replyAfter
  split
  · split
    · rfl
    · exact h
  · exact h

theorem nextNode_notified (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (id : NodeID) (node : Node) :
    (nextNode pcall crypto st tr id node).notified =
      match tr.base with
      | .local_ dest _ _ =>
        if id = dest ∧ Runs st tr node then
          node.notified + (FrontendAPI.collect st.extra.params.replicas dest
            node.notified node.submitted node.replies
            (readingOf pcall st.extra.priv
              (EnumeratedNetwork.transitionEvent crypto tr.base))).2.2.length
        else node.notified
      | .global _ => node.notified := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => rfl
  | local_ dest ctx l =>
    simp only [nextNode]
    by_cases hd : id = dest
    · simp only [hd, ↓reduceIte, true_and]
      unfold replyAfter
      dsimp only
      split_ifs
      · exact collect_count _ _ _ _ _ _
      · exact nextNodeLocal_notified crypto st _ node _
    · simp only [hd, ↓reduceIte, false_and]

end AbstractFrontend
