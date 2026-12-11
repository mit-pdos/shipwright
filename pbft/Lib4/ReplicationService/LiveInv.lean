import Lib4.ReplicationService.Results

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum ViewValue Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ReplicationServiceRestriction

open FrontendAPI (acceptLoop collect winner keepResult keepResults)

macro "nat_unab" : tactic => `(tactic| (
  try simp only [AbstractFrontend.Counter, FrontendImplementation.Counter,
    FrontendAPI.Counter, ProtocolDefinitions.Counter, ProtocolDefinitions.SeqNum,
    AbstractReplicatedLogService.Counter] at *))

theorem fe_submitted_eq (n : AbstractFrontend.Node) (p : AbstractFrontend.Parameters)
    (e : Nat) : AbstractFrontend.submitted n p e =
      max n.submitted (min n.issued.length (e + p.allotment)) := by
  unfold AbstractFrontend.submitted
  dsimp only
  split_ifs <;> (nat_unab; omega)

theorem win_arith (low N sub iss e al : Nat) (w1 : low ≤ N) (w2 : sub ≤ N + al)
    (hle : N ≤ e) :
    FrontendAPI.pruneBound low (max sub (min iss (e + al))) e ≤ e ∧
    max sub (min iss (e + al)) ≤ e + al ∧
    min iss (e + al) ≤ max sub (min iss (e + al)) := by
  unfold FrontendAPI.pruneBound
  dsimp only
  simp only [Nat.max_def, Nat.min_def]
  nat_unab
  split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> omega

theorem fe_win_next {P5 Nonce : Type} (pc : AbstractFrontend.PrivateCall P5)
    (crypto : Cryptosystem Nonce) (fst : AbstractFrontend.State P5) (d : NodeID)
    (fctx : FrontendAPI.Context) (fl : EnumeratedNetwork.LocalTransition Nonce)
    (fabs : AbstractFrontend.ExtraTransition P5) (node : AbstractFrontend.Node)
    (hw : FeWin fst.extra.params.allotment node) :
    FeWin fst.extra.params.allotment
      (AbstractFrontend.nextNode pc crypto fst ⟨.local_ d fctx fl, fabs⟩ d node) := by
  obtain ⟨w1, w2, w3⟩ := hw
  have hN := AbstractFrontend.nextNode_notified pc crypto fst ⟨.local_ d fctx fl, fabs⟩ d node
  simp only [AbstractFrontend.nextNode, ↓reduceIte] at hN ⊢
  simp only [FeWin, AbstractFrontend.replyAfter_low, AbstractFrontend.replyAfter_submitted,
    AbstractFrontend.replyAfter_issued]
  rw [AbstractFrontend.replyAfter_notified _ _ _ _ _ _
    (AbstractFrontend.nextNodeLocal_notified _ _ _ _ _)] at hN ⊢
  have hle : node.notified ≤ AbstractFrontend.notifiedAfter pc crypto fst
      ⟨.local_ d fctx fl, fabs⟩ node := by
    rw [hN]; split
    · exact Nat.le_add_right _ _
    · exact Nat.le_refl _
  generalize AbstractFrontend.notifiedAfter pc crypto fst ⟨.local_ d fctx fl, fabs⟩ node = e
    at hle hN ⊢
  cases fl with
  | timeout t =>
    have he : e = node.notified := by
      rw [hN]; simp [AbstractFrontend.Runs]
    subst he
    simp only [AbstractFrontend.nextNodeLocal]
    split_ifs <;> exact ⟨w1, w2, w3⟩
  | interrupt =>
    clear hN
    simp only [AbstractFrontend.nextNodeLocal, AbstractFrontend.lowAfter]
    have hi : (AbstractFrontend.issue (Nonce := Nonce) node
        ⟨.local_ d fctx .interrupt, fabs⟩).submitted = node.submitted := fe_issue_submitted' _ _
    generalize AbstractFrontend.issue node _ = n1 at hi ⊢
    simp only [fe_submitted_eq]
    have key := win_arith node.low node.notified n1.submitted n1.issued.length e
      fst.extra.params.allotment w1 (by rw [hi]; exact w2) hle
    have hmx : ∀ b x : Nat, ¬ max b x > b → b = max b x := fun b x h => by
      rw [Nat.max_def] at h ⊢; split_ifs at h ⊢ <;> omega
    split_ifs with hs <;> first
      | exact key
      | (rw [← hmx _ _ hs] at key; exact key)
  | message a b m p =>
    clear hN
    simp only [AbstractFrontend.nextNodeLocal, AbstractFrontend.lowAfter]
    simp only [fe_submitted_eq]
    have key := win_arith node.low node.notified node.submitted node.issued.length e
      fst.extra.params.allotment w1 w2 hle
    have hmx : ∀ b x : Nat, ¬ max b x > b → b = max b x := fun b x h => by
      rw [Nat.max_def] at h ⊢; split_ifs at h ⊢ <;> omega
    split_ifs with hs <;> first
      | exact key
      | (rw [← hmx _ _ hs] at key; exact key)

theorem getD_of_none {K V : Type} [DecidableEq K] (m : Dafny.Map K V) (k : K) (d : V)
    (h : m.get? k = none) : m.getD k d = d := by
  unfold Dafny.Map.getD; rw [h]; rfl

theorem acceptLoop_inv (rl : List NodeID) (sub b n : Nat) (rs : FrontendAPI.Replies)
    (acc : List (AbstractFrontend.Counter × Runtime.Message))
    (hk : ∀ c, sub ≤ c → rs.get? c = none) (hb : sub ≤ n + b) :
    FrontendAPI.winner rl ((FrontendAPI.acceptLoop rl b n rs acc).2.1.getD
      (FrontendAPI.acceptLoop rl b n rs acc).1 Dafny.Map.empty) = none ∧
    (∀ c, sub ≤ c → (FrontendAPI.acceptLoop rl b n rs acc).2.1.get? c = none) ∧
    n ≤ (FrontendAPI.acceptLoop rl b n rs acc).1 ∧
    ((FrontendAPI.acceptLoop rl b n rs acc).1 = n → (FrontendAPI.acceptLoop rl b n rs acc).2.1 = rs) := by
  induction b generalizing n rs acc with
  | zero =>
    dsimp only [FrontendAPI.acceptLoop]
    refine ⟨?_, hk, Nat.le_refl _, fun _ => rfl⟩
    have : rs.get? n = none := hk n (by omega)
    simp only [Dafny.Map.getD, this, Option.getD_none]
    exact AbstractFrontend.winner_empty rl
  | succ b ih =>
    simp only [FrontendAPI.acceptLoop]
    split
    · next r0 _ =>
      have hk' : ∀ c, sub ≤ c → (rs.erase n).get? c = none := by
        intro c hc
        by_cases hcn : c = n
        · subst hcn; simp
        · rw [Dafny.Map.get?_erase_of_ne _ _ _ hcn]; exact hk c hc
      obtain ⟨a1, a2, a3, -⟩ := ih (n + 1) (rs.erase n) (acc ++ [(n, r0)]) hk'
        (by omega)
      refine ⟨a1, a2, by omega, fun h => ?_⟩
      have h' : @Eq Nat (FrontendAPI.acceptLoop rl b (n + 1) (rs.erase n) (acc ++ [(n, r0)])).1 n := h
      omega
    · next hw =>
      exact ⟨hw, hk, Nat.le_refl _, fun _ => rfl⟩

theorem acceptLoop_sub (rl : List NodeID) (b n : Nat) (rs : FrontendAPI.Replies)
    (acc : List (AbstractFrontend.Counter × Runtime.Message)) (c : Nat) (h : NodeID)
    (r : Runtime.Message)
    (hx : (((FrontendAPI.acceptLoop rl b n rs acc).2.1).getD c Dafny.Map.empty).get? h = some r) :
    ((rs.getD c Dafny.Map.empty).get? h) = some r := by
  induction b generalizing n rs acc with
  | zero => simpa [FrontendAPI.acceptLoop] using hx
  | succ b ih =>
    simp only [FrontendAPI.acceptLoop] at hx
    split at hx
    · next r0 _ =>
      have h1 := ih _ _ _ hx
      by_cases hc : c = n
      · subst hc
        simp [Dafny.Map.getD, Dafny.Map.empty] at h1
      · unfold Dafny.Map.getD at h1 ⊢
        rwa [Dafny.Map.get?_erase_of_ne _ _ _ hc] at h1
    · exact hx

theorem collect_inv (rl : List NodeID) (self no sub : Nat) (reps : FrontendAPI.Replies)
    (rd : Option FrontendAPI.ReplyReading)
    (hw : FrontendAPI.winner rl (reps.getD no Dafny.Map.empty) = none)
    (hk : ∀ c, sub ≤ c → reps.get? c = none) :
    FrontendAPI.winner rl ((FrontendAPI.collect rl self no sub reps rd).2.1.getD
      (FrontendAPI.collect rl self no sub reps rd).1 Dafny.Map.empty) = none ∧
    (∀ c, sub ≤ c → (FrontendAPI.collect rl self no sub reps rd).2.1.get? c = none) ∧
    no ≤ (FrontendAPI.collect rl self no sub reps rd).1 ∧
    ((FrontendAPI.collect rl self no sub reps rd).1 = no →
      ∀ c h r, (reps.getD c Dafny.Map.empty).get? h = some r →
        ((FrontendAPI.collect rl self no sub reps rd).2.1.getD c Dafny.Map.empty).get? h =
          some r) := by
  unfold FrontendAPI.collect
  split
  · next h0 i0 c0 r0 =>
    dsimp only
    split
    · next hcond =>
      have hk' : ∀ c, sub ≤ c → (reps.insert c0
          ((reps.getD c0 Dafny.Map.empty).insert h0 r0)).get? c = none := by
        intro c hc
        have : c ≠ c0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le hcond.2.2.1 hc)
        rw [Dafny.Map.get?_insert_of_ne _ _ _ _ this]
        exact hk c hc
      by_cases hns : sub ≤ no
      ·
        have hz : sub - no = 0 := by omega
        rw [hz]
        dsimp only [FrontendAPI.acceptLoop]
        refine ⟨?_, hk', Nat.le_refl _, fun _ c h r hr => ?_⟩
        · rw [getD_of_none _ _ _ (hk' no hns)]
          exact AbstractFrontend.winner_empty rl
        · unfold Dafny.Map.getD at hr ⊢
          by_cases hc : c = c0
          · subst hc
            rw [Dafny.Map.get?_insert]
            simp only [Option.getD_some]
            by_cases hh : h = h0
            · subst hh
              exfalso
              have := hcond.2.2.2
              unfold Dafny.Map.getD at this
              rw [this] at hr; cases hr
            · rw [Dafny.Map.get?_insert_of_ne _ _ _ _ hh]; exact hr
          · rw [Dafny.Map.get?_insert_of_ne _ _ _ _ hc]; exact hr
      · obtain ⟨a1, a2, a3, a4⟩ := acceptLoop_inv rl sub (sub - no) no _ [] hk'
          (by omega)
        refine ⟨a1, a2, a3, fun he c h r hr => ?_⟩
        rw [a4 he]
        unfold Dafny.Map.getD at hr ⊢
        by_cases hc : c = c0
        · subst hc
          rw [Dafny.Map.get?_insert]
          simp only [Option.getD_some]
          by_cases hh : h = h0
          · subst hh
            exfalso
            have := hcond.2.2.2
            unfold Dafny.Map.getD at this
            rw [this] at hr; cases hr
          · rw [Dafny.Map.get?_insert_of_ne _ _ _ _ hh]; exact hr
        · rw [Dafny.Map.get?_insert_of_ne _ _ _ _ hc]; exact hr
    · exact ⟨hw, hk, Nat.le_refl _, fun _ _ _ _ hr => hr⟩
  · exact ⟨hw, hk, Nat.le_refl _, fun _ _ _ _ hr => hr⟩

theorem collect_sound (rl : List NodeID) (self no sub : Nat) (reps : FrontendAPI.Replies)
    (rd : Option FrontendAPI.ReplyReading) (c : Nat) (h : NodeID)
    (r : Runtime.Message)
    (hx : ((FrontendAPI.collect rl self no sub reps rd).2.1.getD c Dafny.Map.empty).get? h =
      some r) :
    (reps.getD c Dafny.Map.empty).get? h = some r ∨ rd = some (h, self, c, r) := by
  unfold FrontendAPI.collect at hx
  split at hx
  · next h0 i0 c0 r0 =>
    dsimp only at hx
    split at hx
    · next hcond =>
      have h1 := acceptLoop_sub _ _ _ _ _ _ _ _ hx
      unfold Dafny.Map.getD at h1 ⊢
      by_cases hc : c = c0
      · subst hc
        rw [Dafny.Map.get?_insert] at h1
        simp only [Option.getD_some] at h1
        by_cases hh : h = h0
        · subst hh
          rw [Dafny.Map.get?_insert] at h1
          cases h1
          right; rw [hcond.1]
        · rw [Dafny.Map.get?_insert_of_ne _ _ _ _ hh] at h1
          exact Or.inl h1
      · rw [Dafny.Map.get?_insert_of_ne _ _ _ _ hc] at h1
        exact Or.inl h1
    · exact Or.inl hx
  · exact Or.inl hx

theorem keepResult_cover (allot : Nat) (K : FrontendAPI.Kept)
    (kr : AbstractFrontend.Key × Runtime.Message) (i : NodeID) (k : Nat)
    (hk : ((K.getD i Dafny.Map.empty).get? k).isSome = true) :
    (((FrontendAPI.keepResult allot K kr).getD i Dafny.Map.empty).get? k).isSome = true ∨
      (kr.1.1 = i ∧ k + allot ≤ kr.1.2) := by
  unfold FrontendAPI.keepResult
  dsimp only
  unfold NatMap.getD at hk ⊢
  by_cases hi : i = kr.1.1
  · subst hi
    rw [NatMap.get?_insert]
    simp only [Option.getD_some]
    by_cases hkk : k = kr.1.2
    · left; subst hkk; rw [Dafny.Map.get?_insert]; rfl
    · rw [Dafny.Map.get?_insert_of_ne _ _ _ _ hkk, Dafny.Map.get?_filter]
      by_cases hp : kr.1.2 < k + allot
      · left; simpa [hp] using hk
      · right; exact ⟨trivial, Nat.le_of_not_lt hp⟩
  · left
    rw [NatMap.get?_insert_of_ne _ _ _ _ hi]
    exact hk

theorem keepResult_new (allot : Nat) (K : FrontendAPI.Kept)
    (kr : AbstractFrontend.Key × Runtime.Message) :
    (((FrontendAPI.keepResult allot K kr).getD kr.1.1 Dafny.Map.empty).get? kr.1.2).isSome =
      true := by
  unfold FrontendAPI.keepResult
  dsimp only
  unfold NatMap.getD
  rw [NatMap.get?_insert]
  simp

theorem keepResults_cover (allot : Nat) (rs : List (AbstractFrontend.Key × Runtime.Message))
    (K : FrontendAPI.Kept) (i : NodeID) (k : Nat)
    (hk : ((K.getD i Dafny.Map.empty).get? k).isSome = true) :
    (((FrontendAPI.keepResults allot K rs).getD i Dafny.Map.empty).get? k).isSome = true ∨
      ∃ k2 r2, ((i, k2), r2) ∈ rs ∧ k + allot ≤ k2 := by
  induction rs generalizing K with
  | nil => exact Or.inl hk
  | cons x xs ih =>
    unfold FrontendAPI.keepResults at ih ⊢
    simp only [List.foldl_cons]
    rcases keepResult_cover allot K x i k hk with h | ⟨h1, h2⟩
    · rcases ih _ h with h' | ⟨k2, r2, hm, hle⟩
      · exact Or.inl h'
      · exact Or.inr ⟨k2, r2, List.mem_cons_of_mem _ hm, hle⟩
    · right
      refine ⟨x.1.2, x.2, ?_, h2⟩
      have : x = ((i, x.1.2), x.2) := by rw [← h1]
      rw [← this]; exact List.mem_cons_self

theorem keepResults_new (allot : Nat) (rs : List (AbstractFrontend.Key × Runtime.Message))
    (K : FrontendAPI.Kept) (i : NodeID) (k : Nat) (r : Runtime.Message)
    (hm : ((i, k), r) ∈ rs) :
    (((FrontendAPI.keepResults allot K rs).getD i Dafny.Map.empty).get? k).isSome = true ∨
      ∃ k2 r2, ((i, k2), r2) ∈ rs ∧ k + allot ≤ k2 := by
  induction rs generalizing K with
  | nil => cases hm
  | cons x xs ih =>
    unfold FrontendAPI.keepResults at ih ⊢
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hm with he | hm'
    · subst he
      rcases keepResults_cover allot xs (FrontendAPI.keepResult allot K ((i, k), r)) i k
        (keepResult_new allot K ((i, k), r)) with h | ⟨k2, r2, hm2, hle⟩
      · exact Or.inl h
      · exact Or.inr ⟨k2, r2, List.mem_cons_of_mem _ hm2, hle⟩
    · rcases ih _ hm' with h | ⟨k2, r2, hm2, hle⟩
      · exact Or.inl h
      · exact Or.inr ⟨k2, r2, List.mem_cons_of_mem _ hm2, hle⟩

theorem fe_nextNodeLocal_fields {P5 Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : AbstractFrontend.State P5) (tr : AbstractFrontend.Transition P5 Nonce)
    (node : AbstractFrontend.Node) (e : AbstractFrontend.Counter) :
    (AbstractFrontend.nextNodeLocal crypto st tr node e).replies = node.replies ∧
    (AbstractFrontend.nextNodeLocal crypto st tr node e).kept = node.kept ∧
    (AbstractFrontend.nextNodeLocal crypto st tr node e).notified = node.notified ∧
    node.submitted ≤ (AbstractFrontend.nextNodeLocal crypto st tr node e).submitted := by
  rcases tr with ⟨base, abs⟩
  rcases base with g | ⟨d, ctx, l⟩
  · simp [AbstractFrontend.nextNodeLocal]
  · cases l with
    | timeout t =>
      simp only [AbstractFrontend.nextNodeLocal]
      split_ifs <;> simp
    | interrupt =>
      have hI : (AbstractFrontend.issue (Nonce := Nonce) node ⟨.local_ d ctx .interrupt, abs⟩).replies =
            node.replies ∧
          (AbstractFrontend.issue (Nonce := Nonce) node ⟨.local_ d ctx .interrupt, abs⟩).kept = node.kept ∧
          (AbstractFrontend.issue (Nonce := Nonce) node ⟨.local_ d ctx .interrupt, abs⟩).notified =
            node.notified ∧
          (AbstractFrontend.issue (Nonce := Nonce) node ⟨.local_ d ctx .interrupt, abs⟩).submitted =
            node.submitted := by
        unfold AbstractFrontend.issue; dsimp only; split <;> simp
      simp only [AbstractFrontend.nextNodeLocal]
      generalize AbstractFrontend.issue node _ = n1 at hI ⊢
      obtain ⟨h1, h2, h3, h4⟩ := hI
      split_ifs <;> simp [h1, h2, h3, h4]
      all_goals (rw [← h4]; exact Nat.le_of_lt ‹_›)
    | message c s m p =>
      simp only [AbstractFrontend.nextNodeLocal]
      split_ifs <;> simp
      all_goals exact Nat.le_of_lt ‹_›

theorem fe_next_dest {P5 Nonce : Type} (pc : AbstractFrontend.PrivateCall P5)
    (crypto : Cryptosystem Nonce)
    (fst : AbstractFrontend.State P5) (dest : NodeID) (fctx : FrontendAPI.Context)
    (fl : EnumeratedNetwork.LocalTransition Nonce)
    (fabs : AbstractFrontend.ExtraTransition P5) (node : AbstractFrontend.Node) :
    node.submitted ≤ (AbstractFrontend.nextNode pc crypto fst
      ⟨.local_ dest fctx fl, fabs⟩ dest node).submitted ∧
    ((match fl with | .timeout _ => True | _ => False) →
      (AbstractFrontend.nextNode pc crypto fst ⟨.local_ dest fctx fl, fabs⟩ dest
        node).replies = node.replies ∧
      (AbstractFrontend.nextNode pc crypto fst ⟨.local_ dest fctx fl, fabs⟩ dest
        node).kept = node.kept ∧
      (AbstractFrontend.nextNode pc crypto fst ⟨.local_ dest fctx fl, fabs⟩ dest
        node).notified = node.notified) ∧
    (¬ (match fl with | .timeout _ => True | _ => False) →
      let col := FrontendAPI.collect fst.extra.params.replicas dest node.notified node.submitted node.replies
        (AbstractFrontend.readingOf pc fst.extra.priv
          (EnumeratedNetwork.transitionEvent crypto (.local_ dest fctx fl)))
      (AbstractFrontend.nextNode pc crypto fst ⟨.local_ dest fctx fl, fabs⟩ dest
        node).replies = col.2.1 ∧
      (AbstractFrontend.nextNode pc crypto fst ⟨.local_ dest fctx fl, fabs⟩ dest
        node).notified = col.1 ∧
      (AbstractFrontend.nextNode pc crypto fst ⟨.local_ dest fctx fl, fabs⟩ dest
        node).kept = FrontendAPI.keepResults fst.extra.params.allotment node.kept
          (fctx.results ())) := by
  simp only [AbstractFrontend.nextNode, ↓reduceIte, AbstractFrontend.replyAfter_submitted]
  obtain ⟨-, -, -, hs⟩ := fe_nextNodeLocal_fields crypto fst ⟨.local_ dest fctx fl, fabs⟩
    node (AbstractFrontend.notifiedAfter pc crypto fst ⟨.local_ dest fctx fl, fabs⟩ node)
  refine ⟨hs, fun hto => ?_, fun hto => ?_⟩
  · cases fl with
    | timeout t =>
      obtain ⟨a, b, c, -⟩ := fe_nextNodeLocal_fields crypto fst
        ⟨.local_ dest fctx (.timeout t), fabs⟩ node
        (AbstractFrontend.notifiedAfter pc crypto fst ⟨.local_ dest fctx (.timeout t), fabs⟩
          node)
      simp only [AbstractFrontend.replyAfter, AbstractFrontend.Runs, ↓reduceIte]
      exact ⟨a, b, c⟩
    | _ => exact hto.elim
  · have hr : AbstractFrontend.Runs fst ⟨.local_ dest fctx fl, fabs⟩ node := by
      cases fl with
      | timeout t => exact (hto trivial).elim
      | _ => trivial
    simp only [AbstractFrontend.replyAfter, hr, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩ <;> trivial

def LIsTimeout {N : Type} (l : EnumeratedNetwork.LocalTransition N) : Prop :=
  match l with | .timeout _ => True | _ => False

theorem fe_nextNode_other {P5 Nonce : Type} (pc : AbstractFrontend.PrivateCall P5)
    (crypto : Cryptosystem Nonce) (fst : AbstractFrontend.State P5)
    (tr : AbstractFrontend.Transition P5 Nonce) (d i : NodeID)
    (hb : ∃ c l, tr.base = .local_ d c l) (hi : i ≠ d) (node : AbstractFrontend.Node) :
    AbstractFrontend.nextNode pc crypto fst tr i node = node := by
  obtain ⟨c, l, hb⟩ := hb
  unfold AbstractFrontend.nextNode
  rw [hb]
  simp only [hi, ↓reduceIte]

theorem fe_replied_facts {P5 Nonce : Type} (fst : AbstractFrontend.State P5) (d : NodeID)
    (fctx : FrontendAPI.Context) (fl : EnumeratedNetwork.LocalTransition Nonce)
    (fabs : AbstractFrontend.ExtraTransition P5) :
    fst.extra.replied ⊆ AbstractFrontend.nextReplied fst ⟨.local_ d fctx fl, fabs⟩ ∧
    (∀ x, x ∈ AbstractFrontend.nextReplied fst ⟨.local_ d fctx fl, fabs⟩ →
      x ∈ fst.extra.replied ∨
      (¬ LIsTimeout fl ∧ x.1 = d ∧
        x.2.1 < fst.nodes.length ∧ ((x.2.1, x.2.2.1), x.2.2.2) ∈ fctx.results ())) ∧
    (¬ LIsTimeout fl →
      ∀ x : NodeID × NodeID × Counter × Runtime.Message, x.1 = d →
        x.2.1 < fst.nodes.length →
        ((x.2.1, x.2.2.1), x.2.2.2) ∈ fctx.results () →
        x ∈ AbstractFrontend.nextReplied fst ⟨.local_ d fctx fl, fabs⟩) := by
  unfold AbstractFrontend.nextReplied
  dsimp only
  cases fl with
  | timeout tt =>
    simp only [AbstractFrontend.Runs, ↓reduceIte]
    exact ⟨fun _ h => h, fun x hx => Or.inl hx, fun h => (h trivial).elim⟩
  | interrupt =>
    simp only [AbstractFrontend.Runs, ↓reduceIte]
    refine ⟨Set.subset_union_left, fun x hx => ?_,
      fun _ x h1 h2 h3 => Or.inr ⟨h1, h2, h3⟩⟩
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr ⟨fun h => h, hx⟩
  | message c s m p =>
    simp only [AbstractFrontend.Runs, ↓reduceIte]
    refine ⟨Set.subset_union_left, fun x hx => ?_,
      fun _ x h1 h2 h3 => Or.inr ⟨h1, h2, h3⟩⟩
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr ⟨fun h => h, hx⟩

theorem fe_live_step {P5 Nonce : Type} (pc : AbstractFrontend.PrivateCall P5)
    (crypto : Cryptosystem Nonce) (fst fst' : AbstractFrontend.State P5) (d : NodeID)
    (fctx : FrontendAPI.Context) (fl : EnumeratedNetwork.LocalTransition Nonce)
    (fabs : AbstractFrontend.ExtraTransition P5) (H : NodeID → Prop)
    (hH : ∀ i, H i → ∃ n, HonestNode fst.nodes i n)
    (hlen : fst'.nodes.length = fst.nodes.length)
    (hN : ∀ i, H i → fst'.nodes[i]!.get! = AbstractFrontend.nextNode pc crypto fst
      ⟨.local_ d fctx fl, fabs⟩ i (fst.nodes[i]!.get!))
    (hR : fst'.extra.replied = AbstractFrontend.nextReplied fst ⟨.local_ d fctx fl, fabs⟩)
    (hP : fst'.extra.params = fst.extra.params)
    (hRA : AbstractFrontend.ReplyAuthentic pc fst) :
    (FWin fst H → FWin fst' H) ∧ (FColl fst H → FColl fst' H) ∧
      (FKept fst H → FKept fst' H) := by
  have hb : ∃ c l, (⟨.local_ d fctx fl, fabs⟩ : AbstractFrontend.Transition P5 Nonce).base =
      .local_ d c l := ⟨fctx, fl, rfl⟩
  obtain ⟨hsub, hrep, hadd⟩ := fe_replied_facts fst d fctx fl fabs
  rw [← hR] at hsub hrep hadd
  refine ⟨fun hW i hi => ?_, fun hC i hi => ?_, fun hK h hh i k r hx hi => ?_⟩
  ·
    rw [hN i hi, hP]
    by_cases hid : i = d
    · subst hid; exact fe_win_next pc crypto fst i fctx fl fabs _ (hW i hi)
    · rw [fe_nextNode_other pc crypto fst _ d i hb hid]; exact hW i hi
  ·
    obtain ⟨w0, k0, s0⟩ := hC i hi
    rw [hP, hN i hi]
    by_cases hid : i = d
    · subst hid
      obtain ⟨d1, d2, d3⟩ := fe_next_dest pc crypto fst i fctx fl fabs (fst.nodes[i]!.get!)
      by_cases hto : LIsTimeout fl
      · obtain ⟨r1, -, n1⟩ := d2 hto
        rw [r1, n1]
        exact ⟨w0, fun c hc => k0 c (Nat.le_trans d1 hc),
          fun c h r hx hh => hsub (s0 c h r hx hh)⟩
      · obtain ⟨r1, n1, -⟩ := d3 hto
        rw [r1, n1]
        obtain ⟨cw, ck, -, -⟩ := collect_inv fst.extra.params.replicas i
          (fst.nodes[i]!.get!).notified (fst.nodes[i]!.get!).submitted
          (fst.nodes[i]!.get!).replies _ w0 k0
        refine ⟨cw, fun c hc => ck c (Nat.le_trans d1 hc), fun c h r hx hh => ?_⟩
        rcases collect_sound _ _ _ _ _ _ c h r hx with ho | hn
        · exact hsub (s0 c h r ho hh)
        · apply hsub
          unfold AbstractFrontend.readingOf at hn
          split at hn
          · next msg sigs _ =>
            exact hRA msg sigs h i c r hn (hH h hh)
          · cases hn
    · rw [fe_nextNode_other pc crypto fst _ d i hb hid]
      exact ⟨w0, k0, fun c h r hx hh => hsub (s0 c h r hx hh)⟩
  ·
    rw [hlen] at hi
    rw [hN h hh, hP]
    have hlift : ∀ k r, (h, i, k, r) ∈ fst.extra.replied →
        ((((fst.nodes[h]!.get!).kept.getD i Dafny.Map.empty).get? k).isSome = true ∨
        ∃ k' r', (h, i, k', r') ∈ fst'.extra.replied ∧
          k + fst.extra.params.allotment ≤ k') := by
      intro k r hm
      rcases hK h hh i k r hm hi with a | ⟨k', r', hm', hle⟩
      · exact Or.inl a
      · exact Or.inr ⟨k', r', hsub hm', hle⟩
    by_cases hid : h = d
    · subst hid
      obtain ⟨-, d2, d3⟩ := fe_next_dest pc crypto fst h fctx fl fabs (fst.nodes[h]!.get!)
      by_cases hto : LIsTimeout fl
      · obtain ⟨-, k1, -⟩ := d2 hto
        rw [k1]
        rcases hrep _ hx with hx | hx
        · exact hlift k r hx
        · exact (hx.1 hto).elim
      · obtain ⟨-, -, k1⟩ := d3 hto
        rw [k1]
        have hcov : ∀ k, (((fst.nodes[h]!.get!).kept.getD i Dafny.Map.empty).get?
              k).isSome = true ∨ (∃ r, ((i, k), r) ∈ fctx.results ()) →
            (((FrontendAPI.keepResults fst.extra.params.allotment (fst.nodes[h]!.get!).kept
              (fctx.results ())).getD i Dafny.Map.empty).get? k).isSome = true ∨
            ∃ k' r', (h, i, k', r') ∈ fst'.extra.replied ∧
              k + fst.extra.params.allotment ≤ k' := by
          intro k hk
          rcases hk with hk | ⟨r0, hr0⟩
          · rcases keepResults_cover _ _ _ i k hk with a | ⟨k2, r2, hm2, hle⟩
            · exact Or.inl a
            · exact Or.inr ⟨k2, r2, hadd hto (h, i, k2, r2) rfl hi hm2, hle⟩
          · rcases keepResults_new _ _ _ i k r0 hr0 with a | ⟨k2, r2, hm2, hle⟩
            · exact Or.inl a
            · exact Or.inr ⟨k2, r2, hadd hto (h, i, k2, r2) rfl hi hm2, hle⟩
        rcases hrep _ hx with hx | ⟨-, -, -, hx⟩
        · rcases hlift k r hx with a | b
          · exact hcov k (Or.inl a)
          · exact Or.inr b
        · exact hcov k (Or.inr ⟨r, hx⟩)
    · rw [fe_nextNode_other pc crypto fst _ d h hb hid]
      rcases hrep _ hx with hx | ⟨-, hx, -⟩
      · exact hlift k r hx
      · exact (hid hx).elim

theorem feN_eq {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result)
    (h : NodeID) (hh : h < st.nodes.length ∧ st.nodes[h]!.isSome = true) :
    feN st h = (st.nodes[h]!.get hh.2).first := by
  obtain ⟨hl, hs, hg⟩ := nodes_honest_fe st
  have h0 : (fSt st).nodes[h]!.isSome = true := by rw [hs h hh.1]; exact hh.2
  unfold feN
  rw [option_get!_of_isSome _ h0]
  exact hg h hh h0

theorem lsN_eq {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result)
    (i : NodeID) (s : StackNode Machine Result) (hs : HonestNode (sSt st).nodes i s) :
    lsN st i = s :=
  (honestNode_iff_get!.1 hs).2.2

abbrev SHonest {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result)
    (i : NodeID) : Prop :=
  i < (rDir st).size ∧ ((sSt st).nodes[i]!).isSome = true

theorem sHonest_iff {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) (i : NodeID) :
    SHonest st i ↔ ∃ s, HonestNode (sSt st).nodes i s := by
  rw [honestNode_iff_guard, sSt_nodes_length]

theorem honestAt_toF {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) (i : NodeID) (hi : SHonest st i) :
    toF st i < st.nodes.length ∧ st.nodes[toF st i]!.isSome = true := by
  obtain ⟨s, hs⟩ := (sHonest_iff st i).1 hi
  obtain ⟨-, f, hf⟩ := (honest_sSt st i s).1 hs
  exact ⟨hf.lt, hf.isSome⟩

theorem toF_mem_reps {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result)
    (hR : repsOf st = (List.range st.nodes.length).filter (fun j => (toM st j).isSome))
    (hsub : ZeroExtensionRanks.Sub (rDir st) (nDir st)) (i : NodeID)
    (hi : SHonest st i) : toF st i ∈ (fSt st).extra.params.replicas := by
  show toF st i ∈ repsOf st
  rw [hR, List.mem_filter, List.mem_range, toM_toF hsub hi.1]
  exact ⟨(honestAt_toF st i hi).1, rfl⟩

theorem ls_honestN {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result)
    (h : NodeID) (hh : SHonest st h) : HonestNode (sSt st).nodes h (lsN st h) := by
  obtain ⟨s, hs⟩ := (sHonest_iff st h).1 hh
  rw [lsN_eq st h s hs]
  exact hs

theorem ls_honestN_inv {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result)
    (h : NodeID) (node : StackNode Machine Result)
    (hn : HonestNode (sSt st).nodes h node) : SHonest st h ∧ node = lsN st h :=
  ⟨(sHonest_iff st h).2 ⟨node, hn⟩, by rw [lsN_eq st h node hn]⟩

theorem fSt_length {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result) :
    (fSt st).nodes.length = st.nodes.length := (nodes_honest_fe st).1

theorem honestAt_step {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result)) :
    HonestAt (nextState A pcall0 cparams crypto codec st tr qy) = HonestAt st := by
  obtain ⟨-, -, hlen, hsome⟩ := nextState_params A pcall0 cparams crypto codec st tr qy
  funext i
  apply propext
  unfold HonestAt
  constructor
  · rintro ⟨a, b⟩
    have a' : i < st.nodes.length := by rw [← hlen]; exact a
    exact ⟨a', by rw [← hsome i a']; exact b⟩
  · rintro ⟨a, b⟩
    exact ⟨by rw [hlen]; exact a, by rw [hsome i a]; exact b⟩

theorem sHonest_step {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result)) :
    SHonest (nextState A pcall0 cparams crypto codec st tr qy) = SHonest st := by
  have hEx := honest_iff_of_isSome
    (sSt_isSome_next A pcall0 cparams crypto codec st tr qy)
  funext i
  apply propext
  rw [sHonest_iff, sHonest_iff]
  exact hEx i

theorem sSt_isSome_step {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (i : Nat) :
    ((sSt (nextState A pcall0 cparams crypto codec st tr qy)).nodes[i]!).isSome =
      ((sSt st).nodes[i]!).isSome := by
  have hm := sSt_isSome_next A pcall0 cparams crypto codec st tr qy
  have e := congrArg (fun x => x[i]?) hm
  simp only [List.getElem?_map] at e
  rw [getElem!_def, getElem!_def]
  rcases h1 : (sSt (nextState A pcall0 cparams crypto codec st tr qy)).nodes[i]? with
    _ | a <;> rcases h2 : (sSt st).nodes[i]? with _ | b <;> rw [h1, h2] at e <;>
    simp_all

theorem fe_step_parts {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) (dest : NodeID)
    (ctx : ReplicationServiceAPI.Context A.Operation)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P1 P3 P5)
    (q : Query A.Result) (hh : HonestAt st dest) (hs : Seated st) :
    let st' := nextState A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ (some q)
    let ftr := fTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ (some q)
    (fSt st').nodes.length = (fSt st).nodes.length ∧
    (∀ i, HonestAt st i → (fSt st').nodes[i]!.get! = AbstractFrontend.nextNode
      (fepCall pcall0 codec) crypto (fSt st) ftr i ((fSt st).nodes[i]!.get!)) ∧
    (fSt st').extra.replied = AbstractFrontend.nextReplied (fSt st) ftr ∧
    (fSt st').extra.params = (fSt st).extra.params ∧
    ftr = { base := .local_ dest (cCtx A.opcodec crypto codec ⟨.local_ dest ctx l, abs⟩ q).first
              (relabel l (match l with | .message _ _ msg _ => IsFEMsg codec msg
                                       | _ => True)),
            abs := abs.first } := by
  intro st' ftr
  obtain ⟨-, -, hlen, hsome⟩ := nextState_params A pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q)
  obtain ⟨hfe, hnode⟩ := child_step_local_fe A pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial
  have hlab := (child_labels A pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial hh rfl hs).2.2
  refine ⟨by rw [fSt_length, fSt_length]; exact hlen, fun i hi => ?_, ?_, ?_, hlab⟩
  · have hi' : st'.nodes[i]!.isSome = true := by rw [hsome i hi.1]; exact hi.2
    have e1 : (fSt st').nodes[i]!.get! = feN st' i := rfl
    have e0 : (fSt st).nodes[i]!.get! = feN st i := rfl
    rw [e1, e0, feN_eq st' i ⟨by rw [hlen]; exact hi.1, hi'⟩, feN_eq st i hi]
    exact hnode i hi hi'
  · exact fe_replied_local A pcall0 cparams crypto codec st dest ctx l abs (some q) hh
  · show st'.extra.first.params = st.extra.first.params
    rw [hfe]
    unfold AbstractFrontend.nextBase
    split
    · rfl
    · split_ifs <;> rfl

theorem nodes_byz {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h3 : InvarHelper A st)
    (hva : VouchedAuthentic st) (hsub : ZeroExtensionRanks.Sub (rDir st) (nDir st))
    (hh : ¬ (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
      | .global _ => False)) :
    (nextState A pcall0 cparams crypto codec st tr qy).nodes = st.nodes ∧
    (sSt (nextState A pcall0 cparams crypto codec st tr qy)).nodes = (sSt st).nodes ∧
    (fSt (nextState A pcall0 cparams crypto codec st tr qy)).nodes = (fSt st).nodes ∧
    (∀ i, lsN (nextState A pcall0 cparams crypto codec st tr qy) i = lsN st i) ∧
    (∀ j, feN (nextState A pcall0 cparams crypto codec st tr qy) j = feN st j) := by
  have e1 := (invar_byzantine A pcall0 cparams crypto codec st tr qy hh h3
    hva hsub).2.2.2.2.1
  have hsn : (sSt (nextState A pcall0 cparams crypto codec st tr qy)).nodes =
      (sSt st).nodes := by
    obtain ⟨-, -, hnd, hrd, -, -⟩ :=
      nextState_zdirs A pcall0 cparams crypto codec st tr qy
    rw [sSt_nodes, sSt_nodes, hnd, hrd, e1]
  have hfn : (fSt (nextState A pcall0 cparams crypto codec st tr qy)).nodes =
      (fSt st).nodes := by
    simp only [fSt, AbstractProtocol2OptionalBroadcast.state1, e1]
  refine ⟨e1, hsn, hfn, fun i => ?_, fun j => ?_⟩
  · simp only [lsN, hsn]
  · simp only [feN, hfn]

theorem fe_step_frame {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h3 : InvarHelper A st)
    (hva : VouchedAuthentic st) (hsub : ZeroExtensionRanks.Sub (rDir st) (nDir st))
    (hh : ¬ (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
      | .global _ => False)) :
    (fSt (nextState A pcall0 cparams crypto codec st tr qy)).nodes = (fSt st).nodes ∧
    (fSt (nextState A pcall0 cparams crypto codec st tr qy)).extra = (fSt st).extra := by
  refine ⟨(nodes_byz A pcall0 cparams crypto codec st tr qy h3 hva hsub hh).2.2.1, ?_⟩
  show (nextState A pcall0 cparams crypto codec st tr qy).extra.first = st.extra.first
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact (child_step_global A pcall0 cparams crypto codec st
      ⟨.global g, abs⟩ qy trivial).2.2.2.2.1
  · obtain ⟨hfe, -⟩ := child_step_local_fe A pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy trivial
    rw [hfe]
    obtain ⟨c3, l3, hb3⟩ :=
      child_dest A pcall0 cparams crypto codec st dest ctx l abs qy
    have hnf : ¬ ∃ node, HonestNode (fSt st).nodes dest node := by
      rw [honestNode_iff_guard, (nodes_honest_fe st).1]
      intro h0
      exact hh ⟨h0.1, by rw [← (nodes_honest_fe st).2.1 dest h0.1]; exact h0.2⟩
    simp only [AbstractFrontend.nextBase, hb3, hnf, not_false_eq_true, ↓reduceIte]
    rfl

theorem fe_invs_step {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A).Qyp crypto
        codec pcall0) st tr.base qy)
    (h3 : InvarHelper A st)
    (hva : VouchedAuthentic st) (hz : ZShape crypto st) :
    let st' := nextState A pcall0 cparams crypto codec st tr qy
    (FWin (fSt st) (HonestAt st) → FWin (fSt st') (HonestAt st')) ∧
    (FColl (fSt st) (HonestAt st) → FColl (fSt st') (HonestAt st')) ∧
    (FKept (fSt st) (HonestAt st) → FKept (fSt st') (HonestAt st')) := by
  intro st'
  have hH : HonestAt st' = HonestAt st :=
    honestAt_step A pcall0 cparams crypto codec st tr qy
  simp only [st'] at hH ⊢
  rw [hH]
  by_cases hh : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
      | .global _ => False)
  · rcases tr with ⟨base, abs⟩
    rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
    · exact hh.elim
    have hq : qy.isSome = true := h2.1.mp hh
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
    have hqv := h2.2 q rfl
    obtain ⟨-, -, -, -, -, -, -, hRA, -⟩ := query_parts_fe A pcall0 crypto codec st
      dest (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q hqv hh
    obtain ⟨hlen, hN, hR, hP, hftr⟩ :=
      fe_step_parts A pcall0 cparams crypto codec st dest ctx l abs q hh hz.2.2
    rw [hftr] at hN hR
    exact fe_live_step (fepCall pcall0 codec) crypto (fSt st) _ dest _ _ abs.first
      (HonestAt st) (fun i hi => fe_honest st i hi) hlen hN hR hP hRA
  · obtain ⟨e1, e2⟩ := fe_step_frame A pcall0 cparams crypto codec st tr qy h3 hva hz.1 hh
    unfold FWin FColl FKept
    rw [e1, e2]
    exact ⟨id, id, id⟩

theorem stepped_node {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) (dest : NodeID)
    (ctx : ReplicationServiceAPI.Context A.Operation)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P1 P3 P5)
    (q : Query A.Result) (hh : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A).Qyp crypto
        codec pcall0) st (.local_ dest ctx l) (some q))
    (hva : VouchedAuthentic st) (hz : ZShape crypto st)
    (i : NodeID) (hv : toM st dest = some i) (s s' : StackNode A.Machine A.Result)
    (hs : HonestNode (sSt st).nodes i s)
    (hs' : HonestNode (sSt (nextState A pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ (some q))).nodes i s') :
    let lctx := (cCtx A.opcodec crypto codec ⟨.local_ dest ctx l, abs⟩ q).second
    let L := relabel (ZeroExtensionSpec.projLocal (nDir st) (rDir st) l)
      (match (generalizing := false) l with
       | .message _ _ msg _ => IsLSMsg codec msg | _ => True)
    (LIsTimeout L ∧ s' = s) ∨
    (¬ LIsTimeout L ∧ ∃ a : Option AbstractReplica.Advance,
      (∀ adv, a = some adv → AbstractReplica.AdvanceOk (sSt st) s adv) ∧
      ((match (generalizing := false) L with
        | .message _ _ _ _ => true | _ => false) = false → a = none) ∧
      s' = AbstractReplica.nodeAfter (wf A.opcodec) (sSt st) lctx.incoming
        lctx.checkRequest L abs.second.first.relayed s (AbstractReplica.steppedOf a s)
        (AbstractReplica.reachOf a s)) := by
  dsimp only
  obtain ⟨-, -, -, -, -, -, hsome, -, -, -, hstep⟩ :=
    ls_local A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ (some q)
      hh h2 hva hz
  have hi' : (nextState A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      (some q)).nodes[dest]!.isSome = true := by rw [hsome dest hh.1]; exact hh.2
  obtain ⟨-, -, hmem⟩ := hstep hh hi'
  obtain ⟨s0, -, hs0, hlb, hnone, -, -, hfirst⟩ := hmem i hv
  rw [HonestNode.unique hs0 hs] at hfirst hnone
  have hf := hfirst s' hs'
  have hltr := ((child_labels A pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial hh rfl hz.2.2).1 i hv s hs)
  rw [hltr] at hf hnone hlb
  simp only at hf hnone hlb
  obtain ⟨-, -, hrun, -, -⟩ := hlb
  generalize ha : AbstractReplica.advancedAt _ _ _ _ _ _ _ = a at hf hnone
  split at hf
  · next t heq =>
    left
    exact ⟨cast (congrArg LIsTimeout heq.symm) trivial, hf⟩
  · next hnt =>
    right
    refine ⟨?_, a, fun adv hadv => AbstractReplica.advancedAt_ok _ _ _ _ _ _ _ _
      (ha.trans hadv), fun hm => hnone (hrun.symm.trans hm), hf⟩
    intro hT
    unfold LIsTimeout at hT
    split at hT
    · next t heq' => exact hnt t heq'
    · exact hT

theorem ls_dest_frontier {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) (dest : NodeID)
    (ctx : ReplicationServiceAPI.Context A.Operation)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P1 P3 P5)
    (q : Query A.Result) (hh : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A).Qyp crypto
        codec pcall0) st (.local_ dest ctx l) (some q))
    (hva : VouchedAuthentic st) (hI : SizesFit st) (hz : ZShape crypto st)
    (i : NodeID) (hv : toM st dest = some i) (s s' : StackNode A.Machine A.Result)
    (hs : HonestNode (sSt st).nodes i s)
    (hs' : HonestNode (sSt (nextState A pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ (some q))).nodes i s')
    (src : Nat) (hsrc : src < st.nodes.length) :
    s.frontier src ≤ s'.frontier src := by
  rcases stepped_node A pcall0 cparams crypto codec st dest ctx l abs q hh h2 hva hz i hv
    s s' hs hs' with ⟨-, e⟩ | ⟨-, a, hok, -, e⟩
  · rw [e]
  · rw [e]
    show s.frontier src ≤ AbstractReplica.reachOf a s src
    rcases a with _ | adv
    · exact le_refl _
    · obtain ⟨h1, h2, -⟩ := hok adv rfl src
        (by rw [show (sSt st).extra.first.params.issuers = st.nodes.length from hI.1]
            exact hsrc)
      exact h1.trans h2

theorem nodeAfter_keep {P1 P3 Machine Result Nonce : Type} (wf : Runtime.Message → Bool)
    (ast : AbstractReplica.State P1 P3 Machine Result)
    (inc : Unit → Option CoreAPI.Candidate) (chk : ReplicatedLogServiceAPI.CheckQ)
    (ll : EnumeratedNetwork.LocalTransition Nonce) (relayed : Option CoreAPI.Key)
    (nd : AbstractReplica.Node) (cm f' : NodeID → Counter) (k : CoreAPI.Key)
    (hk : k ∈ nd.held) (he : f' k.1 ≤ k.2) :
    k ∈ (AbstractReplica.nodeAfter wf ast inc chk ll relayed nd cm f').held := by
  simp only [AbstractReplica.nodeAfter, Finset.mem_filter, Finset.mem_union]
  exact ⟨Or.inl (Or.inl hk), he⟩

theorem ls_held_next {P1 P3 Machine Result Nonce : Type} (wf : Runtime.Message → Bool)
    (ast : AbstractReplica.State P1 P3 Machine Result)
    (inc : Unit → Option CoreAPI.Candidate) (chk : ReplicatedLogServiceAPI.CheckQ)
    (ll : EnumeratedNetwork.LocalTransition Nonce) (relayed : Option CoreAPI.Key)
    (nd : AbstractReplica.Node) (cm f' : NodeID → Counter)
    (hING : ∀ c, inc () = some c → c.ok () = true →
      chk c.proof () = some c.val ∧ ReplicatedLogServiceAPI.keyOfVal c.val = c.key) :
    let n' := AbstractReplica.nodeAfter wf ast inc chk ll relayed nd cm f'
    (∀ k ∈ n'.held, n'.frontier k.1 ≤ k.2) ∧
    ∃ (knew : Option CoreAPI.Key) (K : Finset CoreAPI.Key), K ⊆ nd.held ∧
      (∀ k ∈ nd.held, cm k.1 ≤ k.2 → k ∈ K) ∧
      (∀ k ∈ n'.held, k ∈ nd.held ∨ knew = some k) ∧
      (∀ k, knew = some k → k.1 < ast.extra.first.params.issuers ∧
        ReplicatedLogServiceAPI.heldOf K k.1 < ast.extra.first.params.allotment ∧
        ∃ p v, chk p () = some v ∧ ReplicatedLogServiceAPI.keyOfVal v = k) := by
  intro n'
  refine ⟨fun k hk => ?_, ?_⟩
  · simp only [n', AbstractReplica.nodeAfter, Finset.mem_filter] at hk
    exact hk.2
  suffices hS : ∃ knew : Option CoreAPI.Key, (∀ k ∈ n'.held, k ∈ nd.held ∨ knew = some k) ∧
      (∀ k, knew = some k → k.1 < ast.extra.first.params.issuers ∧
        ReplicatedLogServiceAPI.heldOf (nd.held.filter (fun k => k.2 ≥ cm k.1)) k.1 <
          ast.extra.first.params.allotment ∧
        ∃ p v, chk p () = some v ∧ ReplicatedLogServiceAPI.keyOfVal v = k) by
    obtain ⟨knew, b, c⟩ := hS
    exact ⟨knew, _, Finset.filter_subset _ _,
      fun k hk he => Finset.mem_filter.2 ⟨hk, he⟩, b, c⟩
  cases ll with
  | timeout t =>
    refine ⟨none, fun k hk => ?_, fun k hk => by cases hk⟩
    simp only [n', AbstractReplica.nodeAfter, Finset.mem_filter, Finset.mem_union] at hk
    simpa using hk.1
  | interrupt =>
    rcases hc : inc () with _ | c
    · refine ⟨none, fun k hk => ?_, fun k hk => by cases hk⟩
      simp only [n', AbstractReplica.nodeAfter, hc,
        Finset.mem_filter, Finset.mem_union] at hk
      simpa using hk.1
    · by_cases hA : AbstractReplica.AdmitOk wf ast nd cm c
      · refine ⟨some c.key, fun k hk => ?_, fun k hk => ?_⟩
        · simp only [n', AbstractReplica.nodeAfter, hc, hA, ↓reduceIte,
            Finset.mem_filter, Finset.mem_union] at hk
          rcases hk.1 with (h | h) | h
          · exact Or.inl h
          · right; simp only [Finset.mem_singleton] at h; rw [h]
          · simp at h
        · cases hk
          obtain ⟨⟨r1, -, -, -, r5⟩, -, hok⟩ := hA
          exact ⟨r1, r5, c.proof, c.val, (hING c hc hok).1, (hING c hc hok).2⟩
      · refine ⟨none, fun k hk => ?_, fun k hk => by cases hk⟩
        simp only [n', AbstractReplica.nodeAfter, hc, hA, ↓reduceIte,
          Finset.mem_filter, Finset.mem_union] at hk
        simpa using hk.1
  | message cr s m p =>
    rcases hr : relayed with _ | k0
    · refine ⟨none, fun k hk => ?_, fun k hk => by cases hk⟩
      simp only [n', AbstractReplica.nodeAfter, hr,
        Finset.mem_filter, Finset.mem_union] at hk
      simpa using hk.1
    · by_cases hA : AbstractReplica.RelayOk ast chk nd cm k0
      · refine ⟨some k0, fun k hk => ?_, fun k hk => ?_⟩
        · simp only [n', AbstractReplica.nodeAfter, hr, hA, ↓reduceIte,
            Finset.mem_filter, Finset.mem_union] at hk
          rcases hk.1 with (h | h) | h
          · exact Or.inl h
          · simp at h
          · right; simp only [Finset.mem_singleton] at h; rw [h]
        · cases hk
          obtain ⟨⟨r1, -, -, -, r5⟩, p0, v0, hp, hk⟩ := hA
          exact ⟨r1, r5, p0, v0, hp, hk⟩
      · refine ⟨none, fun k hk => ?_, fun k hk => by cases hk⟩
        simp only [n', AbstractReplica.nodeAfter, hr, hA, ↓reduceIte,
          Finset.mem_filter, Finset.mem_union] at hk
        simpa using hk.1

theorem heldOf_bound (H' K : Finset CoreAPI.Key) (knew : Option CoreAPI.Key)
    (s allot : Nat) (hsub : ∀ k ∈ H', k ∈ K ∨ knew = some k)
    (hK : ReplicatedLogServiceAPI.heldOf K s ≤ allot)
    (hnew : ∀ k, knew = some k → k.1 = s →
      ReplicatedLogServiceAPI.heldOf K s < allot) :
    ReplicatedLogServiceAPI.heldOf H' s ≤ allot := by
  unfold ReplicatedLogServiceAPI.heldOf at *
  by_cases hn : ∃ k, knew = some k ∧ k.1 = s
  · obtain ⟨k, hk, hks⟩ := hn
    have h1 : H'.filter (fun k => k.1 = s) ⊆ insert k (K.filter (fun k => k.1 = s)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rcases hsub x hx.1 with h | h
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨h, hx.2⟩)
      · rw [hk] at h; cases h; exact Finset.mem_insert_self _ _
    have := hnew k hk hks
    have h2 := Finset.card_le_card h1
    have h3 := Finset.card_insert_le k (K.filter (fun k => k.1 = s))
    omega
  · have h1 : H'.filter (fun k => k.1 = s) ⊆ K.filter (fun k => k.1 = s) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      rcases hsub x hx.1 with h | h
      · exact ⟨h, hx.2⟩
      · exact absurd ⟨x, h, hx.2⟩ hn
    exact le_trans (Finset.card_le_card h1) hK

theorem heldOf_mono (K K' : Finset CoreAPI.Key) (s : Nat) (h : K' ⊆ K) :
    ReplicatedLogServiceAPI.heldOf K' s ≤ ReplicatedLogServiceAPI.heldOf K s := by
  unfold ReplicatedLogServiceAPI.heldOf
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem fe_honestN {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result)
    (j : NodeID) (hj : HonestAt st j) : HonestNode (fSt st).nodes j (feN st j) :=
  honestNode_iff_get!.2 ⟨by rw [fSt_length]; exact hj.1,
    by rw [(nodes_honest_fe st).2.1 j hj.1]; exact hj.2, rfl⟩

theorem ls_ctx_facts {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) (dest : NodeID)
    (ctx : ReplicationServiceAPI.Context A.Operation)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P1 P3 P5)
    (q : Query A.Result) (hh : HonestAt st dest)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A).Qyp crypto
        codec pcall0) st (.local_ dest ctx l) (some q))
    (hvc : VouchedChecks pcall0 codec st) (hz : ZShape crypto st)
    (i : NodeID) (hv : toM st dest = some i) :
    let lctx := (cCtx A.opcodec crypto codec ⟨.local_ dest ctx l, abs⟩ q).second
    (∀ p v, lctx.checkRequest p () = some v →
      (fepCall pcall0 codec).unseal_ st.extra.first.priv p = some v ∧
      ∀ j, HonestAt st j → (ClientValueCodec.decode v).src = j →
        (ClientValueCodec.decode v).cnt < (feN st j).submitted) ∧
    (∀ c, lctx.incoming () = some c → c.ok () = true →
      lctx.checkRequest c.proof () = some c.val ∧
        ReplicatedLogServiceAPI.keyOfVal c.val = c.key) := by
  intro lctx
  have hqv := h2.2 q rfl
  obtain ⟨-, -, hchk, -, hUA, -⟩ := query_parts_fe A pcall0 crypto codec st dest
    (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q hqv hh
  have hcs := ls_context_step A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
    (some q) h2 hvc hz.2.2
  obtain ⟨n, hn⟩ := honestNode_iff_guard.2 hh
  obtain ⟨s, -, hsi⟩ := seat_member hz.2.2 hn hv
  have hltr := ((child_labels A pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial hh rfl hz.2.2).1 i hv s hsi)
  rw [hltr] at hcs
  simp only [AbstractReplicatedLogService.ContextStep] at hcs
  have hhl : ∃ node, HonestNode (lSt st).nodes i node :=
    ⟨AbstractReplica.toLS s, (nodes_honest st).2.1 i _ hsi⟩
  obtain ⟨⟨-, -, -, -, hiii, -⟩, -⟩ := hcs hhl
  obtain ⟨q2, -, hq2, -, -, -⟩ := query_parts A pcall0 cparams crypto codec st dest _
    q hqv hz.2.2 hn hv
  have hlc : ∀ p, lctx.checkRequest p () = q.first.checkRequest p () := by
    intro p
    simp only [lctx]
    rw [cCtx_checkRequest A crypto codec dest ctx l abs q hq2]
    rfl
  refine ⟨fun p v hpv => ?_, hiii⟩
  rw [hlc, hchk] at hpv
  refine ⟨hpv, fun j hj hs => ?_⟩
  have := (hUA p v hpv).2.2 (feN st j) (by rw [hs]; exact fe_honestN st j hj)
  exact this.2.1

theorem heldBounds_step {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Operation] [DecidableEq A.Machine] [DecidableEq A.Result]
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A).Qyp crypto
        codec pcall0) st tr.base qy)
    (h3 : InvarHelper A st)
    (hva : VouchedAuthentic st) (hvc : VouchedChecks pcall0 codec st)
    (hb : HeldBounds st) (hI : ∀ {i : Nat}, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      SizesFit st) (hz : ZShape crypto st) :
    HeldBounds (nextState A pcall0 cparams crypto codec st tr qy) := by
  obtain ⟨hp1, -, hlen, hsome⟩ := nextState_params A pcall0 cparams crypto codec st tr qy
  intro j s' hs'
  rw [hlen, hp1]
  by_cases hh : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
      | .global _ => False)
  swap
  ·
    obtain ⟨e1, hsn, -, -, hfe⟩ :=
      nodes_byz A pcall0 cparams crypto codec st tr qy h3 hva hz.1 hh
    rw [hsn] at hs'
    obtain ⟨b1, b2, b3⟩ := hb j s' hs'
    refine ⟨b1, b2, fun k hk hk1 hk2 => ?_⟩
    rw [hfe]
    exact b3 k hk hk1 (by rw [← e1]; exact hk2)
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact hh.elim
  have hq : qy.isSome = true := h2.1.mp hh
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
  obtain ⟨-, hN, -, -, -⟩ :=
    fe_step_parts A pcall0 cparams crypto codec st dest ctx l abs q hh hz.2.2
  have hsubm : ∀ k, HonestAt st k → (feN st k).submitted ≤
      (feN (nextState A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        (some q)) k).submitted := by
    intro k hk
    show (fSt st).nodes[k]!.get!.submitted ≤ ((fSt _).nodes[k]!.get!).submitted
    rw [hN k hk]
    exact fe_nextNode_submitted_ge _ _ _ _ _ _
  have hfin : ∀ (n : StackNode A.Machine A.Result),
      (∀ k ∈ n.held, k.1 < st.nodes.length ∧ n.frontier k.1 ≤ k.2) →
      (∀ s, ReplicatedLogServiceAPI.heldOf n.held s ≤
        st.extra.second.a.first.params.allotment) →
      (∀ k ∈ n.held, k.1 < st.nodes.length → st.nodes[k.1]!.isSome = true →
        k.2 < (feN st k.1).submitted) →
      (∀ k ∈ n.held, k.1 < st.nodes.length ∧ n.frontier k.1 ≤ k.2) ∧
      (∀ s, ReplicatedLogServiceAPI.heldOf n.held s ≤
        st.extra.second.a.first.params.allotment) ∧
      (∀ k ∈ n.held, k.1 < st.nodes.length →
        (nextState A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
          (some q)).nodes[k.1]!.isSome = true →
        k.2 < (feN (nextState A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
          (some q)) k.1).submitted) := fun n b1 b2 b3 =>
    ⟨b1, b2, fun k hk hk1 hk2' => by
      have hk2 : st.nodes[k.1]!.isSome = true := by rw [← hsome _ hk1]; exact hk2'
      exact lt_of_lt_of_le (b3 k hk hk1 hk2) (hsubm k.1 ⟨hk1, hk2⟩)⟩
  obtain ⟨-, -, -, -, -, -, -, -, hsother, -, hstep⟩ :=
    ls_local A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ (some q)
      hh h2 hva hz
  by_cases hv : toM st dest = some j
  swap
  · obtain ⟨b1, b2, b3⟩ := hb j s' (hsother j s' hs' hv)
    exact hfin _ b1 b2 b3
  have hi2 : (nextState A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      (some q)).nodes[dest]!.isSome = true := by rw [hsome dest hh.1]; exact hh.2
  obtain ⟨-, -, hmem⟩ := hstep hh hi2
  obtain ⟨s, -, hsj, -⟩ := hmem j hv
  obtain ⟨b1, b2, b3⟩ := hb j s hsj
  obtain ⟨hchk, hING⟩ :=
    ls_ctx_facts A pcall0 cparams crypto codec st dest ctx l abs q hh h2 hvc hz j hv
  have hI' : (sSt st).extra.first.params.issuers = st.nodes.length := (hI hh).1
  rcases stepped_node A pcall0 cparams crypto codec st dest ctx l abs q hh h2 hva hz j hv
    s s' hsj hs' with ⟨-, e⟩ | ⟨-, a, hok, -, e⟩
  · rw [e]; exact hfin _ b1 b2 b3
  rw [e]
  obtain ⟨hk1, knew, K, hKs, hKin, hkn, hknew⟩ := ls_held_next (wf A.opcodec) (sSt st)
    _ _ _ abs.second.first.relayed s (AbstractReplica.steppedOf a s)
    (AbstractReplica.reachOf a s) hING
  rw [hI'] at hknew
  have hcr : ∀ src, src < st.nodes.length →
      AbstractReplica.steppedOf a s src ≤ AbstractReplica.reachOf a s src := by
    intro src hsrc
    rcases a with _ | adv
    · exact le_refl _
    · exact (hok adv rfl src (by rw [hI']; exact hsrc)).2.1
  refine ⟨fun k hk => ⟨?_, hk1 k hk⟩, fun s0 => ?_, fun k hk hkl hks' => ?_⟩
  · rcases hkn k hk with h | h
    · exact (b1 k h).1
    · exact (hknew k h).1
  · refine heldOf_bound _ K knew s0 _ (fun k hk => ?_)
      (le_trans (heldOf_mono _ _ _ hKs) (b2 s0)) (fun k hk hks0 => ?_)
    · rcases hkn k hk with h | h
      · left
        have hkl := (b1 k h).1
        exact hKin k h (le_trans (hcr k.1 hkl) (hk1 k hk))
      · exact Or.inr h
    · obtain ⟨-, hroom, -⟩ := hknew k hk
      rw [hks0] at hroom
      exact hroom
  · have hks : st.nodes[k.1]!.isSome = true := by rw [← hsome _ hkl]; exact hks'
    rcases hkn k hk with h | h
    · exact lt_of_lt_of_le (b3 k h hkl hks) (hsubm k.1 ⟨hkl, hks⟩)
    · obtain ⟨-, -, p, v, hpv, hkv⟩ := hknew k h
      obtain ⟨-, hsb⟩ := hchk p v hpv
      have e : k = ((ClientValueCodec.decode v).src, (ClientValueCodec.decode v).cnt) :=
        hkv.symm
      subst e
      exact lt_of_lt_of_le (hsb _ ⟨hkl, hks⟩ rfl) (hsubm _ ⟨hkl, hks⟩)

theorem liveOk_step {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Operation] [DecidableEq A.Machine] [DecidableEq A.Result]
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A).Qyp crypto
        codec pcall0) st tr.base qy)
    (h3 : InvarHelper A st)
    (hva : VouchedAuthentic st) (hvc : VouchedChecks pcall0 codec st)
    (hl : LiveOk st) (hI : ∀ {i : Nat}, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      SizesFit st) (hz : ZShape crypto st) :
    LiveOk (nextState A pcall0 cparams crypto codec st tr qy) := by
  obtain ⟨⟨hal, hw⟩, hc, hk, hb⟩ := hl
  obtain ⟨w', c', k'⟩ := fe_invs_step A pcall0 cparams crypto codec st tr qy h2 h3 hva hz
  have hfp : (nextState A pcall0 cparams crypto codec st tr qy).extra.first.params =
      st.extra.first.params := by
    by_cases hh : (match tr.base with
        | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
        | .global _ => False)
    · rcases tr with ⟨base, abs⟩
      rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
      · exact hh.elim
      have hq : qy.isSome = true := h2.1.mp hh
      obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
      exact (fe_step_parts A pcall0 cparams crypto codec st dest ctx l abs q hh
        hz.2.2).2.2.2.1
    · exact congrArg (·.params) (fe_step_frame A pcall0 cparams crypto codec st tr qy h3
        hva hz.1 hh).2
  refine ⟨⟨?_, w' hw⟩, c' hc, k' hk,
    heldBounds_step A pcall0 cparams crypto codec st tr qy h2 h3 hva hvc hb hI hz⟩
  rw [hfp, (nextState_params A pcall0 cparams crypto codec st tr qy).1]
  exact hal

end ReplicationServiceRestriction
