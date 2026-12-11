import Lib4H.HotStuffLogService.MeasureV2

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace AheadCount

abbrev Key := RClientsAPI.Key

def aheadL (l : List Key) (k0 : Key) : List Key :=
  if k0 ∈ l then l.takeWhile (fun x => decide (x ≠ k0)) else []

theorem remove_eq_filter (l : List Key) (key : Key) :
    RClientsImplementation.remove l key = l.filter (fun x => decide (x ≠ key)) := by
  induction l with
  | nil => rw [RClientsImplementation.remove]; simp
  | cons x xs ih =>
    rw [RClientsImplementation.remove]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte, List.getElem_cons_zero,
      List.drop_succ_cons, List.drop_zero, ih]
    by_cases h : x = key <;> simp [h, List.filter_cons]

theorem takeWhile_filter (l : List Key) (k0 : Key) (p : Key → Bool) (hp : p k0 = true) :
    (l.filter p).takeWhile (fun x => decide (x ≠ k0)) =
      (l.takeWhile (fun x => decide (x ≠ k0))).filter p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = k0
    · subst hx; simp [List.filter_cons, hp]
    · by_cases hpx : p x = true
      · have q : (fun x => decide (x ≠ k0)) x = true := by simpa using hx
        rw [List.filter_cons_of_pos hpx, List.takeWhile_cons_of_pos (p := fun x => decide (x ≠ k0)) q,
          List.takeWhile_cons_of_pos (p := fun x => decide (x ≠ k0)) q, List.filter_cons_of_pos hpx, ih]
      · have q : (fun x => decide (x ≠ k0)) x = true := by simpa using hx
        have hpx' : ¬ p x = true := hpx
        rw [List.filter_cons_of_neg hpx', ih, List.takeWhile_cons_of_pos (p := fun x => decide (x ≠ k0)) q,
          List.filter_cons_of_neg hpx']

theorem aheadL_filter (l : List Key) (k0 : Key) (p : Key → Bool) :
    (aheadL (l.filter p) k0).Sublist (aheadL l k0) := by
  unfold aheadL
  by_cases h : k0 ∈ l.filter p
  · have h' : k0 ∈ l := (List.mem_filter.1 h).1
    have hp : p k0 = true := (List.mem_filter.1 h).2
    rw [if_pos h, if_pos h', takeWhile_filter l k0 p hp]
    exact List.filter_sublist
  · rw [if_neg h]; exact List.nil_sublist _

theorem takeWhile_append_of_mem (l : List Key) (k0 k : Key) (h : k0 ∈ l) :
    (l ++ [k]).takeWhile (fun x => decide (x ≠ k0)) =
      l.takeWhile (fun x => decide (x ≠ k0)) := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x = k0
    · subst hx; simp
    · have : k0 ∈ xs := by
        rcases List.mem_cons.1 h with e | e
        · exact absurd e.symm hx
        · exact e
      have q : (fun x => decide (x ≠ k0)) x = true := by simpa using hx
      rw [List.cons_append, List.takeWhile_cons_of_pos (p := fun x => decide (x ≠ k0)) q, List.takeWhile_cons_of_pos (p := fun x => decide (x ≠ k0)) q,
        ih this]

theorem aheadL_append (l : List Key) (k0 k : Key) (hk : k ≠ k0) :
    aheadL (l ++ [k]) k0 = aheadL l k0 := by
  unfold aheadL
  by_cases h : k0 ∈ l
  · rw [if_pos (List.mem_append_left _ h), if_pos h, takeWhile_append_of_mem _ _ _ h]
  · have : k0 ∉ l ++ [k] := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨h, fun e => hk e.symm⟩
    rw [if_neg this, if_neg h]

def aheadOf (node : AbstractRClients.Node) (k0 : Key) : List Key :=
  aheadL node.arrivals k0

theorem releaseKey_arrivals (node : AbstractRClients.Node) (key : Key) :
    ∃ p : Key → Bool, (AbstractRClients.releaseKey node key).arrivals =
      node.arrivals.filter p ∧ ∀ x, p x = false → x = key := by
  unfold AbstractRClients.releaseKey
  split
  · refine ⟨fun x => decide (x ≠ key), ?_, ?_⟩
    · simp only [remove_eq_filter]
    · intro x hx; simpa using hx
  · exact ⟨fun _ => true, by simp, by simp⟩

def Released (keys : List Key) (_d : Option (Nat × Option Key)) (x : Key) : Prop :=
  x ∈ keys

theorem release_arrivals (keys : List Key) :
    ∀ (node : AbstractRClients.Node), ∃ p : Key → Bool,
      (AbstractRClients.release node keys).arrivals = node.arrivals.filter p ∧
      ∀ x, p x = false → x ∈ keys := by
  induction keys with
  | nil => intro node; exact ⟨fun _ => true, by simp [AbstractRClients.release], by simp⟩
  | cons k ks ih =>
    intro node
    obtain ⟨p1, e1, h1⟩ := releaseKey_arrivals node k
    obtain ⟨p2, e2, h2⟩ := ih (AbstractRClients.releaseKey node k)
    refine ⟨fun x => p1 x && p2 x, ?_, ?_⟩
    · show (List.foldl AbstractRClients.releaseKey (AbstractRClients.releaseKey node k) ks).arrivals = _
      have : List.foldl AbstractRClients.releaseKey (AbstractRClients.releaseKey node k) ks =
          AbstractRClients.release (AbstractRClients.releaseKey node k) ks := rfl
      rw [this, e2, e1, List.filter_filter]
      congr 1; funext x; exact Bool.and_comm _ _
    · intro x hx
      cases hp1 : p1 x
      · exact List.mem_cons.2 (Or.inl (h1 x hp1))
      · simp only [hp1, Bool.true_and] at hx
        exact List.mem_cons_of_mem _ (h2 x hx)

theorem unflightDecided_arrivals (node : AbstractRClients.Node) (d : Option (Nat × Option Key)) :
    (AbstractRClients.unflightDecided node d).arrivals = node.arrivals := by
  unfold AbstractRClients.unflightDecided
  split <;> rfl

variable {Nonce : Type}

def ReleasesAt (st : AbstractRClients.State)
    (tr : AbstractRClients.Transition Nonce) (node : AbstractRClients.Node)
    (x : Key) : Prop :=
  match tr.base with
  | .local_ _ ctx _ =>
    Released (AbstractRClients.stepped st.extra.params node ctx).2.2
      (ctx.decided ()) x
  | .global _ => False

def DecidesAt (tr : AbstractRClients.Transition Nonce) (x : Key) : Prop :=
  match tr.base with
  | .local_ _ ctx _ => ∃ s, ctx.decided () = some (s, some x)
  | .global _ => False

noncomputable def admittedAt (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractRClients.State)
    (tr : AbstractRClients.Transition Nonce) (node : AbstractRClients.Node) :
    Option Key :=
  match tr.base with
  | .local_ _ ctx l =>
    match l with
    | .timeout _ => none
    | _ =>
      let xl := AbstractRClients.stepped st.extra.params node ctx
      let node2 := AbstractRClients.unflightDecided
        (AbstractRClients.release node xl.2.2) (ctx.decided ())
      let oc := AbstractRClients.offered pcall ctx
        (EnumeratedNetwork.transitionEvent crypto tr.base)
      if AbstractRClients.AdmitOk st.extra.params node2
          (ExecutionLedger.expected xl.1) ctx.wellformed oc then
        oc.map (·.key)
      else none
  | .global _ => none

def AdmitsAt (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractRClients.State)
    (tr : AbstractRClients.Transition Nonce) (node : AbstractRClients.Node)
    (k0 : Key) : Prop :=
  admittedAt pcall crypto st tr node = some k0

theorem mark_arrivals (n : AbstractRClients.Node)
    (q : Option (View × Option Key)) :
    (AbstractRClients.mark n q).arrivals = n.arrivals := by
  unfold AbstractRClients.mark
  split
  · rfl
  · dsimp only
    split
    · split <;> rfl
    · rfl

theorem admit_arrivals (params : AbstractRClients.Parameters)
    (node : AbstractRClients.Node) (expected : RClientsAPI.ExpectedQ)
    (wf : Runtime.Message → Bool) (oc : Option CoreAPI.Candidate) :
    (AbstractRClients.admit_ params node expected wf oc).arrivals =
        node.arrivals ∨
      ∃ c, oc = some c ∧ AbstractRClients.AdmitOk params node expected wf oc ∧
        (AbstractRClients.admit_ params node expected wf oc).arrivals =
          node.arrivals ++ [c.key] := by
  unfold AbstractRClients.admit_
  split_ifs with hok
  · cases oc with
    | none => exact Or.inl rfl
    | some c => exact Or.inr ⟨c, rfl, hok, rfl⟩
  · exact Or.inl rfl

theorem nextNode_arrivals (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractRClients.State)
    (tr : AbstractRClients.Transition Nonce) (id : NodeID)
    (node : AbstractRClients.Node) :
    ∃ p : Key → Bool, (∀ x, p x = false → ReleasesAt st tr node x) ∧
      ((AbstractRClients.nextNode pcall crypto st tr id node).arrivals =
          node.arrivals.filter p ∨
        ∃ k, admittedAt pcall crypto st tr node = some k ∧
          (AbstractRClients.nextNode pcall crypto st tr id node).arrivals =
            node.arrivals.filter p ++ [k]) := by
  have triv : ∀ x, (fun _ : Key => true) x = false → ReleasesAt st tr node x :=
    by simp
  unfold AbstractRClients.nextNode
  split
  · rename_i dest ctx l heq
    split
    · unfold AbstractRClients.nextNodeLocal
      simp only [heq]
      split
      · exact ⟨fun _ => true, triv, Or.inl (by simp)⟩
      · rename_i hnt
        obtain ⟨p1, e1, h1⟩ := release_arrivals
          (AbstractRClients.stepped st.extra.params node ctx).2.2 node
        refine ⟨p1, fun x hx => ?_, ?_⟩
        · unfold ReleasesAt; rw [heq]; exact h1 x hx
        · dsimp only
          rw [mark_arrivals]
          rcases admit_arrivals st.extra.params
              (AbstractRClients.unflightDecided (AbstractRClients.release node
                (AbstractRClients.stepped st.extra.params node ctx).2.2)
                (ctx.decided ()))
              (ExecutionLedger.expected
                (AbstractRClients.stepped st.extra.params node ctx).1)
              ctx.wellformed
              (AbstractRClients.offered pcall ctx
                (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)))
            with e | ⟨c, hc, hok, e⟩
          · left
            rw [e, unflightDecided_arrivals, e1]
          · right
            refine ⟨c.key, ?_, ?_⟩
            · unfold admittedAt
              simp only [heq]
              rw [if_pos hok, hc]
              rfl
            · rw [e, unflightDecided_arrivals, e1]
    · exact ⟨fun _ => true, triv, Or.inl (by simp)⟩
  · exact ⟨fun _ => true, triv, Or.inl (by simp)⟩

theorem aheadOf_next_sublist (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractRClients.State)
    (tr : AbstractRClients.Transition Nonce) (id : NodeID)
    (node : AbstractRClients.Node) (k0 : Key)
    (hk : ¬ AdmitsAt pcall crypto st tr node k0) :
    (aheadOf (AbstractRClients.nextNode pcall crypto st tr id node) k0).Sublist
      (aheadOf node k0) := by
  obtain ⟨p, _, e⟩ := nextNode_arrivals pcall crypto st tr id node
  unfold aheadOf
  rcases e with e | ⟨k, ha, e⟩
  · rw [e]; exact aheadL_filter _ _ _
  · have hne : k ≠ k0 := by
      rintro rfl; exact hk ha
    rw [e, aheadL_append _ _ _ hne]; exact aheadL_filter _ _ _

def Proposable (node : AbstractRClients.Node) (view : View)
    (expected : RClientsAPI.ExpectedQ) (k : Key) : Prop :=
  (node.held.contains k && !(match node.inflight.get? k with
      | some v => decide (v ≥ view)
      | none => false) && !node.decided.contains k &&
    k.2 == expected k.1) = true

theorem mem_takeWhile_of_lt (l : List Key) (k0 : Key) :
    ∀ (j : Nat) (hj : j < l.length), (∀ m (hm : m ≤ j), l[m]'(by omega) ≠ k0) →
      l[j] ∈ l.takeWhile (fun x => decide (x ≠ k0)) := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons x xs ih =>
    intro j hj hm
    have hx : x ≠ k0 := hm 0 (Nat.zero_le _)
    rw [List.takeWhile_cons_of_pos (by simpa using hx)]
    cases j with
    | zero => exact List.mem_cons_self
    | succ j =>
      exact List.mem_cons_of_mem _ (ih j (by simpa using hj)
        (fun m hm' => by simpa using hm (m+1) (by omega)))

theorem fp_pos (node : AbstractRClients.Node) (view : View)
    (expected : RClientsAPI.ExpectedQ) (i : Nat) (hi : i < node.arrivals.length)
    (h : Proposable node view expected node.arrivals[i]) :
    AbstractRClients.firstProposable node view expected i =
      some ((node.held.get! node.arrivals[i]).1, (node.held.get! node.arrivals[i]).2,
        node.arrivals[i]) := by
  rw [AbstractRClients.firstProposable, dif_neg (by omega)]
  exact if_pos h

theorem fp_neg (node : AbstractRClients.Node) (view : View)
    (expected : RClientsAPI.ExpectedQ) (i : Nat) (hi : i < node.arrivals.length)
    (h : ¬ Proposable node view expected node.arrivals[i]) :
    AbstractRClients.firstProposable node view expected i =
      AbstractRClients.firstProposable node view expected (i+1) := by
  rw [AbstractRClients.firstProposable, dif_neg (by omega)]
  exact if_neg h

theorem firstProposable_from (node : AbstractRClients.Node) (view : View)
    (expected : RClientsAPI.ExpectedQ) (k0 : Key) (j : Nat) (hj : j < node.arrivals.length)
    (hjk : node.arrivals[j] = k0) (hfirst : ∀ m (hm : m < j), node.arrivals[m]'(by omega) ≠ k0)
    (hp : Proposable node view expected k0) :
    ∀ n i, j - i = n → i ≤ j → ∀ a b k,
      AbstractRClients.firstProposable node view expected i = some (a, b, k) →
      k = k0 ∨ ∃ m, ∃ (hm : m < j), node.arrivals[m]'(by omega) = k := by
  intro n
  induction n with
  | zero =>
    intro i hn hi a b k h
    have : i = j := by omega
    subst this
    rw [fp_pos node view expected i hj (by rw [hjk]; exact hp)] at h
    left; cases h; exact hjk
  | succ n ih =>
    intro i hn hi a b k h
    by_cases hpi : Proposable node view expected (node.arrivals[i]'(by omega))
    · rw [fp_pos node view expected i (by omega) hpi] at h
      right; cases h; exact ⟨i, by omega, rfl⟩
    · rw [fp_neg node view expected i (by omega) hpi] at h
      exact ih (i+1) (by omega) (by omega) a b k h

theorem firstProposable_mem (node : AbstractRClients.Node) (view : View)
    (expected : RClientsAPI.ExpectedQ) (k0 : Key) (hk0 : k0 ∈ node.arrivals)
    (hp : Proposable node view expected k0) {a : ProtocolDefinitions.Value}
    {b : ViewProof} {k : Key}
    (h : AbstractRClients.firstProposable node view expected 0 = some (a, b, k)) :
    k = k0 ∨ k ∈ aheadOf node k0 := by
  have hex : ∃ j, ∃ hj : j < node.arrivals.length, node.arrivals[j] = k0 :=
    List.mem_iff_getElem.1 hk0
  let j := Nat.find hex
  obtain ⟨hj, hjk⟩ := Nat.find_spec hex
  have hfirst : ∀ m (hm : m < j), node.arrivals[m]'(by omega) ≠ k0 :=
    fun m hm e => Nat.find_min hex hm ⟨by omega, e⟩
  rcases firstProposable_from node view expected k0 j hj hjk hfirst hp (j - 0) 0 rfl
      (Nat.zero_le _) a b k h with e | ⟨m, hm, e⟩
  · exact Or.inl e
  · right
    unfold aheadOf aheadL
    rw [if_pos hk0, ← e]
    exact mem_takeWhile_of_lt _ _ m (by omega)
      (fun m' hm' => hfirst m' (by omega))

variable {M CS P1 P2 : Type}

end AheadCount

end HotStuffLogServiceRestriction
