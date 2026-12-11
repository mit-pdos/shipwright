import Framework.Dafny.Map

namespace Dafny

section KeyLt

open Classical in
def keyLt (K : Type) (a b : K) : Prop :=
  if h : K = Nat then cast h a < cast h b else a ≠ b

theorem keyLt_nat (a b : Nat) : keyLt Nat a b ↔ a < b := by
  simp [keyLt]

variable {K : Type}

theorem keyLt_irrefl (a : K) : ¬ keyLt K a a := by
  unfold keyLt
  split
  · exact Nat.lt_irrefl _
  · exact fun h => h rfl

theorem keyLt_ne {a b : K} (h : keyLt K a b) : a ≠ b :=
  fun e => keyLt_irrefl a (e ▸ h)

theorem keyLt_trans {a b c : K} (hab : keyLt K a b) (hbc : keyLt K b c)
    (hac : a ≠ c) : keyLt K a c := by
  by_cases h : K = Nat
  · subst h
    simp only [keyLt_nat] at *
    omega
  · simp only [keyLt, h, ↓reduceDIte] at hab hbc ⊢
    exact hac

theorem keyLt_of_not {a b : K} (hab : a ≠ b) (h : ¬ keyLt K a b) :
    keyLt K b a := by
  by_cases e : K = Nat
  · subst e
    simp only [keyLt_nat] at *
    omega
  · simp only [keyLt, e, ↓reduceDIte] at h ⊢
    exact absurd hab h

end KeyLt

structure DescMap (K V : Type) where
  entries : List (Σ _ : K, V)
  desc : entries.Pairwise (fun a b => keyLt K b.1 a.1)

namespace DescMap

variable {K V : Type}

theorem entries_injective {m₁ m₂ : DescMap K V} (h : m₁.entries = m₂.entries) :
    m₁ = m₂ := by
  cases m₁; cases m₂; cases h; rfl

instance [DecidableEq K] [DecidableEq V] : DecidableEq (DescMap K V) :=
  fun m₁ m₂ =>
    if h : m₁.entries = m₂.entries then isTrue (entries_injective h)
    else isFalse (fun e => h (e ▸ rfl))

theorem nodupKeys (m : DescMap K V) : m.entries.NodupKeys := by
  unfold List.NodupKeys List.keys
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact m.desc.imp (fun {a b} h (e : a.1 = b.1) => keyLt_ne h e.symm)

@[inline] def toMap (m : DescMap K V) : Map K V :=
  AList.toFinmap ⟨m.entries, m.nodupKeys⟩

def empty : DescMap K V := ⟨[], List.Pairwise.nil⟩

instance : EmptyCollection (DescMap K V) := ⟨empty⟩

instance : Inhabited (DescMap K V) := ⟨empty⟩

@[simp] theorem toMap_empty : (empty : DescMap K V).toMap = Map.empty := rfl

theorem get?_toMap [DecidableEq K] (m : DescMap K V) (k : K) :
    m.toMap.get? k = m.entries.dlookup k := by
  simp [toMap, Map.get?, AList.lookup]

open Classical in
private noncomputable def insDesc (a : Σ _ : K, V) :
    List (Σ _ : K, V) → List (Σ _ : K, V)
  | [] => [a]
  | b :: l => if keyLt K b.1 a.1 then a :: b :: l else b :: insDesc a l

private theorem insDesc_perm (a : Σ _ : K, V) (l : List (Σ _ : K, V)) :
    (insDesc a l).Perm (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b l ih =>
    unfold insDesc
    split
    · exact List.Perm.refl _
    · exact (ih.cons b).trans (List.Perm.swap a b l)

private theorem insDesc_desc (a : Σ _ : K, V) (l : List (Σ _ : K, V))
    (hl : l.Pairwise (fun a b => keyLt K b.1 a.1)) (ha : ∀ b ∈ l, b.1 ≠ a.1) :
    (insDesc a l).Pairwise (fun a b => keyLt K b.1 a.1) := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons b l ih =>
    have hl' := List.pairwise_cons.1 hl
    unfold insDesc
    split
    · rename_i h
      refine List.Pairwise.cons ?_ hl
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h
      · exact keyLt_trans (hl'.1 c hc) h
          (ha c (List.mem_cons_of_mem _ hc))
    · rename_i h
      have hab : keyLt K a.1 b.1 :=
        keyLt_of_not (fun e => ha b (by simp) e) h
      refine List.Pairwise.cons ?_
        (ih hl'.2 (fun c hc => ha c (List.mem_cons_of_mem _ hc)))
      intro c hc
      rcases List.mem_cons.1 ((insDesc_perm a l).subset hc) with rfl | hc
      · exact hab
      · exact hl'.1 c hc

private theorem exists_desc (l : List (Σ _ : K, V)) (h : l.NodupKeys) :
    ∃ m : DescMap K V, m.entries.Perm l := by
  induction l with
  | nil => exact ⟨empty, List.Perm.refl _⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodupKeys_cons.1 h
    obtain ⟨m, hm⟩ := ih hl
    refine ⟨⟨insDesc a m.entries, insDesc_desc a m.entries m.desc ?_⟩,
      (insDesc_perm a _).trans (hm.cons a)⟩
    intro b hb e
    exact ha (e ▸ List.mem_keys_of_mem (hm.subset hb))

theorem exists_toMap (m : Map K V) : ∃ d : DescMap K V, d.toMap = m := by
  induction (m : Finmap (fun _ : K => V)) using Finmap.induction_on with
  | H s =>
    obtain ⟨d, hd⟩ := exists_desc s.entries s.nodupKeys
    exact ⟨d, AList.toFinmap_eq.2 hd⟩

noncomputable def ofMap (m : Map K V) : DescMap K V :=
  Classical.choose (exists_toMap m)

@[simp] theorem toMap_ofMap (m : Map K V) : (ofMap m).toMap = m :=
  Classical.choose_spec (exists_toMap m)

theorem ofMap_injective {m₁ m₂ : Map K V} (h : ofMap m₁ = ofMap m₂) :
    m₁ = m₂ := by
  rw [← toMap_ofMap m₁, h, toMap_ofMap]

@[inline] def filterMap (f : K → V → Option V) (m : DescMap K V) :
    DescMap K V :=
  ⟨m.entries.filterMap (fun e => (f e.1 e.2).map (fun v => ⟨e.1, v⟩)), by
    refine List.Pairwise.filterMap _ ?_ m.desc
    intro a a' h b hb b' hb'
    simp only [Option.map_eq_some_iff] at hb hb'
    obtain ⟨_, -, rfl⟩ := hb
    obtain ⟨_, -, rfl⟩ := hb'
    exact h⟩

theorem toMap_injective {m₁ m₂ : DescMap Nat V} (h : m₁.toMap = m₂.toMap) :
    m₁ = m₂ := by
  apply entries_injective
  have hp : m₁.entries.Perm m₂.entries := AList.toFinmap_eq.1 h
  refine hp.eq_of_pairwise (fun a b _ _ hab hba => ?_) m₁.desc m₂.desc
  rw [keyLt_nat] at hab hba
  omega

theorem toMap_inj {m₁ m₂ : DescMap Nat V} : m₁.toMap = m₂.toMap ↔ m₁ = m₂ :=
  ⟨toMap_injective, fun h => h ▸ rfl⟩

@[simp] theorem ofMap_toMap (m : DescMap Nat V) : ofMap m.toMap = m :=
  toMap_injective (toMap_ofMap _)

theorem eq_ofMap_iff {d : DescMap Nat V} {m : Map Nat V} :
    d = ofMap m ↔ d.toMap = m :=
  ⟨fun h => h ▸ toMap_ofMap m, fun h => h ▸ (ofMap_toMap d).symm⟩

@[simp] theorem ofMap_empty : ofMap (Map.empty : Map Nat V) = empty := by
  rw [← toMap_empty, ofMap_toMap]

def lookupNatDesc (k : Nat) : List (Σ _ : Nat, V) → Option V
  | [] => none
  | e :: l => if e.1 == k then some e.2 else if e.1 < k then none
    else lookupNatDesc k l

def alterNatDesc {α : Type} (k : Nat) (f : Option V → Option V × α) :
    List (Σ _ : Nat, V) → List (Σ _ : Nat, V) × α
  | [] =>
    let r := f none
    ((match r.1 with | some v => [⟨k, v⟩] | none => []), r.2)
  | e :: l =>
    if e.1 == k then
      let r := f (some e.2)
      ((match r.1 with | some v => ⟨k, v⟩ :: l | none => l), r.2)
    else if e.1 < k then
      let r := f none
      ((match r.1 with | some v => ⟨k, v⟩ :: e :: l | none => e :: l), r.2)
    else
      let r := alterNatDesc k f l
      (e :: r.1, r.2)

theorem desc_nat {l : List (Σ _ : Nat, V)} :
    l.Pairwise (fun a b => keyLt Nat b.1 a.1) ↔ l.Pairwise (fun a b => b.1 < a.1) := by
  simp only [keyLt_nat]

theorem dlookup_of_desc_lt (e : Σ _ : Nat, V) (l : List (Σ _ : Nat, V))
    (h : (e :: l).Pairwise (fun a b => b.1 < a.1)) (k : Nat) (hk : e.1 ≤ k) :
    l.dlookup k = none := by
  rw [List.dlookup_eq_none]
  intro hm
  obtain ⟨v, hv⟩ := List.mem_keys.1 hm
  have := (List.pairwise_cons.1 h).1 _ hv
  simp only at this
  omega

theorem lookupNatDesc_eq (k : Nat) (l : List (Σ _ : Nat, V))
    (h : l.Pairwise (fun a b => b.1 < a.1)) :
    lookupNatDesc k l = l.dlookup k := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    have hl := (List.pairwise_cons.1 h).2
    by_cases hak : a = k
    · subst hak; simp [lookupNatDesc]
    · have hne : k ≠ a := Ne.symm hak
      rw [List.dlookup_cons_ne l ⟨a, b⟩ hne]
      by_cases hlt : a < k
      · simp only [lookupNatDesc, beq_iff_eq, hak, ite_false, hlt, ite_true]
        exact (dlookup_of_desc_lt ⟨a, b⟩ l h k (Nat.le_of_lt hlt)).symm
      · simp only [lookupNatDesc, beq_iff_eq, hak, ite_false, hlt]
        exact ih hl

theorem alterNatDesc_snd {α : Type} (k : Nat) (f : Option V → Option V × α)
    (l : List (Σ _ : Nat, V)) (h : l.Pairwise (fun a b => b.1 < a.1)) :
    (alterNatDesc k f l).2 = (f (l.dlookup k)).2 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    by_cases hak : a = k
    · subst hak; simp [alterNatDesc]
    · have hne : k ≠ a := Ne.symm hak
      rw [List.dlookup_cons_ne l ⟨a, b⟩ hne]
      by_cases hlt : a < k
      · simp only [alterNatDesc, beq_iff_eq, hak, ite_false, hlt, ite_true]
        rw [dlookup_of_desc_lt ⟨a, b⟩ l h k (Nat.le_of_lt hlt)]
      · simp only [alterNatDesc, beq_iff_eq, hak, ite_false, hlt]
        exact ih (List.pairwise_cons.1 h).2

theorem mem_alterNatDesc {α : Type} (k : Nat) (f : Option V → Option V × α)
    (l : List (Σ _ : Nat, V)) (x : Σ _ : Nat, V)
    (hx : x ∈ (alterNatDesc k f l).1) : x ∈ l ∨ x.1 = k := by
  induction l with
  | nil =>
    simp only [alterNatDesc] at hx
    split at hx
    · simp only [List.mem_singleton] at hx; subst hx; exact Or.inr rfl
    · simp at hx
  | cons e l ih =>
    simp only [alterNatDesc] at hx
    split at hx
    · rename_i he
      split at hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inr rfl
        · exact Or.inl (List.mem_cons_of_mem _ hx)
      · exact Or.inl (List.mem_cons_of_mem _ hx)
    · split at hx
      · split at hx
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact Or.inr rfl
          · exact Or.inl hx
        · exact Or.inl hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inl List.mem_cons_self
        · rcases ih hx with h1 | h1
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h1

theorem alterNatDesc_desc {α : Type} (k : Nat) (f : Option V → Option V × α)
    (l : List (Σ _ : Nat, V)) (h : l.Pairwise (fun a b => b.1 < a.1)) :
    (alterNatDesc k f l).1.Pairwise (fun a b => b.1 < a.1) := by
  induction l with
  | nil =>
    simp only [alterNatDesc]
    split
    · exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil
  | cons e l ih =>
    have hl := List.pairwise_cons.1 h
    simp only [alterNatDesc]
    split
    · rename_i he
      have he' : e.1 = k := by simpa using he
      split
      · refine List.Pairwise.cons ?_ hl.2
        intro c hc
        have := hl.1 c hc
        simp only at this ⊢
        omega
      · exact hl.2
    · split
      · rename_i _ hlt
        split
        · refine List.Pairwise.cons ?_ h
          intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · exact hlt
          · have := hl.1 c hc
            simp only at this ⊢
            omega
        · exact h
      · rename_i he hlt
        have he' : e.1 ≠ k := by simpa using he
        refine List.Pairwise.cons ?_ (ih hl.2)
        intro c hc
        rcases mem_alterNatDesc k f l c hc with hc | hc
        · exact hl.1 c hc
        · show c.1 < e.1
          omega

theorem dlookup_alterNatDesc {α : Type} (k : Nat) (f : Option V → Option V × α)
    (l : List (Σ _ : Nat, V)) (h : l.Pairwise (fun a b => b.1 < a.1))
    (k' : Nat) :
    (alterNatDesc k f l).1.dlookup k' =
      if k' = k then (f (l.dlookup k)).1 else l.dlookup k' := by
  induction l with
  | nil =>
    simp only [alterNatDesc, List.dlookup_nil]
    split <;> rename_i hf <;> by_cases hk : k' = k
    · subst hk; simp [hf]
    · simp [hk, List.dlookup_cons_ne _ ⟨_, _⟩ hk]
    · subst hk; simp [hf]
    · simp [hk]
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    have hl := List.pairwise_cons.1 h
    by_cases hak : a = k
    · subst hak
      have hn : l.dlookup a = none :=
        dlookup_of_desc_lt ⟨a, b⟩ l h a (Nat.le_refl _)
      simp only [alterNatDesc, beq_self_eq_true, ite_true, List.dlookup_cons_eq]
      split <;> rename_i hf <;> by_cases hk : k' = a
      · subst hk; simp [hf]
      · simp [hk, List.dlookup_cons_ne _ ⟨_, _⟩ hk]
      · subst hk; simp [hf, hn]
      · simp [hk, List.dlookup_cons_ne _ ⟨_, _⟩ hk]
    · have hne : k ≠ a := Ne.symm hak
      by_cases hlt : a < k
      · have hn : l.dlookup k = none :=
          dlookup_of_desc_lt ⟨a, b⟩ l h k (Nat.le_of_lt hlt)
        simp only [alterNatDesc, beq_iff_eq, hak, ite_false, hlt, ite_true,
          List.dlookup_cons_ne l ⟨a, b⟩ hne, hn]
        split <;> rename_i hf <;> by_cases hk : k' = k
        · subst hk; simp [hf]
        · simp [hk, List.dlookup_cons_ne _ ⟨_, _⟩ hk]
        · subst hk; simp [List.dlookup_cons_ne l ⟨a, b⟩ hne, hn, hf]
        · simp [hk]
      · simp only [alterNatDesc, beq_iff_eq, hak, ite_false, hlt,
          List.dlookup_cons_ne l ⟨a, b⟩ hne]
        by_cases hka : k' = a
        · subst hka
          have hk : k' ≠ k := hak
          simp [hk]
        · rw [List.dlookup_cons_ne _ ⟨_, _⟩ hka, ih hl.2,
            List.dlookup_cons_ne _ ⟨_, _⟩ hka]

@[inline] def getNat (m : DescMap Nat V) (k : Nat) : Option V :=
  lookupNatDesc k m.entries

theorem getNat_eq (m : DescMap Nat V) (k : Nat) :
    m.getNat k = m.toMap.get? k := by
  rw [getNat, get?_toMap, lookupNatDesc_eq k _ (desc_nat.1 m.desc)]

@[inline] def alterNat {α : Type} (m : DescMap Nat V) (k : Nat)
    (f : Option V → Option V × α) : DescMap Nat V × α :=
  let r := alterNatDesc k f m.entries
  (⟨r.1, desc_nat.2 (alterNatDesc_desc k f m.entries (desc_nat.1 m.desc))⟩,
    r.2)

theorem alterNat_snd {α : Type} (m : DescMap Nat V) (k : Nat)
    (f : Option V → Option V × α) :
    (m.alterNat k f).2 = (f (m.toMap.get? k)).2 := by
  rw [get?_toMap]
  exact alterNatDesc_snd k f m.entries (desc_nat.1 m.desc)

theorem get?_alterNat {α : Type} (m : DescMap Nat V) (k k' : Nat)
    (f : Option V → Option V × α) :
    (m.alterNat k f).1.toMap.get? k' =
      if k' = k then (f (m.toMap.get? k)).1 else m.toMap.get? k' := by
  rw [get?_toMap, get?_toMap, get?_toMap]
  exact dlookup_alterNatDesc k f m.entries (desc_nat.1 m.desc) k'

theorem alterNat_fst {α : Type} (m : DescMap Nat V) (k : Nat)
    (f : Option V → Option V × α) :
    (m.alterNat k f).1.toMap =
      match (f (m.toMap.get? k)).1 with
      | some v => m.toMap.insert k v
      | none => m.toMap.erase k := by
  apply Map.ext
  intro k'
  rw [get?_alterNat]
  split
  · rename_i hk
    subst hk
    split <;> rename_i hf <;> simp [hf]
  · rename_i hk
    split
    · exact (Map.get?_insert_of_ne _ _ _ _ hk).symm
    · exact (Map.get?_erase_of_ne _ _ _ hk).symm

end DescMap

end Dafny
