import Framework.HonestNode

theorem honestNode_iff_getElem! {T : Type} {nodes : List (Option T)}
    {id : Nat} {node : T} :
    HonestNode nodes id node ↔ nodes[id]! = some node := by
  by_cases h : id < nodes.length
  · simp [HonestNode, h, getElem!_pos]
  · simp [HonestNode, h, getElem!_neg]

theorem honestNode_iff_get {T : Type} {nodes : List (Option T)}
    {id : Nat} {node : T} : HonestNode nodes id node ↔
      ∃ h : id < nodes.length ∧
        nodes[id]!.isSome = true, nodes[id]!.get h.2 = node := by
  rw [honestNode_iff_getElem!]
  constructor
  · intro h
    exact ⟨⟨Classical.byContradiction fun hc => by
        simp [getElem!_neg nodes id hc] at h, by simp [h]⟩, by simp [h]⟩
  · rintro ⟨h, e⟩; rw [← e]; exact (Option.some_get _).symm

theorem honestNode_iff_get! {T : Type} [Inhabited T]
    {nodes : List (Option T)} {id : Nat} {node : T} : HonestNode nodes id node ↔
      id < nodes.length ∧ nodes[id]!.isSome = true ∧
        nodes[id]!.get! = node := by
  rw [honestNode_iff_getElem!]
  constructor
  · intro h
    refine ⟨Classical.byContradiction fun hc => by
        simp [getElem!_neg nodes id hc] at h, ?_⟩
    simp [h]
  · rintro ⟨-, h, e⟩
    cases hn : nodes[id]! with
    | none => simp [hn] at h
    | some v => simp [hn] at e; rw [e]

theorem HonestNode.lt {T : Type} {nodes : List (Option T)} {id : Nat} {node : T}
    (h : HonestNode nodes id node) : id < nodes.length :=
  (List.getElem?_eq_some_iff.1 h).1

theorem HonestNode.isSome {T : Type} {nodes : List (Option T)}
    {id : Nat} {node : T}
    (h : HonestNode nodes id node) : nodes[id]!.isSome = true := by
  rw [honestNode_iff_getElem!.1 h]; rfl

theorem HonestNode.guard {T : Type} {nodes : List (Option T)}
    {id : Nat} {node : T} (h : HonestNode nodes id node) : id < nodes.length ∧
      nodes[id]!.isSome = true :=
  ⟨h.lt, h.isSome⟩

theorem HonestNode.get {T : Type} {nodes : List (Option T)}
    {id : Nat} {node : T} (h : HonestNode nodes id node)
    (g : id < nodes.length ∧ nodes[id]!.isSome = true) :
    nodes[id]!.get g.2 = node := by
  simp [honestNode_iff_getElem!.1 h]

theorem HonestNode.unique {T : Type} {nodes : List (Option T)}
    {id : Nat} {a b : T}
    (ha : HonestNode nodes id a) (hb : HonestNode nodes id b) : a = b := by
  unfold HonestNode at ha hb; rw [ha] at hb; simpa using hb

theorem honestNode_of_guard {T : Type} {nodes : List (Option T)} {id : Nat}
    (h : id < nodes.length ∧ nodes[id]!.isSome = true) :
    HonestNode nodes id (nodes[id]!.get h.2) :=
  honestNode_iff_get.2 ⟨h, rfl⟩

theorem honestNode_iff_guard {T : Type} {nodes : List (Option T)} {id : Nat} :
    (∃ node, HonestNode nodes id node) ↔ id < nodes.length ∧
      nodes[id]!.isSome = true :=
  ⟨fun ⟨_, h⟩ => h.guard, fun h => ⟨_, honestNode_of_guard h⟩⟩

theorem ifHonest_of_honestNode {T α : Type} {nodes : List (Option T)}
    {id : Nat} {node : T}
    (h : HonestNode nodes id node) (f : T → α) (e : α) : ifHonest nodes id f e =
      f node := by
  unfold HonestNode at h; simp only [ifHonest, h]

theorem ifHonest_of_not {T α : Type} {nodes : List (Option T)} {id : Nat}
    (h : ¬(id < nodes.length ∧ nodes[id]!.isSome = true)) (f : T → α) (e : α) :
    ifHonest nodes id f e = e := by
  unfold ifHonest
  split
  · rename_i node hn
    exact absurd (honestNode_iff_guard.1 ⟨node, hn⟩) h
  · rfl

theorem ifHonest_eq_dite {T α : Type} (nodes : List (Option T))
    (id : Nat) (f : T → α) (e : α) : ifHonest nodes id f e =
      if h : id < nodes.length ∧ nodes[id]!.isSome = true then f (nodes[id]!.get
                                                                h.2)
      else e := by
  split
  · rename_i h; rw [ifHonest_of_honestNode (honestNode_of_guard h)]
  · rename_i h; exact ifHonest_of_not h f e

theorem honestNode_exists_and {T : Type} {nodes : List (Option T)}
    {id : Nat} {n : T} (h : HonestNode nodes id n) (P : T → Prop) :
    (∃ node, HonestNode nodes id node ∧ P node) ↔ P n :=
  ⟨fun ⟨_, h', hp⟩ => h.unique h' ▸ hp, fun hp => ⟨n, h, hp⟩⟩

theorem honestNode_map {T U : Type} {f : T → U}
    {nodes : List (Option T)} {id : Nat} {u : U} :
    HonestNode (nodes.map (Option.map f)) id u ↔
      ∃ n, HonestNode nodes id n ∧ f n = u := by
  unfold HonestNode
  rw [List.getElem?_map]
  cases h : nodes[id]? with
  | none => simp
  | some o => cases o <;> simp

theorem ifHonest_map {T U α : Type} (f : T → U)
    (nodes : List (Option T)) (id : Nat) (g : U → α) (e : α) :
    ifHonest (nodes.map (Option.map f)) id g e =
      ifHonest nodes id (fun n => g (f n)) e := by
  unfold ifHonest
  rw [List.getElem?_map]
  cases h : nodes[id]? with
  | none => rfl
  | some o => cases o <;> rfl

theorem ifHonest_eq_ite_get! {T α : Type} [Inhabited T]
    (nodes : List (Option T)) (id : Nat)
    (f : T → α) (e : α) : ifHonest nodes id f e =
      if id < nodes.length ∧
        nodes[id]!.isSome = true then f nodes[id]!.get! else e := by
  split
  · rename_i h
    rw [ifHonest_of_honestNode (honestNode_of_guard h)]
    obtain ⟨hl, hs⟩ := h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    simp [hv]
  · rename_i h; exact ifHonest_of_not h f e

theorem exists_honestNode_iff_get! {T : Type} [Inhabited T]
    (nodes : List (Option T)) (id : Nat)
    (P : T → Prop) : (∃ node, HonestNode nodes id node ∧ P node) ↔
      id < nodes.length ∧ nodes[id]!.isSome = true ∧ P nodes[id]!.get! := by
  constructor
  · rintro ⟨node, h, hp⟩
    obtain ⟨hl, hs, e⟩ := honestNode_iff_get!.1 h
    exact ⟨hl, hs, e ▸ hp⟩
  · rintro ⟨hl, hs, hp⟩
    exact ⟨_, honestNode_iff_get!.2 ⟨hl, hs, rfl⟩, hp⟩

theorem forall_honest_iff {T : Type} (nodes : List (Option T))
    (id : Nat) (P : Prop) : (∀ n, HonestNode nodes id n → P) ↔
      (id < nodes.length ∧ nodes[id]!.isSome = true → P) :=
  ⟨fun h g => h _ (honestNode_of_guard g), fun h _ hn => h hn.guard⟩

theorem forall_honestNode_iff_get! {T : Type} [Inhabited T]
    (nodes : List (Option T)) (id : Nat)
    (P : T → Prop) : (∀ node, HonestNode nodes id node → P node) ↔
      (id < nodes.length ∧ nodes[id]!.isSome = true → P nodes[id]!.get!) := by
  constructor
  · intro h g
    exact h _ (honestNode_iff_get!.2 ⟨g.1, g.2, rfl⟩)
  · intro h node hn
    obtain ⟨hl, hs, e⟩ := honestNode_iff_get!.1 hn
    exact e ▸ h ⟨hl, hs⟩
