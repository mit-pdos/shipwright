import Framework.Link.ParamsProof
import Framework.Netaux.NodeDirectory

namespace ProofBuilder

namespace Params

def HonestQuorum {APP : Type} (params : List (Option APP)) : Prop :=
  Quorum.supermajority (EnumeratedNetwork.honestNodes params).length
    (Partition.count (EnumeratedNetwork.honestNodes params)) = true

theorem HonestQuorum.exists {APP : Type} {params : List (Option APP)}
    (h : HonestQuorum params) :
    ∃ (i : Nat) (p : APP), HonestNode params i p := by
  have hpos : Partition.count (EnumeratedNetwork.honestNodes params) > 0 := by
    unfold HonestQuorum at h
    simp [Quorum.supermajority] at h; omega
  obtain ⟨i, hi, hhi⟩ := (Partition.count1 _).1 hpos
  have hl : i < params.length := by simpa [EnumeratedNetwork.honestNodes] using hi
  have hs : params[i]!.isSome = true := by
    simp only [EnumeratedNetwork.honestNodes, List.getElem_map] at hhi
    rw [getElem!_pos params i hl]; exact hhi
  exact ⟨i, _, honestNode_of_guard ⟨hl, hs⟩⟩

def ExistsHonest {APP : Type} (params : List (Option APP)) : Prop :=
  ∃ (i : Nat) (p : APP), HonestNode params i p

theorem existsHonest_iff_count {APP : Type} {params : List (Option APP)} :
    ExistsHonest params ↔ 0 < Partition.count (EnumeratedNetwork.honestNodes params) := by
  constructor
  · rintro ⟨i, p, hp⟩
    obtain ⟨hl, hs⟩ := honestNode_iff_guard.1 ⟨p, hp⟩
    refine (Partition.count1 _).2
      ⟨i, by simpa [EnumeratedNetwork.honestNodes] using hl, ?_⟩
    simp only [EnumeratedNetwork.honestNodes, List.getElem_map]
    rw [getElem!_pos params i hl] at hs; exact hs
  · intro hpos
    obtain ⟨i, hi, hhi⟩ := (Partition.count1 _).1 hpos
    have hl : i < params.length := by simpa [EnumeratedNetwork.honestNodes] using hi
    have hs : params[i]!.isSome = true := by
      simp only [EnumeratedNetwork.honestNodes, List.getElem_map] at hhi
      rw [getElem!_pos params i hl]; exact hhi
    exact ⟨i, _, honestNode_of_guard ⟨hl, hs⟩⟩

theorem HonestQuorum.of_honestNodes_eq {A APP : Type} {nodes : List (Option A)}
    {params : List (Option APP)}
    (hpat : EnumeratedNetwork.honestNodes nodes = EnumeratedNetwork.honestNodes params)
    (h : HonestQuorum params) : Quorum.supermajority nodes.length
      (Partition.count (EnumeratedNetwork.honestNodes nodes)) = true := by
  unfold HonestQuorum at h
  rw [EnumeratedNetwork.honestNodes_spec nodes, hpat]; exact h

theorem HonestQuorum.map {A B : Type} (f : A → B) {params : List (Option A)}
    (h : HonestQuorum params) : HonestQuorum (params.map (Option.map f)) := by
  unfold HonestQuorum at h ⊢
  simpa [EnumeratedNetwork.honestNodes, List.map_map, Function.comp_def,
      Option.isSome_map] using h

def ParamInit {APP Pub Priv : Type} (toPublic : APP → Pub)
    (toPrivate : APP → Priv) (p₀ p₁ : APP) : Prop :=
  toPublic p₀ = toPublic p₁ ∧ toPrivate p₀ = toPrivate p₁

theorem exists_paramInit {APP Pub Priv : Type} {toPublic : APP → Pub}
    {toPrivate : APP → Priv} {params : List (Option APP)}
    (hex : ∃ (i : Nat) (p : APP), HonestNode params i p)
    (hpub : Agree toPublic params) (hpriv : Agree toPrivate params) :
    ∃ (i : Nat) (p : APP), HonestNode params i p ∧
      ∀ (j : Nat) (q : APP), HonestNode params j q →
        ParamInit toPublic toPrivate q p := by
  obtain ⟨i, p, hp⟩ := hex
  obtain ⟨a, ha⟩ := hpub
  obtain ⟨b, hb⟩ := hpriv
  exact ⟨i, p, hp, fun j q hq =>
    ⟨(ha j q hq).trans (ha i p hp).symm, (hb j q hq).trans (hb i p hp).symm⟩⟩

def ParamsInitFull {APP : Type} (size id : APP → Nat) (init : APP → APP → Prop)
    (params : List (Option APP)) (pp : APP) : Prop :=
  ∀ (i : Nat) (p : APP), HonestNode params i p →
    init p pp ∧ size p = params.length ∧ id p = i

def ParamsOkFull {APP : Type} (size id : APP → Nat) (init : APP → APP → Prop)
    (params : List (Option APP)) : Prop :=
  (∃ (i : Nat) (p : APP), HonestNode params i p ∧ ParamsInitFull size id
      init params p) ∧
  HonestQuorum params

theorem ParamsOkFull.of_parts {APP : Type} {size id : APP → Nat}
    {init : APP → APP → Prop} {params : List (Option APP)}
    (hinit : ∃ (i : Nat) (p : APP), HonestNode params i p ∧
      ∀ (j : Nat) (q : APP), HonestNode params j q → init q p)
    (hid : Identities size id params) (hq : HonestQuorum params) :
    ParamsOkFull size id init params := by
  obtain ⟨i, p, hp, h⟩ := hinit
  exact
      ⟨⟨i, p, hp, fun j q hq => ⟨h j q hq, (hid j q hq).1, (hid j q hq).2⟩⟩, hq⟩

theorem ParamsInitFull.get {APP : Type} [Inhabited APP] {size id : APP → Nat}
    {init : APP → APP → Prop} {params : List (Option APP)} {pp : APP}
    (h : ParamsInitFull size id init params pp) (i : Nat)
    (g : i < params.length ∧ params[i]!.isSome = true) :
    init params[i]!.get! pp ∧ size params[i]!.get! = params.length ∧
      id params[i]!.get! = i :=
  h i _ (honestNode_iff_get!.2 ⟨g.1, g.2, rfl⟩)

theorem ParamsOkFull.old {APP : Type} [Inhabited APP] {size id : APP → Nat}
    {init : APP → APP → Prop} {params : List (Option APP)}
    (h : ParamsOkFull size id init params) :
    (∃ i : Nat, i < params.length ∧ params[i]!.isSome = true ∧
      ParamsInitFull size id init params params[i]!.get!) ∧
    Quorum.supermajority (EnumeratedNetwork.honestNodes params).length
      (Partition.count (EnumeratedNetwork.honestNodes params)) = true := by
  obtain ⟨⟨i, p, hp, hi⟩, hq⟩ := h
  obtain ⟨hl, hs, e⟩ := honestNode_iff_get!.1 hp
  exact ⟨⟨i, hl, hs, e ▸ hi⟩, hq⟩

theorem ParamsOkFull.ex_of_old {APP : Type} [Inhabited APP]
    {size id : APP → Nat} {init : APP → APP → Prop} {params : List (Option APP)}
    (h : ∃ i : Nat, i < params.length ∧ params[i]!.isSome = true ∧
      ParamsInitFull size id init params params[i]!.get!) :
    ∃ (i : Nat) (p : APP), HonestNode params i p ∧
      ParamsInitFull size id init params p := by
  obtain ⟨i, hl, hs, hi⟩ := h
  exact ⟨i, _, honestNode_iff_get!.2 ⟨hl, hs, rfl⟩, hi⟩

theorem ParamsOkFull.of_old {APP : Type} [Inhabited APP] {size id : APP → Nat}
    {init : APP → APP → Prop} {params : List (Option APP)}
    (h : (∃ i : Nat, i < params.length ∧ params[i]!.isSome = true ∧
      ParamsInitFull size id init params params[i]!.get!) ∧
    Quorum.supermajority (EnumeratedNetwork.honestNodes params).length
      (Partition.count (EnumeratedNetwork.honestNodes params)) = true) :
    ParamsOkFull size id init params :=
  ⟨ParamsOkFull.ex_of_old h.1, h.2⟩

class Ids (P : Type) where
  dir : P → Runtime.Directory.Indexed
  id : P → Nat

abbrev Ids.size {P : Type} [Ids P] (p : P) : Nat :=
  (Ids.dir p).size

def UI {P : Type} [Ids P] (dir : Runtime.Directory)
    (params : List (Option P)) : Prop :=
  (Identities Ids.size Ids.id params ∧ HonestQuorum params) ∧
    DirectoryAt Ids.dir dir params

theorem UI.map {A B : Type} [Ids A] [Ids B] (f : A → B)
    (hd : ∀ a, Ids.dir (f a) = Ids.dir a) (hi : ∀ a, Ids.id (f a) = Ids.id a)
    {dir : Runtime.Directory} {params : List (Option A)} (h : UI dir params) :
      UI dir (params.map (Option.map f)) := by
  refine ⟨⟨fun j q hq => ?_, ?_⟩, fun j q hq => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq
    obtain ⟨h1, h2⟩ := h.1.1 j a ha
    simp only [List.length_map, Ids.size, hd, hi]
    exact ⟨h1, h2⟩
  · exact h.1.2.map f
  · obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq
    rw [hd]
    exact h.2 j a ha

def UIE {P : Type} [Ids P] (dir : Runtime.Directory)
    (params : List (Option P)) : Prop :=
  (Identities Ids.size Ids.id params ∧ ExistsHonest params) ∧
    DirectoryAt Ids.dir dir params

theorem UI.uie {P : Type} [Ids P] {dir : Runtime.Directory}
    {params : List (Option P)} (h : UI dir params) : UIE dir params :=
  ⟨⟨h.1.1, h.1.2.exists⟩, h.2⟩

theorem UI.pair {P A B : Type} [Ids P] [Ids A] [Ids B] (f : P → A × B)
    (hd1 : ∀ a, Ids.dir (f a).1 = Ids.dir a)
    (hi1 : ∀ a, Ids.id (f a).1 = Ids.id a)
    (hd2 : ∀ a, Ids.dir (f a).2 = Ids.dir a)
    (hi2 : ∀ a, Ids.id (f a).2 = Ids.id a)
    {dir : Runtime.Directory} {params : List (Option P)} (h : UI dir params) :
    TreeFrom2ParamsOk (UI dir) (UI dir) (ProofBuilder.mapParams f params) := by
  simp only [TreeFrom2ParamsOk, computeParams0_map,
    computeParams1_map, mapParams_map, List.map_map, Option.map_comp_map]
  exact ⟨h.map _ hd1 hi1, h.map _ hd2 hi2⟩

theorem UI.triple {P A B C : Type} [Ids P] [Ids A] [Ids B] [Ids C]
    (f : P → (A × B) × C) (hd1 : ∀ a, Ids.dir (f a).1.1 = Ids.dir a)
    (hi1 : ∀ a, Ids.id (f a).1.1 = Ids.id a)
    (hd2 : ∀ a, Ids.dir (f a).1.2 = Ids.dir a)
    (hi2 : ∀ a, Ids.id (f a).1.2 = Ids.id a)
    (hd3 : ∀ a, Ids.dir (f a).2 = Ids.dir a)
    (hi3 : ∀ a, Ids.id (f a).2 = Ids.id a)
    {dir : Runtime.Directory} {params : List (Option P)} (h : UI dir params) :
    TreeFrom2ParamsOk (TreeFrom2ParamsOk (UI dir) (UI dir)) (UI dir)
      (ProofBuilder.mapParams f params) := by
  simp only [TreeFrom2ParamsOk, computeParams0_map,
    computeParams1_map, mapParams_map, List.map_map, Option.map_comp_map]
  exact ⟨⟨h.map _ hd1 hi1, h.map _ hd2 hi2⟩, h.map _ hd3 hi3⟩

theorem UI.overNat {P M B : Type} [Ids P] [Ids B] (pp : P → M)
    (pgen : Nat → M → B) (hd : ∀ k a, Ids.dir (pgen k (pp a)) = Ids.dir a)
    (hi : ∀ k a, Ids.id (pgen k (pp a)) = Ids.id a)
    {dir : Runtime.Directory} {params : List (Option P)} (h : UI dir params) :
    TreeOverNatParamsOk (UI dir) pgen (ProofBuilder.mapParams pp params) := by
  intro k
  rw [computeParams_map, mapParams_map, List.map_map, Option.map_comp_map]
  exact h.map _ (hd k) (hi k)

end Params

end ProofBuilder
