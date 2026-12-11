universe u v w

@[inline] def Option.getDDefault {α : Type u} [Inhabited α] (o : Option α) :
    α :=
  o.getD default

@[csimp] theorem Option.get!_eq_getDDefault :
    @Option.get! = @Option.getDDefault := by
  funext α _ o
  rfl

@[csimp] theorem Array.set!_eq_setIfInBounds' :
    @Array.set! = @Array.setIfInBounds := by
  funext α xs i v
  rfl

@[inline] def List.getDDefault {α : Type u} [Inhabited α] (l : List α)
    (i : Nat) : α :=
  l.getD i default

@[instance_reducible] def List.instGetElem?Total (α : Type u) :
    GetElem? (List α) Nat α fun as i => i < as.length where
  getElem? as i := as.get?Internal i
  getElem! as i := as.getDDefault i

@[csimp] theorem List.instGetElem?NatLtLength_eq_total :
    @List.instGetElem?NatLtLength = @List.instGetElem?Total := by
  funext α
  unfold List.instGetElem?NatLtLength List.instGetElem?Total
  congr
  funext _ as i
  simp [List.getDDefault]

@[inline] def Array.getDDefault {α : Type u} [Inhabited α] (xs : Array α)
    (i : Nat) : α :=
  xs.getD i default

@[instance_reducible] def Array.instGetElem?Total (α : Type u) :
    GetElem? (Array α) Nat α fun xs i => i < xs.size where
  getElem? xs i := decidableGetElem? xs i
  getElem! xs i := xs.getDDefault i

@[csimp] theorem Array.instGetElem?NatLtSize_eq_total :
    @Array.instGetElem?NatLtSize = @Array.instGetElem?Total := by
  funext α
  rfl

@[instance_reducible] def instGetElem?OfGetElemOfDecidableTotal
    {coll : Type u} {idx : Type v} {elem : Type w} {valid : coll → idx → Prop}
    [GetElem coll idx elem valid] [∀ xs i, Decidable (valid xs i)] :
    GetElem? coll idx elem valid where
  getElem? xs i := decidableGetElem? xs i
  getElem! xs i := match decidableGetElem? xs i with
    | some e => e
    | none => default

@[csimp] theorem instGetElem?OfGetElemOfDecidable_eq_total :
    @instGetElem?OfGetElemOfDecidable =
      @instGetElem?OfGetElemOfDecidableTotal := by
  funext coll idx elem valid _ _
  rfl
