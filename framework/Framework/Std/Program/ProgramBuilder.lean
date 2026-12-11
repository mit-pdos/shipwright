import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Framework.Progop.JoinProgram
import Framework.Progop.RestrictProgram
import Framework.Std.Fn

open Runtime (Event)

namespace ProgramBuilder

structure Runnable (PP N E M C L Q : Type) where
  init : Runtime.Initializer PP N
  handle : Codec.Bytes M → Runtime.Handler N E C L
  iface : Codec.Bytes M → N → ProgramQuery.Input L → Q
  codec : Codec.Bytes M

structure Leaf (PP N E M C L Q : Type) extends Runnable PP N E M C L Q where
  pp0 : PP
  empty : PP → N → Bool

structure Edge (M PP PP' C Q C' Q' : Type) where
  pp0 : PP'
  pp : PP' → PP
  ctx : Codec.Bytes M → Event → Q → C' → C
  qy : Codec.Bytes M → Event → Q → Q'

structure Tree1 (PP PP' N E M C L Q C' Q' : Type) where
  leaf : Leaf PP N E M C L Q
  edge : Edge M PP PP' C Q C' Q'

def sameBytes (data msg : Codec.BytesT) : Bool :=
  withPtrEq data msg (fun _ => ByteArray.eqBytes data msg)
    (fun h => (ByteArray.eqBytes_iff data msg).2 h)

theorem sameBytes_iff (data msg : Codec.BytesT) : sameBytes data msg = true ↔
    data = msg := by
  simp [sameBytes, withPtrEq, ByteArray.eqBytes_iff]

def specializeDecoder {M : Type}
    (dec : Codec.BytesT → Option M) (msg : Runtime.Message) :
    Codec.BytesT → Option M :=
  let res := dec msg
  fun (data : Codec.BytesT) => if data = msg then res else dec data

def specializeCodec {M : Type}
    (codec : Codec.Bytes M) (msg : Runtime.Message) : Codec.Bytes M :=
  { enc := codec.enc, dec := specializeDecoder codec.dec msg }

def specializeCodecImpl {M : Type}
    (codec : Codec.Bytes M) (msg : Runtime.Message) : Codec.Bytes M :=
  let res := codec.dec msg
  { enc := codec.enc, dec := fun (data : Codec.BytesT) => if sameBytes data
      msg then res else codec.dec data }

@[csimp] theorem specializeCodec_eq_impl :
    @specializeCodec = @specializeCodecImpl := by
  funext M codec msg
  simp only [specializeCodec, specializeDecoder, specializeCodecImpl,
    Codec.Codec.mk.injEq, true_and]
  funext data
  by_cases h : data = msg
  · simp [h, (sameBytes_iff msg msg).mpr rfl]
  · have : sameBytes data msg = false := by
      cases hs : sameBytes data msg
      · rfl
      · exact absurd ((sameBytes_iff data msg).mp hs) h
    simp [h, this]

theorem specializeCodec_eq {M : Type} (codec : Codec.Bytes M)
    (msg : Runtime.Message) : specializeCodec codec msg = codec := by
  cases codec with
  | mk enc dec =>
    simp only [specializeCodec, specializeDecoder, Codec.Codec.mk.injEq,
      true_and]
    funext data
    by_cases h : data = msg
    · subst h; simp
    · simp [h]

def buildQueryHandler {M N L Q : Type}
    (iface : Codec.Bytes M → N → ProgramQuery.Input L → Q)
    (codec : Codec.Bytes M) : Runtime.QueryHandler N L Q :=
  fun (node : N) (input : Runtime.QueryInput L) =>
    let codec := match input.evt with
      | .message msg _ => specializeCodec codec msg
      | _ => codec
    let sys : ProgramQuery.Cryptography L :=
        { sign := input.sys.sign, verify := input.sys.verify,
            hash := input.sys.hash }
    let input' : ProgramQuery.Input L := { sys := sys, evt := input.evt }
    iface codec node input'

def buildHandler {N E M C L : Type}
    (handle : Codec.Bytes M → Runtime.Handler N E C L) (codec : Codec.Bytes M) :
    Runtime.Handler N E C L :=
  fun (node : N) (input : Runtime.Input E C L) =>
    let codec := match input.evt with
      | .message msg _ => specializeCodec codec msg
      | _ => codec
    handle codec node input

def Runnable.build {PP N E M C L Q : Type} (t : Runnable PP N E M C L Q) :
    Runtime.Program PP N E C L × Runtime.QueryHandler N L Q :=
  ({ init := t.init, handle := t.handle t.codec },
   buildQueryHandler t.iface t.codec)

def build {PP N E M C L Q : Type} (t : Leaf PP N E M C L Q) :
    Runtime.Program PP N E C L × Runtime.QueryHandler N L Q :=
  t.toRunnable.build

def specialized {M : Type} (codec : Codec.Bytes M) (msg : Runtime.Message) :
    Codec.Bytes M :=
  let res := codec.dec msg
  { enc := codec.enc,
    dec := fun (data : Codec.BytesT) =>
      if sameBytes data msg then res else codec.dec data }

theorem specialized_eq {M : Type} (codec : Codec.Bytes M)
    (msg : Runtime.Message) : specialized codec msg = codec := by
  cases codec with
  | mk enc dec =>
    simp only [specialized, Codec.Codec.mk.injEq, true_and]
    funext data
    by_cases h : data = msg
    · subst h; simp [(sameBytes_iff data data).mpr rfl]
    · have : sameBytes data msg = false := by
        cases hs : sameBytes data msg
        · rfl
        · exact absurd ((sameBytes_iff data msg).mp hs) h
      simp [this]

def specOf {M : Type} (codec : Codec.Bytes M) (msg : Runtime.Message)
    (res : Option M) : Codec.Bytes M :=
  { enc := codec.enc,
    dec := fun (data : Codec.BytesT) =>
      if sameBytes data msg then res else codec.dec data }

theorem specOf_eq {M : Type} (codec : Codec.Bytes M) (msg : Runtime.Message)
    (res : Option M) (h : codec.dec msg = res) :
    specOf codec msg res = codec := by
  cases codec with
  | mk enc dec =>
    simp only [specOf, Codec.Codec.mk.injEq, true_and]
    funext data
    by_cases hd : data = msg
    · subst hd; simp [(sameBytes_iff data data).mpr rfl, ← h]
    · have : sameBytes data msg = false := by
        cases hs : sameBytes data msg
        · rfl
        · exact absurd ((sameBytes_iff data msg).mp hs) hd
      simp [this]

def evtDecode {M : Type} (dec : Runtime.Message → Option M) :
    Runtime.Event → Option M
  | .message msg _ => dec msg
  | _ => none

def keyCodec {Msg : Type} (codec : Codec.Bytes (Nat × Msg))
    (evt : Runtime.Event) (kd : Option (Nat × Msg)) (key : Nat) :
    Codec.Bytes Msg × Runtime.Event :=
  match evt with
  | .message msg _ =>
    match kd with
    | some km =>
      if km.1 == key then
        (specOf (JoinProgram.codecAt codec key) msg (some km.2), evt)
      else (JoinProgram.codecAt codec key, .interrupt)
    | none => (JoinProgram.codecAt codec key, .interrupt)
  | _ => (JoinProgram.codecAt codec key, evt)

theorem keyCodec_eq {Msg : Type} (codec : Codec.Bytes (Nat × Msg))
    (evt : Runtime.Event) (key : Nat) :
    keyCodec codec evt (evtDecode codec.dec evt) key =
      (JoinProgram.codecAt codec key,
        JoinProgram.eventFor key codec.dec evt) := by
  cases evt with
  | interrupt => rfl
  | timeout t => rfl
  | message msg sigs =>
    cases hd : codec.dec msg with
    | none => simp [keyCodec, evtDecode, JoinProgram.eventFor, hd]
    | some km =>
      by_cases hk : km.1 = key
      · simp only [keyCodec, evtDecode, JoinProgram.eventFor, hd, hk,
          beq_self_eq_true, ite_true]
        rw [specOf_eq _ _ _
          (by simp [JoinProgram.codecAt, JoinProgram.decoderAt, hd, hk])]
      · simp [keyCodec, evtDecode, JoinProgram.eventFor, hd, hk]

def specAt {Msg : Type} (codec : Codec.Bytes (Nat × Msg)) (key : Nat)
    (msg : Runtime.Message) (res : Option Msg) : Codec.Bytes Msg :=
  { enc := JoinProgram.encoderAt codec.enc key,
    dec := fun (data : Codec.BytesT) =>
      if sameBytes data
          msg then res else JoinProgram.decoderAt codec.dec key data }

theorem specAt_eq {Msg : Type} (codec : Codec.Bytes (Nat × Msg)) (key : Nat)
    (msg : Runtime.Message) (res : Option Msg) :
    specAt codec key msg res = specOf (JoinProgram.codecAt codec key) msg res :=
  rfl

def keyCodecImpl {Msg : Type} (codec : Codec.Bytes (Nat × Msg))
    (evt : Runtime.Event) (kd : Option (Nat × Msg)) (key : Nat) :
    Codec.Bytes Msg × Runtime.Event :=
  match evt with
  | .message msg _ =>
    match kd with
    | some km =>
      if km.1 == key then (specAt codec key msg (some km.2), evt)
      else (JoinProgram.codecAt codec key, .interrupt)
    | none => (JoinProgram.codecAt codec key, .interrupt)
  | _ => (JoinProgram.codecAt codec key, evt)

@[csimp] theorem keyCodec_eq_impl : @keyCodec = @keyCodecImpl :=
  rfl

@[inline]
def buildImpl {PP N E M C L Q : Type} (t : Leaf PP N E M C L Q) :
    Runtime.Program PP N E C L × Runtime.QueryHandler N L Q :=
  ({ init := t.init,
     handle := fun (node : N) (input : Runtime.Input E C L) =>
       let codec := match input.evt with
         | .message msg _ => specialized t.codec msg
         | _ => t.codec
       t.handle codec node input },
   buildQueryHandler t.iface t.codec)

@[csimp] theorem build_eq_impl : @build = @buildImpl := by
  funext PP N E M C L Q t
  simp only [build, Runnable.build, buildImpl]
  congr
  funext node input
  split <;> simp [specialized_eq]

@[inline]
def fold1 {PP PP' N E M C L Q C' Q' : Type}
    (t : Tree1 PP PP' N E M C L Q C' Q') : Leaf PP' N E M C' L Q' :=
  { pp0 := t.edge.pp0,
    init := Function_.compose t.edge.pp t.leaf.init,
    empty := fun (pp : PP') (n : N) => t.leaf.empty (t.edge.pp pp) n,
    handle := RestrictProgram.handle
      (ProgramQuery.instantiateContext t.leaf.iface t.edge.ctx) t.leaf.handle,
    iface := ProgramQuery.instantiateInterface t.leaf.iface t.edge.qy,
    codec := t.leaf.codec }

def choiceNat (keys : Finset Nat) : Nat :=
  if h : keys.card = 0 then
    0
  else
    keys.min' (Finset.card_pos.mp (Nat.pos_of_ne_zero h))

def natEncoder {M : Type} (enc : Codec.Encoder M Codec.BytesT) :
    Codec.Encoder (Nat × M) Codec.BytesT :=
  fun (msg : Nat × M) => StreamCodec.encodeNat msg.1 ++ enc msg.2

def natDecoder {M : Type} (dec : Codec.Decoder M Codec.BytesT) :
    Codec.Decoder (Nat × M) Codec.BytesT :=
  fun (data : Codec.BytesT) =>
    let (first, rest) := StreamCodec.decodeNat data
    let val := dec rest
    match val with
    | some v => some (first, v)
    | none => none

def natCodec {M : Type} (codec : Codec.Bytes M) : Codec.Bytes (Nat × M) :=
  ⟨natEncoder codec.enc, natDecoder codec.dec⟩

structure NatQuery (Q : Type) where
  fn : Nat → Q
  dummy : Nat

def lookupNat {V : Type} (k : Nat) : List (Σ _ : Nat, V) → Option V
  | [] => none
  | e :: l => if e.1 == k then some e.2 else lookupNat k l

theorem lookupNat_eq {V : Type} (k : Nat) (l : List (Σ _ : Nat, V)) :
    lookupNat k l = l.dlookup k := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    by_cases h : a = k
    · subst h; simp [lookupNat]
    · simp [lookupNat, h, ih, List.dlookup_cons_ne l ⟨a, b⟩ (Ne.symm h)]

def keraseNat {V : Type} (k : Nat) : List (Σ _ : Nat, V) → List (Σ _ : Nat, V)
  | [] => []
  | e :: l => if e.1 == k then l else e :: keraseNat k l

theorem keraseNat_eq {V : Type} (k : Nat) (l : List (Σ _ : Nat, V)) :
    keraseNat k l = l.kerase k := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    by_cases h : a = k
    · subst h; simp [keraseNat]
    · have hk := List.kerase_cons_ne (s := (⟨a, b⟩ : Σ _ : Nat, V)) (l := l)
        (Ne.symm h)
      simp [keraseNat, h, ih, hk]

def mapGetNat {V : Type} (m : Dafny.Map Nat V) (k : Nat) : Option V :=
  Finmap.liftOn (β := fun _ : Nat => V) m (fun t => lookupNat k t.entries)
    (fun a b p => by
      simp only [lookupNat_eq]
      exact AList.perm_lookup p)

theorem mapGetNat_eq {V : Type} (m : Dafny.Map Nat V) (k : Nat) :
    mapGetNat m k = m.get? k := by
  induction (m : Finmap (fun _ : Nat => V)) using Finmap.induction_on with
  | H t => simp [mapGetNat, lookupNat_eq, Dafny.Map.get?, AList.lookup]

theorem getOr_eq {V : Type} (m : Dafny.Map Nat V) (k : Nat) (d : V) :
    (if hk : k ∈ m then m.get k hk else d) =
      (match mapGetNat m k with | some n => n | none => d) := by
  rw [mapGetNat_eq]
  by_cases hk : k ∈ m
  · have h := (Dafny.Map.mem_iff_get?_isSome m k).1 hk
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h
    simp [hk, Dafny.Map.get, hn]
  · have h : m.get? k = none := by
      rw [Dafny.Map.mem_iff_get?_isSome] at hk; simpa using hk
    simp [hk, h]
def alterNat {V α : Type} (k : Nat) (f : Option V → Option V × α)
    (l : List (Σ _ : Nat, V)) : List (Σ _ : Nat, V) × α :=
  match lookupNat k l with
  | none =>
    let r := f none
    ((match r.1 with
      | some v => ⟨k, v⟩ :: l
      | none => l), r.2)
  | some v0 =>
    let r := f (some v0)
    let l' := keraseNat k l
    ((match r.1 with
      | some v => ⟨k, v⟩ :: l'
      | none => l'), r.2)

theorem alterNat_eq {V α : Type} (k : Nat) (f : Option V → Option V × α)
    (l : List (Σ _ : Nat, V)) : alterNat k f l =
      ((match (f (l.dlookup k)).1 with
        | some v => l.kinsert k v
        | none => l.kerase k), (f (l.dlookup k)).2) := by
  unfold alterNat
  rw [lookupNat_eq]
  cases h : l.dlookup k with
  | none =>
    have hk : l.kerase k = l :=
      List.kerase_of_notMem_keys (List.dlookup_eq_none.1 h)
    simp only
    cases (f none).1 <;> simp [List.kinsert_def, hk]
  | some v0 =>
    simp only [keraseNat_eq]
    cases (f (some v0)).1 <;> simp [List.kinsert_def]

theorem alterNat_nodupKeys {V α : Type} (k : Nat) (f : Option V → Option V × α)
    (l : List (Σ _ : Nat, V)) (h : l.NodupKeys) :
      (alterNat k f l).1.NodupKeys := by
  rw [alterNat_eq]
  cases (f (l.dlookup k)).1 with
  | some v => exact List.kinsert_nodupKeys k v h
  | none => exact h.kerase k

def mapAlterNat {V α : Type} (m : Dafny.Map Nat V) (k : Nat)
    (f : Option V → Option V × α) : Dafny.Map Nat V × α :=
  Finmap.liftOn (β := fun _ : Nat => V) (γ := (Finmap fun _ : Nat => V) × α) m
    (fun t =>
      let r := alterNat k f t.entries
      (AList.toFinmap ⟨r.1, alterNat_nodupKeys k f t.entries t.nodupKeys⟩, r.2))
    (fun a b p => by
      have hl : a.entries.dlookup k = b.entries.dlookup k := AList.perm_lookup p
      simp only [alterNat_eq, hl]
      congr 1
      apply AList.toFinmap_eq.2
      dsimp only
      split
      · exact List.Perm.kinsert a.nodupKeys p
      · exact List.Perm.kerase a.nodupKeys p)

theorem mapAlterNat_eq {V α : Type} (m : Dafny.Map Nat V) (k : Nat)
    (f : Option V → Option V × α) : mapAlterNat m k f =
      ((match (f (m.get? k)).1 with
        | some v => m.insert k v
        | none => m.erase k), (f (m.get? k)).2) := by
  induction (m : Finmap (fun _ : Nat => V)) using Finmap.induction_on with
  | H t =>
    simp only [mapAlterNat, Finmap.liftOn_toFinmap]
    have hg : Dafny.Map.get? (AList.toFinmap t) k = t.entries.dlookup k := rfl
    rw [hg]
    congr 1
    swap
    · rw [alterNat_eq]
    cases hf : (f (t.entries.dlookup k)).1 with
    | some v =>
      simp only [Dafny.Map.insert, Finmap.insert_toFinmap]
      congr 1
      apply AList.ext
      simp [alterNat_eq, *, AList.insert]
    | none =>
      simp only [Dafny.Map.erase, Finmap.erase_toFinmap]
      congr 1
      apply AList.ext
      simp [alterNat_eq, *, AList.erase]

theorem getNat_eq_mapGetNat {V : Type} (m : Dafny.DescMap Nat V) (k : Nat) :
    m.getNat k = mapGetNat m.toMap k := by
  rw [Dafny.DescMap.getNat_eq, mapGetNat_eq]

theorem alterNat_eq_mapAlterNat {V α : Type} (m : Dafny.DescMap Nat V)
    (k : Nat) (f : Option V → Option V × α) :
    ((m.alterNat k f).1.toMap, (m.alterNat k f).2) = mapAlterNat m.toMap k f := by
  rw [mapAlterNat_eq, Dafny.DescMap.alterNat_fst, Dafny.DescMap.alterNat_snd]
  cases (f (m.toMap.get? k)).1 <;> rfl

def natInterface {MPP PP M N L Q : Type} (pgen : Nat → MPP → PP) (init : PP → N)
    (iface : Codec.Bytes M → N → ProgramQuery.Input L → Q)
    (codec : Codec.Bytes (Nat × M)) (node : JoinProgram.MapNode MPP Nat N)
    (input : ProgramQuery.Input L) : NatQuery Q :=
  { fn := fun (key : Nat) =>
      let codeck := JoinProgram.codecAt codec key
      let nodek := if hk : key ∈ node.knode then node.knode.get key hk
        else init (pgen key node.params)
      let inputk : ProgramQuery.Input L :=
        { sys := input.sys, evt := JoinProgram.eventFor key
            codec.dec input.evt }
      iface codeck nodek inputk,
    dummy := 0 }

@[specialize]
def natInterfaceImpl {MPP PP M N L Q : Type} (pgen : Nat → MPP → PP)
    (init : PP → N) (iface : Codec.Bytes M → N → ProgramQuery.Input L → Q) :
    Codec.Bytes (Nat × M) → JoinProgram.MapNode MPP Nat N →
      ProgramQuery.Input L → NatQuery Q :=
  fun (codec : Codec.Bytes (Nat × M)) (node : JoinProgram.MapNode MPP Nat N)
      (input : ProgramQuery.Input L) =>
    let kd := evtDecode codec.dec input.evt
    { fn := fun (key : Nat) =>
        let ce := keyCodec codec input.evt kd key
        let nodek := match node.kmap.getNat key with
          | some n => n
          | none => init (pgen key node.params)
        let inputk : ProgramQuery.Input L := { sys := input.sys, evt := ce.2 }
        iface ce.1 nodek inputk,
      dummy := 0 }

@[csimp] theorem natInterface_eq_impl : @natInterface = @natInterfaceImpl := by
  funext MPP PP M N L Q pgen init iface codec node input
  simp only [natInterface, natInterfaceImpl, getOr_eq, keyCodec_eq,
    getNat_eq_mapGetNat]
  rfl

def evtKeyNat {M : Type} (dec : Runtime.Message → Option (Nat × M)) :
    Event → Option Nat
  | .message msg _ => match dec msg with
    | some km => some km.1
    | none => none
  | _ => none

def memoAt {Q : Type} (qy : NatQuery Q) : Option Nat → NatQuery Q
  | none => qy
  | some k =>
    let q := qy.fn k
    { fn := fun (key : Nat) => if key == k then q else qy.fn key,
      dummy := qy.dummy }

theorem memoAt_eq {Q : Type} (qy : NatQuery Q) (o : Option Nat) :
    memoAt qy o = qy := by
  cases o with
  | none => rfl
  | some k =>
    simp only [memoAt]
    congr 1
    funext key
    by_cases h : key = k
    · subst h; simp
    · simp [h]

structure TreeNat (MPP PP N E M C L Q : Type) where
  pp0 : MPP
  pgen : Nat → MPP → PP
  leaf : Leaf PP N E M C L Q

noncomputable def foldNat {MPP PP N E M C L Q : Type} [DecidableEq MPP] [DecidableEq N]
    (t : TreeNat MPP PP N E M C L Q) :
    Leaf MPP (JoinProgram.MapNode MPP Nat N) E (Nat × M)
      (JoinProgram.MapContext Nat C) L (NatQuery Q) :=
  let init := fun (mpp : MPP) =>
    ({ params := mpp, kmap := Dafny.DescMap.empty } :
        JoinProgram.MapNode MPP Nat N)
  let empty := fun (mpp : MPP) (n : JoinProgram.MapNode MPP Nat N) =>
    n == { params := mpp, kmap := Dafny.DescMap.empty }

  let prog0 :=
      JoinProgram.compile choiceNat ⟨t.leaf.init, t.leaf.empty, t.leaf.handle⟩
      t.pgen
  let prog := RestrictProgram.program ProgramQuery.identityContext prog0

  { pp0 := t.pp0,
    init := init,
    empty := empty,
    handle := prog.handle,
    iface := natInterface t.pgen t.leaf.init t.leaf.iface,
    codec := natCodec t.leaf.codec }

def descKeys (keys : Finset Nat) : List Nat := keys.sort (· ≥ ·)

theorem iterFromKeySet_choiceNat_spec (keys : Finset Nat) :
    let l := JoinProgram.iterFromKeySet choiceNat keys
    l.Pairwise (· ≥ ·) ∧ l.Nodup ∧ l.toFinset = keys := by
  induction h : keys.card using Nat.strong_induction_on generalizing keys with
  | _ n ih =>
    rw [JoinProgram.iterFromKeySet]
    by_cases he : keys = ∅
    · subst he; simp
    · have hne : keys.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
      have hpick : choiceNat keys = keys.min' hne := by
        have hc : keys.card ≠ 0 := fun hc => he (Finset.card_eq_zero.mp hc)
        simp [choiceNat, hc]
      have hmem : choiceNat keys ∈ keys := hpick ▸ Finset.min'_mem keys hne
      simp only [he, ite_false, hmem, dite_true]
      have hlt : (keys \ {choiceNat keys}).card < n := by
        rw [← h]
        exact Finset.card_lt_card
            (Finset.sdiff_ssubset (by simpa using hmem) (by simp))
      obtain ⟨hp, hn, hf⟩ := ih _ hlt (keys \ {choiceNat keys}) rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hp, by simp, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        have : a ∈ keys := by
          have := List.mem_toFinset.mpr ha
          rw [hf] at this
          exact (Finset.mem_sdiff.mp this).1
        rw [hpick]
        exact Finset.min'_le keys a this
      · rw [List.nodup_append]
        refine ⟨hn, by simp, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        intro hab
        subst hab
        have := List.mem_toFinset.mpr ha
        rw [hf] at this
        simp at this
      · rw [List.toFinset_append, hf]
        simp [Finset.sdiff_union_of_subset
            (Finset.singleton_subset_iff.mpr hmem)]

theorem iterFromKeySet_choiceNat (keys : Finset Nat) :
    JoinProgram.iterFromKeySet choiceNat keys = descKeys keys := by
  obtain ⟨hp, hn, hf⟩ := iterFromKeySet_choiceNat_spec keys
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·)) hp (Finset.pairwise_sort _ _)
  apply List.perm_of_nodup_nodup_toFinset_eq hn (Finset.sort_nodup _ _)
  simp [hf]

def handleIterNat {Msg Node : Type} (dec : Runtime.Message → Option (Nat × Msg))
    (iter0 : List Nat) (nodes : Dafny.Map Nat Node) (evt : Event) : List Nat :=
  match evt with
  | .timeout _ =>
    let iter :=
        if iter0.length = (JoinProgram.setOf_ iter0).card then iter0 else []
    if JoinProgram.setOf_ iter ≠ nodes.keys then descKeys nodes.keys else iter
  | _ => JoinProgram.handleIter choiceNat dec iter0 nodes evt

theorem handleIter_choiceNat {Msg Node : Type}
    (dec : Runtime.Message → Option (Nat × Msg))
    (iter0 : List Nat) (nodes : Dafny.Map Nat Node) (evt : Event) :
    JoinProgram.handleIter choiceNat dec iter0 nodes evt =
      handleIterNat dec iter0 nodes evt := by
  cases evt
  all_goals first
    | rfl
    | simp only [JoinProgram.handleIter, handleIterNat, iterFromKeySet_choiceNat]

@[specialize prog]
def handleKeyNat {MParams Params Node Env Ctx LazySig Msg : Type}
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (mparams : MParams) (pgen : Nat → MParams → Params)
    (sys : Runtime.Procedures Env LazySig) (kctx : Nat → Ctx)
    (evt : Event) (kd : Option (Nat × Msg)) (nodes0 : Dafny.Map Nat Node)
    (nodes : Dafny.Map Nat Node) (env : Env) (codec : Codec.Bytes (Nat × Msg)) :
    List Nat → Dafny.Map Nat Node × Env
  | [] => (nodes, env)
  | key :: rest =>
    let ce := keyCodec codec evt kd key
    let eprog := ProgramCodec.program prog ce.1
    let input : Runtime.Input Env Ctx LazySig :=
      { sys := sys, env := env, ctx := kctx key, evt := ce.2 }
    let r := mapAlterNat nodes key (fun o =>
      let node := match o with
        | some n => n
        | none => eprog.init (pgen key mparams)
      let (node', env') := eprog.handle node input
      (if prog.empty (pgen key mparams) node' then none else some node', env'))
    handleKeyNat prog mparams pgen sys kctx evt kd nodes0 r.1 r.2 codec rest

theorem handleKey_nat {MParams Params Node Env Ctx LazySig Msg : Type}
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (mparams : MParams) (pgen : Nat → MParams → Params)
    (sys : Runtime.Procedures Env LazySig) (kctx : Nat → Ctx)
    (evt : Event) (nodes0 : Dafny.Map Nat Node)
    (nodes : Dafny.Map Nat Node) (env : Env) (codec : Codec.Bytes (Nat × Msg))
    (iter : List Nat) :
    JoinProgram.handleKey prog mparams pgen sys kctx evt nodes0 nodes env codec
        iter =
      handleKeyNat prog mparams pgen sys kctx evt (evtDecode codec.dec evt)
        nodes0 nodes env codec iter := by
  rw [JoinProgram.handleKey_eq_impl]
  induction iter generalizing nodes env with
  | nil => rfl
  | cons key rest ih =>
    simp only [JoinProgram.handleKeyImpl, handleKeyNat, getOr_eq, mapGetNat_eq,
      mapAlterNat_eq, keyCodec_eq]
    split <;> split <;> simp_all

@[specialize prog]
def handleKeyNatD {MParams Params Node Env Ctx LazySig Msg : Type}
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (mparams : MParams) (pgen : Nat → MParams → Params)
    (sys : Runtime.Procedures Env LazySig) (kctx : Nat → Ctx)
    (evt : Event) (kd : Option (Nat × Msg)) (nodes0 : Dafny.Map Nat Node)
    (nodes : Dafny.DescMap Nat Node) (env : Env)
    (codec : Codec.Bytes (Nat × Msg)) :
    List Nat → Dafny.DescMap Nat Node × Env
  | [] => (nodes, env)
  | key :: rest =>
    let ce := keyCodec codec evt kd key
    let eprog := ProgramCodec.program prog ce.1
    let input : Runtime.Input Env Ctx LazySig :=
      { sys := sys, env := env, ctx := kctx key, evt := ce.2 }
    let r := nodes.alterNat key (fun o =>
      let node := match o with
        | some n => n
        | none => eprog.init (pgen key mparams)
      let (node', env') := eprog.handle node input
      (if prog.empty (pgen key mparams) node' then none else some node', env'))
    handleKeyNatD prog mparams pgen sys kctx evt kd nodes0 r.1 r.2 codec rest

theorem handleKeyNatD_eq {MParams Params Node Env Ctx LazySig Msg : Type}
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (mparams : MParams) (pgen : Nat → MParams → Params)
    (sys : Runtime.Procedures Env LazySig) (kctx : Nat → Ctx)
    (evt : Event) (kd : Option (Nat × Msg)) (nodes0 : Dafny.Map Nat Node)
    (nodes : Dafny.DescMap Nat Node) (env : Env)
    (codec : Codec.Bytes (Nat × Msg)) (iter : List Nat) :
    handleKeyNatD prog mparams pgen sys kctx evt kd nodes0 nodes env codec iter =
      let r := handleKeyNat prog mparams pgen sys kctx evt kd nodes0 nodes.toMap
        env codec iter
      (Dafny.DescMap.ofMap r.1, r.2) := by
  induction iter generalizing nodes env with
  | nil => simp [handleKeyNatD, handleKeyNat]
  | cons key rest ih =>
    simp only [handleKeyNatD, handleKeyNat]
    rw [ih, ← alterNat_eq_mapAlterNat]

@[specialize prog]
def compileNat {MParams Params Node Env Msg Ctx LazySig : Type}
    [DecidableEq MParams] [DecidableEq Node]
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (pgen : Nat → MParams → Params) :
    JoinProgram.ProgramT MParams Node Env Msg Ctx LazySig Nat :=
  { init := JoinProgram.init, empty := JoinProgram.empty,
    handle := fun (codec : Codec.Bytes (Nat × Msg))
        (nodes : JoinProgram.MapNode MParams Nat Node)
        (input : Runtime.Input Env (JoinProgram.MapContext Nat Ctx) LazySig) =>
      let iter := handleIterNat codec.dec input.ctx.iter nodes.knode input.evt
      let nodes' := handleKeyNatD prog nodes.params pgen input.sys
        input.ctx.kctx input.evt (evtDecode codec.dec input.evt) nodes.knode
        nodes.kmap input.env codec iter
      ({ params := nodes.params, kmap := nodes'.1 }, nodes'.2) }

theorem compile_choiceNat {MParams Params Node Env Msg Ctx LazySig : Type}
    [DecidableEq MParams] [DecidableEq Node]
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (pgen : Nat → MParams → Params) :
    JoinProgram.compile choiceNat prog pgen = compileNat prog pgen := by
  simp only [JoinProgram.compile, compileNat]
  congr 1
  funext codec nodes input
  simp only [JoinProgram.handle, JoinProgram.handleHelper, handleIter_choiceNat,
    handleKey_nat, handleKeyNatD_eq]
  rfl

@[inline]
def foldNatImpl {MPP PP N E M C L Q : Type} [DecidableEq MPP] [DecidableEq N]
    (t : TreeNat MPP PP N E M C L Q) :
    Leaf MPP (JoinProgram.MapNode MPP Nat N) E (Nat × M)
      (JoinProgram.MapContext Nat C) L (NatQuery Q) :=
  let init := fun (mpp : MPP) =>
    ({ params := mpp, kmap := Dafny.DescMap.empty } :
        JoinProgram.MapNode MPP Nat N)
  let empty := fun (mpp : MPP) (n : JoinProgram.MapNode MPP Nat N) =>
    n == { params := mpp, kmap := Dafny.DescMap.empty }
  let prog0 := compileNat ⟨t.leaf.init, t.leaf.empty, t.leaf.handle⟩ t.pgen
  let prog := RestrictProgram.program ProgramQuery.identityContext prog0
  { pp0 := t.pp0,
    init := init,
    empty := empty,
    handle := prog.handle,
    iface := natInterface t.pgen t.leaf.init t.leaf.iface,
    codec := natCodec t.leaf.codec }

@[csimp] theorem foldNat_eq_impl : @foldNat = @foldNatImpl := by
  funext MPP PP N E M C L Q _ _ t
  simp only [foldNat, foldNatImpl, compile_choiceNat]

end ProgramBuilder
