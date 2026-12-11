import Lib4.Pbft3.FrontendImplementation
import Lib4.Pbft3.ReplicatedLogServiceImplementation

open Runtime (NodeID)
open ProtocolDefinitions (ViewProof)

namespace UnsealFast

open FrontendImplementation

theorem decodeNatIn_extract (V : ByteArray) (p q i stop : Nat) (hs : p + stop ≤ q)
    (hq : q ≤ V.size) :
    StreamCodec.decodeNatIn (V.extract p q) i stop =
      ((StreamCodec.decodeNatIn V (p + i) (p + stop)).1,
        (StreamCodec.decodeNatIn V (p + i) (p + stop)).2 - p) := by
  induction h : stop - i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    rw [StreamCodec.decodeNatIn.eq_1 (V.extract p q) i stop,
      StreamCodec.decodeNatIn.eq_1 V (p + i) (p + stop)]
    by_cases hi : i < stop
    · have h1 : i < stop ∧ i < (V.extract p q).size :=
        ⟨hi, by rw [ByteArray.size_extract]; omega⟩
      have h2 : p + i < p + stop ∧ p + i < V.size := ⟨by omega, by omega⟩
      rw [dif_pos h1, dif_pos h2]
      simp only [ByteArray.getElem_extract]
      split
      · ext <;> simp; omega
      · rw [ih (stop - (i + 1)) (by omega) (i + 1) rfl]
        simp only [Nat.add_assoc]
    · rw [dif_neg (by omega), dif_neg (by omega)]
      ext <;> simp

theorem getElem!_extract (V : ByteArray) (p q k : Nat) (hk : p + k < q)
    (hq : q ≤ V.size) : (V.extract p q)[k]! = V[p + k]! := by
  have h1 : k < (V.extract p q).size := by rw [ByteArray.size_extract]; omega
  rw [getElem!_pos (V.extract p q) k h1, getElem!_pos V (p + k) (by omega),
    ByteArray.getElem_extract]

structure EntryParts where
  src : Nat
  S : Nat
  B : Nat
  cnt : Nat
  C : Nat

structure Part where
  f : Runtime.Future
  src : Nat
  cnt : Nat
  C : Nat
  B : Nat

def entryParts (n : Nat) (V : ByteArray) (p q : Nat) :
    Option EntryParts :=
  if 2 ≤ q - p ∧ V[p]! = 128 ∧ V[p + 1]! = 0 then none else
  let d := StreamCodec.decodeNatIn V p q
  if d.1 ≤ q - d.2 then
    let A := d.2
    let B := d.2 + d.1
    if A + 1 < B ∧ V[A]! = 0 ∧ V[A + 1]! = 0 then
      let s := StreamCodec.decodeNatIn V (A + 2) B
      if s.2 + 1 < B ∧ V[s.2]! = 0 ∧ V[s.2 + 1]! = 1 then
        if s.1 ≥ n then none
        else
          let c := StreamCodec.decodeNatIn V (s.2 + 2) B
          some ⟨s.1, s.2, B, c.1, c.2⟩
      else none
    else none
  else none

theorem checkRequestFast_extract {LazySig : Type} (node : Node)
    (rt : NodeRuntime.QueryInput LazySig) (V : ByteArray) (p q : Nat)
    (hpq : p ≤ q) (hq : q ≤ V.size) :
    checkRequestFast node rt (V.extract p q) =
      match entryParts node.params.size V p q with
      | none => RuntimeLibrary.futureNone
      | some ⟨src, S, B, cnt, C⟩ =>
        RuntimeLibrary.FutureOption.guard
          (rt.sys.verify src (V.extract S B) (V.extract B q))
          (ClientValueCodec.encode { src := src, cnt := cnt, pay := V.extract C B }) := by
  have hsz : (V.extract p q).size = q - p := by rw [ByteArray.size_extract]; omega
  unfold checkRequestFast entryParts
  rw [ClientValueCodec.isBatch_eq_impl]
  unfold ClientValueCodec.isBatchImpl
  by_cases hbat : 2 ≤ q - p ∧ V[p]! = 128 ∧ V[p + 1]! = 0
  · have : (decide (2 ≤ (V.extract p q).size) && (V.extract p q)[0]! == 128 &&
        (V.extract p q)[1]! == 0) = true := by
      rw [getElem!_extract V p q 0 (by omega) hq, getElem!_extract V p q 1 (by omega) hq]
      simp only [Nat.add_zero, hsz, hbat, decide_true, beq_self_eq_true, Bool.and_self]
    rw [if_pos this, if_pos hbat]
  have hnb : ¬ (decide (2 ≤ (V.extract p q).size) && (V.extract p q)[0]! == 128 &&
      (V.extract p q)[1]! == 0) = true := by
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨h2, h0⟩, h1⟩ := h
    rw [hsz] at h2
    rw [getElem!_extract V p q 0 (by omega) hq] at h0
    rw [getElem!_extract V p q 1 (by omega) hq] at h1
    exact hbat ⟨h2, by simpa using h0, h1⟩
  rw [if_neg hnb, if_neg hbat]
  obtain ⟨n, a, hr⟩ : ∃ n a, StreamCodec.decodeNatIn V p q = (n, a) := ⟨_, _, rfl⟩
  have hle : p ≤ a := by have := le_decodeNatIn V p q; rw [hr] at this; exact this
  have hge : a ≤ q := by
    have := StreamCodec.decodeNatIn_le V p q hpq; rw [hr] at this; exact this
  have hd : StreamCodec.decodeNatAt (V.extract p q) 0 = (n, a - p) := by
    rw [decodeNatAt_extract V p q 0 hq, Nat.add_zero, hr]
  simp only [hd, hr]
  by_cases hn : n ≤ q - a
  · have hn' : n ≤ (V.extract p q).size - (a - p) := by rw [hsz]; omega
    rw [dif_pos hn', if_pos hn]
    by_cases h1 : a - p + 1 < a - p + n
    · have h1' : a + 1 < a + n := by omega
      rw [dif_pos h1]
      have e0 : (V.extract p q)[a - p]'(by omega) = V[a]'(by omega) := by
        rw [ByteArray.getElem_extract]; congr 1; omega
      have e1 : (V.extract p q)[a - p + 1]'(by omega) = V[a + 1]'(by omega) := by
        rw [ByteArray.getElem_extract]; congr 1; omega
      simp only [e0, e1, getElem!_pos V a (show a < V.size by omega),
        getElem!_pos V (a + 1) (show a + 1 < V.size by omega)]
      by_cases ht : V[a]'(by omega) = 0 ∧ V[a + 1]'(by omega) = 0
      · obtain ⟨src, j, hs⟩ : ∃ src j,
            StreamCodec.decodeNatIn V (a + 2) (a + n) = (src, j) := ⟨_, _, rfl⟩
        have hle2 : a + 2 ≤ j := by
          have := le_decodeNatIn V (a + 2) (a + n); rw [hs] at this; exact this
        have hge2 : j ≤ a + n := by
          have := StreamCodec.decodeNatIn_le V (a + 2) (a + n) (by omega)
          rw [hs] at this; exact this
        have hsE : StreamCodec.decodeNatIn (V.extract p q) (a - p + 2) (a - p + n) =
            (src, j - p) := by
          rw [decodeNatIn_extract V p q _ _ (by omega) hq,
            show p + (a - p + 2) = a + 2 by omega, show p + (a - p + n) = a + n by omega,
            hs]
        simp only [ht.1, ht.2, h1', and_self, ↓reduceIte, hsE, hs]
        by_cases h2 : j - p + 1 < a - p + n
        · rw [dif_pos h2]
          have f0 : (V.extract p q)[j - p]'(by omega) = V[j]'(by omega) := by
            rw [ByteArray.getElem_extract]; congr 1; omega
          have f1 : (V.extract p q)[j - p + 1]'(by omega) = V[j + 1]'(by omega) := by
            rw [ByteArray.getElem_extract]; congr 1; omega
          simp only [f0, f1, getElem!_pos V j (show j < V.size by omega),
            getElem!_pos V (j + 1) (show j + 1 < V.size by omega)]
          by_cases hu : V[j]'(by omega) = 0 ∧ V[j + 1]'(by omega) = 1
          · simp only [hu.1, hu.2, show j + 1 < a + n by omega, and_self, ↓reduceIte]
            by_cases hsrc : src ≥ node.params.size
            · simp only [hsrc, ↓reduceIte]
            · simp only [hsrc, ↓reduceIte]
              obtain ⟨cnt, k, hc⟩ : ∃ cnt k,
                  StreamCodec.decodeNatIn V (j + 2) (a + n) = (cnt, k) := ⟨_, _, rfl⟩
              have hle3 : j + 2 ≤ k := by
                have := le_decodeNatIn V (j + 2) (a + n); rw [hc] at this; exact this
              have hge3 : k ≤ a + n := by
                have := StreamCodec.decodeNatIn_le V (j + 2) (a + n) (by omega)
                rw [hc] at this; exact this
              have hcE : StreamCodec.decodeNatIn (V.extract p q) (j - p + 2) (a - p + n) =
                  (cnt, k - p) := by
                rw [decodeNatIn_extract V p q _ _ (by omega) hq,
                  show p + (j - p + 2) = j + 2 by omega,
                  show p + (a - p + n) = a + n by omega, hc]
              simp only [hcE, hc]
              rw [ByteArray.extract_extract, ByteArray.extract_extract, hsz,
                show p + (j - p) = j by omega,
                show min (p + (a - p + n)) q = a + n by omega,
                show p + (a - p + n) = a + n by omega,
                show min (p + (q - p)) q = q by omega]
              congr 1
              rw [copySlice_end _ _ _ _ (by omega) (by rw [hsz]; omega)]
              rw [ByteArray.extract_extract, show p + (k - p) = k by omega,
                show min (p + (a - p + n)) q = a + n by omega]
              exact ByteArray.ext_toList (by
                simp [ClientValueCodec.encode, StreamCodec.pushNat_eq,
                  ByteArray.emptyWithCapacity] <;> rfl)
          · have hu' : ¬ (j + 1 < a + n ∧ V[j]'(by omega) = 0 ∧ V[j + 1]'(by omega) = 1) :=
              fun h => hu h.2
            simp only [hu, hu', and_false, false_and, ↓reduceIte]
        · have h2' : ¬ (j + 1 < a + n ∧ V[j]! = 0 ∧ V[j + 1]! = 1) :=
            fun h => h2 (by omega)
          rw [dif_neg h2]
          simp only [h2', and_false, false_and, ↓reduceIte]
      · have ht' : ¬ (a + 1 < a + n ∧ V[a]'(by omega) = 0 ∧ V[a + 1]'(by omega) = 0) :=
          fun h => ht h.2
        simp only [ht, ht', and_false, false_and, ↓reduceIte]
    · have h1'' : ¬ (a + 1 < a + n ∧ V[a]! = 0 ∧ V[a + 1]! = 0) :=
        fun h => h1 (by omega)
      rw [dif_neg h1]
      simp only [h1'', and_false, false_and, ↓reduceIte]
  · have hn' : ¬ n ≤ (V.extract p q).size - (a - p) := by rw [hsz]; omega
    rw [dif_neg hn', if_neg hn]

def scanFrom {LazySig : Type} (n : Nat) (rt : NodeRuntime.QueryInput LazySig)
    (V : ByteArray) (i : Nat) :
    Option (List Part) :=
  if h : i < V.size then
    let e := ClientValueCodec.entryAt V i
    match entryParts n V e.1 e.2 with
    | none => none
    | some ⟨src, S, B, cnt, C⟩ =>
      let f := rt.sys.verify src (V.extract S B) (V.extract B e.2)
      match scanFrom n rt V e.2 with
      | none => none
      | some rest => some (⟨f, src, cnt, C, B⟩ :: rest)
  else some []
termination_by V.size - i
decreasing_by simp only [ClientValueCodec.entryAt]; omega

def valOf (V : ByteArray) (x : Part) :
    ProtocolDefinitions.Value :=
  ClientValueCodec.encode { src := x.src, cnt := x.cnt, pay := V.extract x.C x.B }

theorem extract_min (V : ByteArray) (p q : Nat) :
    V.extract p (min q V.size) = V.extract p q := by
  by_cases h : q ≤ V.size
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega)]
    apply ByteArray.ext_toList
    simp only [ByteArray.toList_data_extract]
    rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp; omega)]

theorem copySlice_any (V buf : ByteArray) (p q : Nat) :
    V.copySlice p buf buf.size (min q V.size - p) false = buf ++ V.extract p q := by
  by_cases hp : p ≤ min q V.size
  · rw [copySlice_end V buf p (min q V.size) hp (Nat.min_le_right _ _), extract_min]
  · rw [show min q V.size - p = 0 by omega, ByteArray.copySlice_eq_append]
    apply ByteArray.ext_toList
    simp only [ByteArray.toList_data_append, ByteArray.toList_data_extract]
    have hb : buf.data.size = buf.size := rfl
    have hd : (List.take q V.data.toList).drop p = [] :=
      List.drop_eq_nil_of_le (by simp; omega)
    simp [hd, hb, List.take_of_length_le]

def packInto (V : ByteArray) (buf : ByteArray) :
    List Part → ByteArray
  | [] => buf
  | x :: xs =>
    let hdr := StreamCodec.pushNat (StreamCodec.pushNat
      (ByteArray.emptyWithCapacity 20) x.src) x.cnt
    let len := min x.B V.size - x.C
    let b1 := StreamCodec.pushNat buf (hdr.size + len) ++ hdr
    packInto V (V.copySlice x.C b1 b1.size len false) xs

theorem valOf_eq (V : ByteArray) (x : Part) :
    valOf V x = StreamCodec.pushNat (StreamCodec.pushNat
      (ByteArray.emptyWithCapacity 20) x.src) x.cnt ++ V.extract x.C x.B :=
  ByteArray.ext_toList (by
    simp [valOf, ClientValueCodec.encode, StreamCodec.pushNat_eq,
      ByteArray.emptyWithCapacity] <;> rfl)

theorem packInto_eq (V buf : ByteArray) (xs : List Part) :
    packInto V buf xs = buf ++ ClientValueCodec.packEntries (xs.map (valOf V)) := by
  induction xs generalizing buf with
  | nil => exact ByteArray.ext_toList (by simp [packInto, ClientValueCodec.packEntries])
  | cons x xs ih =>
    rw [packInto, ih]
    rw [copySlice_any]
    have hv : (valOf V x).size =
        (StreamCodec.pushNat (StreamCodec.pushNat (ByteArray.emptyWithCapacity 20)
          x.src) x.cnt).size + (min x.B V.size - x.C) := by
      rw [valOf_eq, ByteArray.size_append, ByteArray.size_extract]
    rw [← hv]
    simp only [List.map_cons, ClientValueCodec.packEntries]
    rw [valOf_eq]
    exact ByteArray.ext_toList (by simp [StreamCodec.pushNat_eq])

def packParts (V : ByteArray) (xs : List Part) :
    ProtocolDefinitions.Value :=
  packInto V (((ByteArray.emptyWithCapacity
    (xs.foldl (fun a x => a + (x.B - x.C) + 24) 2)).push 128).push 0) xs

theorem packParts_eq (V : ByteArray) (xs : List Part) :
    packParts V xs = ClientValueCodec.encodeBatch (xs.map (valOf V)) := by
  rw [packParts, packInto_eq V _ xs, ClientValueCodec.encodeBatch,
    ClientValueCodec.packList]
  exact ByteArray.ext_toList (by simp [ByteArray.emptyWithCapacity]; rfl)

theorem unsealAll_scan {LazySig : Type} (node : Node)
    (rt : NodeRuntime.QueryInput LazySig) (V : ByteArray) (i : Nat) :
    ReplicatedLogServiceImplementation.unsealAll
        ((ClientValueCodec.unpackEntries (V.drop i)).map (checkRequestFast node rt)) =
      match scanFrom node.params.size rt V i with
      | none => none
      | some xs => if xs.all (fun x => x.f.force ()) then some (xs.map (valOf V))
        else none := by
  induction hm : V.size - i using Nat.strong_induction_on generalizing i with
  | _ m ih =>
    by_cases hi : i < V.size
    · have hb := ClientValueCodec.entryAt_bounds V i hi
      rw [ClientValueCodec.unpackEntries_drop V i hi, scanFrom, dif_pos hi]
      simp only [List.map_cons]
      rw [checkRequestFast_extract node rt V _ _ (by omega) hb.2.2.1]
      have ih' := ih _ (by have h1 := hb.1; have h2 := hb.2.1; omega)
        (ClientValueCodec.entryAt V i).2 rfl
      cases hp : entryParts node.params.size V (ClientValueCodec.entryAt V i).1
          (ClientValueCodec.entryAt V i).2 with
      | none => rfl
      | some parts =>
        obtain ⟨src, S, B, cnt, C⟩ := parts
        simp only [ReplicatedLogServiceImplementation.unsealAll,
          RuntimeLibrary.FutureOption.get_guard]
        rw [ih']
        cases hs : scanFrom node.params.size rt V (ClientValueCodec.entryAt V i).2 with
        | none =>
          cases hf : (rt.sys.verify src (V.extract S B)
              (V.extract B (ClientValueCodec.entryAt V i).2)).force () <;> simp [hf]
        | some rest =>
          cases hf : (rt.sys.verify src (V.extract S B)
              (V.extract B (ClientValueCodec.entryAt V i).2)).force () <;>
            cases hall : rest.all (fun x => x.f.force ()) <;>
            simp [hf, hall, valOf]
    · rw [ClientValueCodec.unpackEntries_drop_end V i hi, scanFrom, dif_neg hi]
      rfl

def unsealFast {LazySig : Type} (node : Node) (rt : NodeRuntime.QueryInput LazySig) :
    LogAPI.UnsealQ :=
  fun (proof : ViewProof) =>
    if ClientValueCodec.isBatch proof then
      match scanFrom node.params.size rt proof 2 with
      | none => { get := fun () => none }
      | some xs =>
        { get := fun () =>
            if xs.all (fun x => x.f.force ()) then some (some (packParts proof xs))
            else none }
    else
      let fok := checkRequestFast node rt proof
      { get := fun () =>
          let res := fok ()
          if res.isSome then some (some res.get!) else none }

theorem unseal_checkRequestFast {LazySig : Type} (node : Node)
    (rt : NodeRuntime.QueryInput LazySig) :
    ReplicatedLogServiceImplementation.unseal_ (checkRequestFast node rt) =
      unsealFast node rt := by
  funext proof
  unfold ReplicatedLogServiceImplementation.unseal_ unsealFast
  split
  · ext u : 2
    cases u
    have h := unsealAll_scan node rt proof 2
    rw [← ClientValueCodec.unpackList] at h
    show (match ReplicatedLogServiceImplementation.unsealAll
        ((ClientValueCodec.unpackList proof).map (checkRequestFast node rt)) with
      | some vs => some (some (ClientValueCodec.encodeBatch vs))
      | none => none) = _
    rw [h]
    cases scanFrom node.params.size rt proof 2 with
    | none => rfl
    | some xs =>
      by_cases hall : (xs.all fun x => x.f.force ()) = true
      · simp [hall, packParts_eq]
      · simp [hall]
  · ext u : 2
    cases u
    rfl

end UnsealFast
