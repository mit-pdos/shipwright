import Lib4.Pbft3.ReplicationServiceAPI

open Runtime (PublicKey)

namespace PaymentsAPI

abbrev Amount := Nat

abbrev Balances := Dafny.Map PublicKey Amount

inductive Transaction where
  | read_
  | pay (dest : PublicKey) (amt : Amount)
  deriving DecidableEq, Repr, Inhabited

inductive Receipt where
  | status (amt : Amount)
  | processed (ok : Bool)
  deriving DecidableEq, Repr, Inhabited

abbrev Parameters (PrivParams : Type) :=
    ReplicationServiceAPI.Parameters PrivParams Balances

structure Context where
  issue : Unit → Option Transaction
  deriving Nonempty

structure Query where
  receipts : Unit → List Receipt

def lookup (bal : Balances) (k : PublicKey) : Amount :=
  if h : k ∈ bal then bal.get k h else 0

def execute (_dir : Runtime.Members) (bal : Balances)
    (req : ReplicationServiceAPI.Request Transaction) : Balances × Receipt :=
  match req.op with
  | .read_ => (bal, Receipt.status (lookup bal req.src))
  | .pay dest amt =>
    let sbal := lookup bal req.src
    if amt ≤ sbal then
      let bal' := bal.insert req.src (sbal - amt)
      let rbal' := lookup bal' dest
      (bal'.insert dest (rbal' + amt), Receipt.processed true)
    else
      (bal, Receipt.processed false)

def executor : ReplicationServiceAPI.Update Balances Transaction Receipt :=
  execute

abbrev serviceType : ReplicationServiceAPI.ServiceType :=
  ⟨Balances, Transaction, Receipt⟩

abbrev service : ReplicationServiceAPI.Service :=
  { serviceType with update := executor }

abbrev app (opcodec : Codec.Bytes Transaction) (mcodec : Codec.Bytes Balances)
    (rcodec : Codec.Bytes Receipt) : ReplicationServiceAPI.App :=
  { service with opcodec := opcodec, mcodec := mcodec, rcodec := rcodec }

noncomputable def total (bal : Balances) : Amount :=
  if h : bal.size = 0 then
    0
  else
    have hex : ∃ k : PublicKey, k ∈ bal := by
      obtain ⟨x, hx⟩ := Finset.card_ne_zero.1 h
      exact ⟨x, (Dafny.Map.mem_keys bal x).1 hx⟩
    let k : PublicKey := Classical.choose hex
    let bal' : Balances := bal.erase k
    bal.get k (Classical.choose_spec hex) + total bal'
termination_by bal.size
decreasing_by
  show (bal.erase _).keys.card < bal.keys.card
  rw [Dafny.Map.keys_erase]
  exact Finset.card_erase_lt_of_mem
      ((Dafny.Map.mem_keys _ _).2 (Classical.choose_spec hex))

theorem total_peel (bal : Balances) (hs : bal.size ≠ 0) :
    ∃ c, ∃ hc : c ∈ bal, total bal = bal.get c hc + total (bal.erase c) := by
  rw [total]
  simp only [hs, ↓reduceDIte]
  exact ⟨_, Classical.choose_spec _, rfl⟩

theorem size_erase_lt (bal : Balances) (c : PublicKey) (hc : c ∈ bal) :
    (bal.erase c).size < bal.size := by
  show (bal.erase c).keys.card < bal.keys.card
  rw [Dafny.Map.keys_erase]
  exact Finset.card_erase_lt_of_mem ((Dafny.Map.mem_keys _ _).2 hc)

theorem erase_comm (bal : Balances) (a b : PublicKey) :
    (bal.erase a).erase b = (bal.erase b).erase a := by
  ext k
  by_cases ha : k = a
  · subst ha
    by_cases hb : k = b
    · subst hb; rfl
    · rw [Dafny.Map.get?_erase_of_ne _ _ _ hb, Dafny.Map.get?_erase,
          Dafny.Map.get?_erase]
  · by_cases hb : k = b
    · subst hb
      rw [Dafny.Map.get?_erase, Dafny.Map.get?_erase_of_ne _ _ _ ha,
          Dafny.Map.get?_erase]
    · rw [Dafny.Map.get?_erase_of_ne _ _ _ hb,
        Dafny.Map.get?_erase_of_ne _ _ _ ha,
        Dafny.Map.get?_erase_of_ne _ _ _ ha,
          Dafny.Map.get?_erase_of_ne _ _ _ hb]

theorem get_erase_of_ne (bal : Balances) (k c : PublicKey) (hne : c ≠ k)
    (h : c ∈ bal.erase k) (h' : c ∈ bal) :
    (bal.erase k).get c h = bal.get c h' := by
  have e := Dafny.Map.get_eq_get? (bal.erase k) c h
  rw [Dafny.Map.get?_erase_of_ne _ _ _ hne, Dafny.Map.get_eq_get? bal c h'] at e
  exact (Option.some.inj e).symm

theorem total_remove (bal : Balances) (k : PublicKey) (h : k ∈ bal) :
    total bal = bal.get k h + total (bal.erase k) := by
  induction hn : bal.size using Nat.strong_induction_on generalizing bal k with
  | _ n ih =>
    have hs : bal.size ≠ 0 := by
      have := size_erase_lt bal k h
      omega
    obtain ⟨c, hc, e⟩ := total_peel bal hs
    by_cases hci : c = k
    · subst hci
      exact e
    · have hid' : k ∈ bal.erase c :=
          (Dafny.Map.mem_erase _ _ _).2 ⟨fun h' => hci h'.symm, h⟩
      have hc' : c ∈ bal.erase k := (Dafny.Map.mem_erase _ _ _).2 ⟨hci, hc⟩
      have r1 := ih _ (hn ▸ size_erase_lt bal c hc) (bal.erase c) k hid' rfl
      have r2 := ih _ (hn ▸ size_erase_lt bal k h) (bal.erase k) c hc' rfl
      rw [get_erase_of_ne bal c k (fun h' => hci h'.symm) hid' h] at r1
      rw [get_erase_of_ne bal k c hci hc' hc] at r2
      rw [e, r1, r2, erase_comm]
      exact Nat.add_left_comm _ _ _

theorem total_update (bal : Balances) (k : PublicKey) (amt : Amount) :
    total (bal.insert k amt) + lookup bal k = total bal + amt := by
  have hmem : k ∈ bal.insert k amt :=
      (Dafny.Map.mem_insert _ _ _ _).2 (Or.inl rfl)
  have r := total_remove (bal.insert k amt) k hmem
  have hg : (bal.insert k amt).get k hmem = amt := by
    have e := Dafny.Map.get_eq_get? _ _ hmem
    rw [Dafny.Map.get?_insert] at e
    exact (Option.some.inj e).symm
  have hEr : (bal.insert k amt).erase k = bal.erase k := by
    ext x
    by_cases hx : x = k
    · subst hx; rw [Dafny.Map.get?_erase, Dafny.Map.get?_erase]
    · rw [Dafny.Map.get?_erase_of_ne _ _ _ hx,
        Dafny.Map.get?_erase_of_ne _ _ _ hx,
        Dafny.Map.get?_insert_of_ne _ _ _ _ hx]
  rw [r, hg, hEr]
  by_cases hin : k ∈ bal
  · rw [total_remove bal k hin]
    simp only [lookup, hin, ↓reduceDIte]
    unfold Amount at *
    omega
  · have hE : bal.erase k = bal := by
      ext x
      by_cases hx : x = k
      · subst hx
        rw [Dafny.Map.get?_erase, (Dafny.Map.get?_eq_none_iff _ _).2 hin]
      · rw [Dafny.Map.get?_erase_of_ne _ _ _ hx]
    simp only [lookup, hin, ↓reduceDIte, hE]
    unfold Amount at *
    omega

theorem total_stable (dir : Runtime.Members) (bal : Balances)
    (req : ReplicationServiceAPI.Request Transaction) :
    total bal = total (execute dir bal req).1 := by
  unfold execute
  cases hop : req.op with
  | read_ => rfl
  | pay dest amt =>
    dsimp only
    split
    next hle =>
      dsimp only
      have u1 := total_update bal req.src (lookup bal req.src - amt)
      have u2 :=
        total_update (bal.insert req.src (lookup bal req.src - amt)) dest
        (lookup (bal.insert req.src (lookup bal req.src - amt)) dest + amt)
      unfold Amount at *
      omega
    · rfl

end PaymentsAPI
