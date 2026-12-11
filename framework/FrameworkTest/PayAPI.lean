import Framework.Dafny.Map
import FrameworkTest.ServiceAPI

open Runtime (NodeID)

namespace PayAPI

abbrev Amount := Nat

abbrev Balances := Dafny.Map NodeID Amount

inductive Transaction where
  | read_
  | pay (dest : NodeID) (amt : Amount)
  deriving DecidableEq, Repr, Inhabited

inductive Receipt where
  | status (amt : Amount)
  | processed (ok : Bool)
  deriving DecidableEq, Repr, Inhabited

abbrev Parameters := ServiceAPI.Parameters Balances

structure Context where
  issue : Unit → Option Transaction
  deriving Nonempty

structure Query where
  receipts : Unit → List Receipt

def lookup (bal : Balances) (id : NodeID) : Amount :=
  if h : id ∈ bal then bal.get id h else 0

def execute (bal : Balances) (req : ServiceAPI.Request Transaction) :
    Balances × Receipt :=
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

def executor : ServiceAPI.Update Balances Transaction Receipt :=
  fun (bal : Balances) (req : ServiceAPI.Request Transaction) => execute bal req

noncomputable def total (bal : Balances) : Amount :=
  if h : bal.size = 0 then
    0
  else
    have hex : ∃ id : NodeID, id ∈ bal := by
      obtain ⟨x, hx⟩ := Finset.card_ne_zero.1 h
      exact ⟨x, (Dafny.Map.mem_keys bal x).1 hx⟩
    let id : NodeID := Classical.choose hex
    let bal' : Balances := bal.erase id
    bal.get id (Classical.choose_spec hex) + total bal'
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

theorem size_erase_lt (bal : Balances) (c : NodeID) (hc : c ∈ bal) :
    (bal.erase c).size < bal.size := by
  show (bal.erase c).keys.card < bal.keys.card
  rw [Dafny.Map.keys_erase]
  exact Finset.card_erase_lt_of_mem ((Dafny.Map.mem_keys _ _).2 hc)

theorem erase_comm (bal : Balances) (a b : NodeID) :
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

theorem get_erase_of_ne (bal : Balances) (k c : NodeID) (hne : c ≠ k)
    (h : c ∈ bal.erase k) (h' : c ∈ bal) :
    (bal.erase k).get c h = bal.get c h' := by
  have e := Dafny.Map.get_eq_get? (bal.erase k) c h
  rw [Dafny.Map.get?_erase_of_ne _ _ _ hne, Dafny.Map.get_eq_get? bal c h'] at e
  exact (Option.some.inj e).symm

theorem total_remove (bal : Balances) (id : NodeID) (h : id ∈ bal) :
    total bal = bal.get id h + total (bal.erase id) := by
  induction hn : bal.size using Nat.strong_induction_on generalizing bal id with
  | _ n ih =>
    have hs : bal.size ≠ 0 := by
      have := size_erase_lt bal id h
      omega
    obtain ⟨c, hc, e⟩ := total_peel bal hs
    by_cases hci : c = id
    · subst hci
      exact e
    · have hid' : id ∈ bal.erase c :=
          (Dafny.Map.mem_erase _ _ _).2 ⟨fun h' => hci h'.symm, h⟩
      have hc' : c ∈ bal.erase id := (Dafny.Map.mem_erase _ _ _).2 ⟨hci, hc⟩
      have r1 := ih _ (hn ▸ size_erase_lt bal c hc) (bal.erase c) id hid' rfl
      have r2 := ih _ (hn ▸ size_erase_lt bal id h) (bal.erase id) c hc' rfl
      rw [get_erase_of_ne bal c id (fun h' => hci h'.symm) hid' h] at r1
      rw [get_erase_of_ne bal id c hci hc' hc] at r2
      rw [e, r1, r2, erase_comm]
      exact Nat.add_left_comm _ _ _

theorem total_update (bal : Balances) (id : NodeID) (amt : Amount) :
    total (bal.insert id amt) + lookup bal id = total bal + amt := by
  have hmem : id ∈ bal.insert id amt :=
      (Dafny.Map.mem_insert _ _ _ _).2 (Or.inl rfl)
  have r := total_remove (bal.insert id amt) id hmem
  have hg : (bal.insert id amt).get id hmem = amt := by
    have e := Dafny.Map.get_eq_get? _ _ hmem
    rw [Dafny.Map.get?_insert] at e
    exact (Option.some.inj e).symm
  have hEr : (bal.insert id amt).erase id = bal.erase id := by
    ext k
    by_cases hk : k = id
    · subst hk; rw [Dafny.Map.get?_erase, Dafny.Map.get?_erase]
    · rw [Dafny.Map.get?_erase_of_ne _ _ _ hk,
        Dafny.Map.get?_erase_of_ne _ _ _ hk,
        Dafny.Map.get?_insert_of_ne _ _ _ _ hk]
  rw [r, hg, hEr]
  by_cases hin : id ∈ bal
  · rw [total_remove bal id hin]
    simp only [lookup, hin, ↓reduceDIte]
    unfold Amount at *
    omega
  · have hE : bal.erase id = bal := by
      ext k
      by_cases hk : k = id
      · subst hk
        rw [Dafny.Map.get?_erase, (Dafny.Map.get?_eq_none_iff _ _).2 hin]
      · rw [Dafny.Map.get?_erase_of_ne _ _ _ hk]
    simp only [lookup, hin, ↓reduceDIte, hE]
    unfold Amount at *
    omega

theorem total_stable (bal : Balances) (req : ServiceAPI.Request Transaction) :
    total bal = total (execute bal req).1 := by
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

end PayAPI
