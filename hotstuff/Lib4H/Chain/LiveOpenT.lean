import Lib4H.Chain.LiveTask
import Lib4H.Chain.LiveOpenA
import Lib4H.Chain.LiveOpenB
import Lib4H.Chain.LiveOpenC
import Lib4H.Chain.LiveOpenD
import Lib4H.Chain.LiveOpenE
import Lib4H.Chain.LiveOpenF
import Lib4H.Chain.LiveOpenG
import Lib4H.Chain.LiveOpenH
import Lib4H.Chain.LiveOpenI
import Lib4H.Chain.StaticLaws
import Lib4H.Chain.LiveOpenJ
import Lib4H.Chain.LiveOpenK
import Lib4H.Chain.LiveOpenL
import Lib4H.Chain.LiveOpenM
import Lib4H.Chain.LiveOpenN
import Lib4H.Chain.LiveOpenO
import Lib4H.Chain.LiveOpenP
import Lib4H.Chain.LiveOpenQ
import Lib4H.Chain.LiveOpenS

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveOpenT

variable {M P Nonce : Type}

def ConsecutiveHonest (st : State P) : Prop :=
  ∃ i ni nj, HonestNode st.nodes i ni ∧
    HonestNode st.nodes ((i + 1) % st.nodes.length) nj

def ConfigOk (st : State P) : Prop :=
  2 ≤ st.nodes.length ∧ ConsecutiveHonest st

theorem leader_pos (l0 n v : Nat) (hv : 1 ≤ v) (hn : 0 < n) :
    ProtocolDefinitions.leader l0 n v < n := by
  obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
  rw [ProtocolDefinitions.leader_succ]
  split <;> omega

theorem leader_add (l0 n v k : Nat) (hv : 1 ≤ v) (hn : 0 < n) :
    ProtocolDefinitions.leader l0 n (v + k) =
      (ProtocolDefinitions.leader l0 n v + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt (leader_pos l0 n v hv hn)]
  | succ k ih =>
    rw [← Nat.add_assoc, ProtocolDefinitions.leader_succ, ih,
      show ProtocolDefinitions.leader l0 n v + (k + 1) =
        (ProtocolDefinitions.leader l0 n v + k) + 1 by omega,
      ← Nat.mod_add_mod (ProtocolDefinitions.leader l0 n v + k) n 1]
    have hx := Nat.mod_lt (ProtocolDefinitions.leader l0 n v + k) hn
    generalize (ProtocolDefinitions.leader l0 n v + k) % n = x at hx ⊢
    split
    · rw [show x + 1 = n by omega, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega)]

theorem leaderAt_eq (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (st : State P) (h : ChainEdgeInvar pcall0 codec st) (u : View) :
    leaderAt st u = some (ProtocolDefinitions.leader
      (interpretExtra st).params.leader0 st.nodes.length u) := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (h.2.2.2.1 u).1
  have hv : e.params.view = u := h.2.2.2.2.params u e he
  have hl := h.2.2.2.2.leaders u e he
  simp only [leaderAt, he, Option.map_some, AbstractHotStuffView.leader, hv, hl]

theorem honest_lt {N : Type} {nodes : List (Option N)} {i : Nat} {n : N}
    (h : HonestNode nodes i n) : i < nodes.length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem good_of_consecutive (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (h : ChainEdgeInvar pcall0 codec st) (hC : ConsecutiveHonest st) (W : Nat) :
    ∃ d, 2 ≤ d ∧ d ≤ st.nodes.length + 1 ∧ Good st (W + d) := by
  obtain ⟨i, ni, nj, hi, hj⟩ := hC
  have hin := honest_lt hi
  have hn : 0 < st.nodes.length := by omega
  generalize hL : (interpretExtra st).params.leader0 = L
  have hlead := fun u => (leaderAt_eq pcall0 codec st h u).trans (by rw [hL])
  generalize hN : st.nodes.length = n at hin hn hlead hj
  have ha := leader_pos L n (W + 1) (by omega) hn
  generalize hA : ProtocolDefinitions.leader L n (W + 1) = a at ha
  have hk : ∃ k, k < n ∧ a + k = i ∨ (k < n ∧ a + k = i + n) := by
    by_cases hai : a ≤ i
    · exact ⟨i - a, Or.inl ⟨by omega, by omega⟩⟩
    · exact ⟨i + n - a, Or.inr ⟨by omega, by omega⟩⟩
  obtain ⟨k, hk⟩ := hk
  have hkn : k < n := by rcases hk with hk | hk <;> exact hk.1
  have hmod : (a + k) % n = i := by
    rcases hk with hk | hk
    · rw [hk.2, Nat.mod_eq_of_lt hin]
    · rw [hk.2, Nat.add_mod_right, Nat.mod_eq_of_lt hin]
  have h1 : ProtocolDefinitions.leader L n (W + 1 + k) = i := by
    rw [leader_add L n (W + 1) k (by omega) hn, hA, hmod]
  have h2 : ProtocolDefinitions.leader L n (W + 1 + k + 1) = (i + 1) % n := by
    rw [ProtocolDefinitions.leader_succ, h1]
    split
    · rw [show i + 1 = n by omega, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨k + 2, by omega, by omega, by show (1 : Nat) ≤ W + (k + 2); omega, ?_, ?_⟩
  · refine ⟨i, ?_, ni, hi⟩
    rw [show W + (k + 2) - 1 = W + 1 + k by omega, hlead, h1]
  · refine ⟨(i + 1) % n, ?_, nj, hj⟩
    rw [show W + (k + 2) = W + 1 + k + 1 by omega, hlead, h2]

theorem togo_bound_of_consecutive (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hC : ∀ st : State P, ChainEdgeInvar pcall0 codec st → ConsecutiveHonest st) :
    ∀ atask (st : State P)
      (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
      (qy : Option Query),
      LiveRotate.Pre pcall0 params crypto codec st tr qy →
      ¬ LiveRotate.Fair2 pcall0 params crypto codec atask st tr qy →
      st.stable = true → SyncOk st → FrontierBounded st →
      ¬ RegionAt st (frontier st) → ¬ PendingR st (frontier st) →
      ∃ d, 2 ≤ d ∧ d < togoBound st ∧ Good st (frontier st + d) := by
  intro _ st _ _ hpre _ _ _ _ _ _
  have hI : ChainEdgeInvar pcall0 codec st := hpre.1
  obtain ⟨d, hd2, hdn, hg⟩ := good_of_consecutive pcall0 codec st hI (hC st hI) (frontier st)
  have hn : 0 < st.nodes.length := by
    obtain ⟨i, ni, _, hi, _⟩ := hC st hI
    have := honest_lt hi; omega
  exact ⟨d, hd2, by unfold togoBound; omega, hg⟩

theorem twoHonest_of_configOk (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (hC : ∀ st : State P, ChainEdgeInvar pcall0 codec st → ConfigOk st) :
    LiveOpenI.TwoHonestInvar pcall0 codec := by
  intro st hI
  obtain ⟨h2, i, ni, nj, hi, hj⟩ := hC st hI
  have hin := honest_lt hi
  refine ⟨i, (i + 1) % st.nodes.length, ni, nj, ?_, hi, hj⟩
  generalize st.nodes.length = n at h2 hin
  by_cases hlt : i + 1 < n
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [show i + 1 = n by omega, Nat.mod_self]; omega

theorem togo_bound_of_configOk (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hC : ∀ st : State P, ChainEdgeInvar pcall0 codec st → ConfigOk st) :
    ∀ atask (st : State P)
      (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
      (qy : Option Query),
      LiveRotate.Pre pcall0 params crypto codec st tr qy →
      ¬ LiveRotate.Fair2 pcall0 params crypto codec atask st tr qy →
      st.stable = true → SyncOk st → FrontierBounded st →
      ¬ RegionAt st (frontier st) → ¬ PendingR st (frontier st) →
      ∃ d, 2 ≤ d ∧ d < togoBound st ∧ Good st (frontier st + d) :=
  togo_bound_of_consecutive (Nonce := Nonce) pcall0 params crypto codec
    fun st hI => (hC st hI).2

theorem consecutiveHonest_next (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (h : ConsecutiveHonest st) :
    ConsecutiveHonest (nextState pcall0 crypto codec st tr qy) := by
  obtain ⟨i, ni, nj, hi, hj⟩ := h
  obtain ⟨ni', hi'⟩ := LiveOpenA.honest_post pcall0 crypto codec st tr qy i ni hi
  rw [← LiveStepInvar.nodes_length pcall0 crypto codec st tr qy] at hj
  obtain ⟨nj', hj'⟩ := LiveOpenA.honest_post pcall0 crypto codec st tr qy _ nj hj
  exact ⟨i, ni', nj', hi', hj'⟩

theorem configOk_next (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (h : ConfigOk st) :
    ConfigOk (nextState pcall0 crypto codec st tr qy) :=
  ⟨by rw [LiveStepInvar.nodes_length pcall0 crypto codec st tr qy]; exact h.1,
   consecutiveHonest_next pcall0 crypto codec st tr qy h.2⟩

theorem consecutive_of_majority {N : Type} (nodes : List (Option N))
    (h : nodes.length < 2 *
      ((Finset.range nodes.length).filter (fun i => ∃ a, HonestNode nodes i a)).card) :
    ∃ i a b, HonestNode nodes i a ∧ HonestNode nodes ((i + 1) % nodes.length) b := by
  by_contra hno
  push Not at hno
  generalize hn : nodes.length = n at h hno
  set S := (Finset.range n).filter (fun i => ∃ a, HonestNode nodes i a) with hS
  have hpos : 0 < n := by
    by_contra h0
    have h00 : n = 0 := by omega
    subst h00
    simp [hS] at h
  have himg : S.image (fun i => (i + 1) % n) ⊆ Finset.range n \ S := by
    intro j hj
    simp only [Finset.mem_image, hS, Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨i, ⟨_, a, ha⟩, rfl⟩ := hj
    simp only [Finset.mem_sdiff, Finset.mem_range, hS, Finset.mem_filter, not_and, not_exists]
    exact ⟨Nat.mod_lt _ hpos, fun _ b hb => hno i a b ha hb⟩
  have hinj : Set.InjOn (fun i => (i + 1) % n) (S : Set Nat) := by
    intro x hx y hy hxy
    simp only [hS, Finset.coe_filter, Finset.mem_range] at hx hy
    simp only at hxy
    have hx' := hx.1; have hy' := hy.1
    by_cases hx1 : x + 1 < n <;> by_cases hy1 : y + 1 < n
    · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hxy; omega
    · rw [Nat.mod_eq_of_lt hx1, show y + 1 = n by omega, Nat.mod_self] at hxy; omega
    · rw [Nat.mod_eq_of_lt hy1, show x + 1 = n by omega, Nat.mod_self] at hxy; omega
    · omega
  have h1 := Finset.card_le_card himg
  rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _),
    Finset.card_range] at h1
  have h2 : S.card ≤ n := by
    simpa using Finset.card_le_card (Finset.filter_subset (fun i => ∃ a, HonestNode nodes i a) (Finset.range n))
  rw [← hS] at h1
  omega

def HonestMajority (st : State P) : Prop :=
  st.nodes.length < 2 *
    ((Finset.range st.nodes.length).filter (fun i => ∃ a, HonestNode st.nodes i a)).card

theorem consecutiveHonest_of_majority (st : State P) (h : HonestMajority st) :
    ConsecutiveHonest st :=
  consecutive_of_majority st.nodes h

theorem configOk_of_majority (st : State P) (h2 : 2 ≤ st.nodes.length)
    (h : HonestMajority st) : ConfigOk st :=
  ⟨h2, consecutiveHonest_of_majority st h⟩

end LiveOpenT

end ChainRestriction
