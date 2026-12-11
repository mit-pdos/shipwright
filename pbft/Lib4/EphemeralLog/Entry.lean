import Framework.Std.Program.ProgramBuilder
import Lib4.EphemeralBroadcast.Guards
import Lib4.EphemeralLog.Spec
import Lib4.EphemeralLog.Guards

open Runtime (NodeID Time)
open ProtocolDefinitions (SeqNum ViewValue ViewProof)

open Classical

namespace EphemeralLogRestriction

abbrev ExtraState (P : Type) :=
  SeqNum → Option (AbstractEphemeralBroadcast.ExtraState P)

abbrev Node := SeqNum → Option AbstractEphemeralBroadcast.Node

abbrev State (P : Type) := ProofBuilder.AbstractState (ExtraState P) Node

abbrev ExtraTransition (P : Type) :=
  SeqNum → AbstractEphemeralBroadcast.ExtraTransition P

abbrev Context :=
    JoinProgram.MapContext SeqNum
    EphemeralBroadcastAPI.Context

abbrev Transition (P Nonce : Type) :=
  AbstractNetwork.Transition EphemeralLogAPI.Context Nonce (ExtraTransition P)

abbrev Query := ProgramBuilder.NatQuery EphemeralBroadcastAPI.Query

abbrev Task := SeqNum × AbstractEphemeralBroadcast.Task

abbrev Message (M : Type) := SeqNum × M

abbrev sig (PC P M : Type) :
    ProofBuilder.Sig EphemeralBroadcastAPI.Parameters PC M :=
  .mk (ExtraState P) (ExtraTransition P) Node Context Query Task

abbrev Vertex (PC P M Nonce : Type) :=
  ProofBuilder.Vertex (sig PC P M) Nonce

abbrev PrePrivateCall (M P : Type) :=
    Codec.Bytes M → AbstractEphemeralBroadcast.PrivateCall P

structure Private (P : Type) where
  extra : ExtraState P
  nodes : List (Option Node)

abbrev Edge (P M Nonce : Type) := ProofBuilder.AbstractEdge (ExtraState P)
  (AbstractEphemeralLog.ExtraState (Private P))
  (ExtraTransition P)
  (AbstractEphemeralLog.ExtraTransition (Private P))
  Node
  AbstractEphemeralLog.Node
  M
  Query
  EphemeralLogAPI.Context
  Nonce
  Task
  AbstractEphemeralLog.Task
  (Nat × Nat)

def interpretPrivate {P : Type} (st : State P) : Private P :=
  { extra := st.extra, nodes := st.nodes }

def theEntry : SeqNum := 0

def entrySend {P : Type} (extra : ExtraState P) : Option
      (ViewValue × Option ViewProof) :=
  match extra theEntry with
  | some e => e.send
  | none => none

def EntryValueAt {P : Type} (extra : ExtraState P) (p : ViewValue × ViewProof) :
      Prop :=
  ∃ k : SeqNum,
    match extra k with
    | some e =>
      e.send.isSome ∧
      e.send.get!.2.isSome ∧
      e.send.get!.1 = p.1 ∧
      e.send.get!.2.get! = p.2
    | none => False

def NodeValueAt (nodes : List (Option Node)) (p : ViewValue × ViewProof) :
      Prop :=
  ∃ (id : NodeID) (k : SeqNum),
    id < nodes.length ∧ nodes[id]!.isSome ∧ Dafny.IMap.Mem nodes[id]!.get! k ∧
    (nodes[id]!.get! k).get!.precv.isSome ∧
    (nodes[id]!.get! k).get!.precv.get!.1 = p.1 ∧
    (nodes[id]!.get! k).get!.precv.get!.2 = p.2

def NodeProofAt (nodes : List (Option Node)) (p : ViewValue × ViewProof) :
      Prop :=
  ∃ (id : NodeID) (k : SeqNum),
    id < nodes.length ∧ nodes[id]!.isSome ∧ Dafny.IMap.Mem nodes[id]!.get! k ∧
    (nodes[id]!.get! k).get!.vproof.isSome ∧
    (nodes[id]!.get! k).get!.vproof.get!.2.1 = p.1 ∧
    (nodes[id]!.get! k).get!.vproof.get!.1 = p.2

def entryValues {P : Type} (extra : ExtraState P) (nodes : List (Option Node)) :
    Set (ViewValue × ViewProof) :=
  {p | EntryValueAt extra p ∨ NodeValueAt nodes p ∨ NodeProofAt nodes p}

def entryDeadline {P : Type} (extra : ExtraState P) : Option Time :=
  match extra theEntry with
  | some e => e.deadline
  | none => none

def HasValueCommitAt (node : Node) (num : SeqNum) : Prop :=
  Dafny.IMap.Mem node num ∧ (node num).get!.ccert.isSome ∧
    (node num).get!.ccert.get!.2.isSome

def IsLeastValueCommit (node : Node) (num : SeqNum) : Prop :=
  HasValueCommitAt node num ∧
  (∀ num' : SeqNum, num' < num → ¬ HasValueCommitAt node num')

theorem least_valueCommit_exists (node : Node)
    (num : SeqNum) (h : HasValueCommitAt node num) :
    ∃ res : SeqNum, IsLeastValueCommit node res := by
  classical
  have hex : ∃ n : Nat, HasValueCommitAt node n := ⟨num, h⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun n hn => Nat.find_min hex hn⟩

noncomputable def valueCommitEntry (node : Node) : Option SeqNum :=
  if h : ∃ num : SeqNum, HasValueCommitAt node num then
    have h' : ∃ res : SeqNum, IsLeastValueCommit node res :=
      least_valueCommit_exists node (Classical.choose h)
        (Classical.choose_spec h)
    some (Classical.choose h')
  else
    none

theorem valueCommitEntry_spec (node : Node) :
    ((valueCommitEntry node).isSome → IsLeastValueCommit node
        (valueCommitEntry node).get!) ∧ ((valueCommitEntry node).isNone →
      ∀ num : SeqNum, ¬ HasValueCommitAt node num) := by
  unfold valueCommitEntry
  split
  next h =>
    refine ⟨fun _ => ?_, fun h' => by simp at h'⟩
    exact Classical.choose_spec
      (least_valueCommit_exists node (Classical.choose h)
          (Classical.choose_spec h))
  next h => refine ⟨fun h' => by simp at h', fun _ num hn => h ⟨num, hn⟩⟩

noncomputable def valueCommit (node : Node) : Option ViewValue :=
  let k := valueCommitEntry node
  if k.isSome then some (node k.get!).get!.ccert.get!.2 else none

theorem valueCommitEntry_unique (node : Node) (k : SeqNum)
    (h : IsLeastValueCommit node k) : valueCommitEntry node = some k := by
  have hs := (valueCommitEntry_spec node).1
  cases hv : valueCommitEntry node with
  | none => exact absurd h.1 ((valueCommitEntry_spec node).2 (by simp [hv]) k)
  | some k' =>
    have hk' :
        IsLeastValueCommit node k' := by simpa [hv] using hs (by simp [hv])
    rcases lt_trichotomy k k' with hlt | heq | hgt
    · exact absurd h.1 (hk'.2 k hlt)
    · rw [heq]
    · exact absurd hk'.1 (h.2 k' hgt)

theorem valueCommit_same (node : Node) (node1 : Node) (h1 : ∀ num : SeqNum,
      HasValueCommitAt node num ↔ HasValueCommitAt node1 num)
    (h2 : ∀ num : SeqNum, HasValueCommitAt node num →
      (node1 num).get!.ccert.get!.2 = (node num).get!.ccert.get!.2) :
    valueCommit node1 = valueCommit node := by
  by_cases hex : ∃ num : SeqNum, HasValueCommitAt node num
  · obtain ⟨num, hnum⟩ := hex
    obtain ⟨k, hk⟩ := least_valueCommit_exists node num hnum
    have hk1 : IsLeastValueCommit node1 k :=
      ⟨(h1 k).1 hk.1, fun n hn hc => hk.2 n hn ((h1 n).2 hc)⟩
    unfold valueCommit
    simp only [valueCommitEntry_unique node k hk,
      valueCommitEntry_unique node1 k hk1,
      Option.isSome_some, ↓reduceIte, Option.get!_some]
    rw [h2 k hk.1]
  · have hn : valueCommitEntry node = none := by
      unfold valueCommitEntry; simp [hex]
    have hex1 : ¬ ∃ num : SeqNum, HasValueCommitAt node1 num :=
      fun ⟨n, hn⟩ => hex ⟨n, (h1 n).2 hn⟩
    have hn1 : valueCommitEntry node1 = none := by
      unfold valueCommitEntry; simp [hex1]
    unfold valueCommit
    simp [hn, hn1]

theorem valueCommitEntry_same (node node1 : Node) (h1 : ∀ num : SeqNum,
      HasValueCommitAt node num ↔ HasValueCommitAt node1 num) :
    valueCommitEntry node1 = valueCommitEntry node := by
  by_cases hex : ∃ num : SeqNum, HasValueCommitAt node num
  · obtain ⟨num, hnum⟩ := hex
    obtain ⟨k, hk⟩ := least_valueCommit_exists node num hnum
    have hk1 : IsLeastValueCommit node1 k :=
      ⟨(h1 k).1 hk.1, fun n hn hc => hk.2 n hn ((h1 n).2 hc)⟩
    rw [valueCommitEntry_unique node k hk, valueCommitEntry_unique node1 k hk1]
  · have hn : valueCommitEntry node = none := by
      unfold valueCommitEntry; simp [hex]
    have hex1 : ¬ ∃ num : SeqNum, HasValueCommitAt node1 num :=
      fun ⟨n, hn⟩ => hex ⟨n, (h1 n).2 hn⟩
    have hn1 : valueCommitEntry node1 = none := by
      unfold valueCommitEntry; simp [hex1]
    rw [hn, hn1]

theorem valueCommit_isNone (node : Node) :
    (valueCommit node).isNone = (valueCommitEntry node).isNone := by
  unfold valueCommit
  cases valueCommitEntry node <;> simp

theorem valueCommitEntry_le (node : Node) (n : SeqNum)
    (h : HasValueCommitAt node n) :
    (valueCommitEntry node).isSome ∧ (valueCommitEntry node).get! ≤ n := by
  have hs : (valueCommitEntry node).isSome := by
    by_contra hx
    exact (valueCommitEntry_spec node).2 (by simpa using hx) n h
  refine ⟨hs, ?_⟩
  have hl := (valueCommitEntry_spec node).1 hs
  by_contra hlt
  exact hl.2 n (Nat.lt_of_not_le hlt) h

theorem valueCommit_fresh (node node1 : Node) (k : SeqNum) (v : ViewValue)
    (hA : ∀ num, num ≠ k →
      (HasValueCommitAt node1 num ↔ HasValueCommitAt node num))
    (hA' : ∀ num, num ≠ k → HasValueCommitAt node num →
      (node1 num).get!.ccert.get!.2 = (node num).get!.ccert.get!.2)
    (hB : ¬ HasValueCommitAt node k) (hC : HasValueCommitAt node1 k ↔ v.isSome)
    (hD : HasValueCommitAt node1 k → (node1 k).get!.ccert.get!.2 = v) :
    let c := v.isSome ∧ ((valueCommitEntry node).isNone ∨
      k < (valueCommitEntry node).get!)
    valueCommitEntry node1 = (if c then some k else valueCommitEntry node) ∧
    valueCommit node1 = (if c then some v else valueCommit node) := by
  intro c
  by_cases hc : c
  · obtain ⟨hv, hlt⟩ := hc
    have hk1 : IsLeastValueCommit node1 k := by
      refine ⟨hC.2 hv, fun n hn hhas => ?_⟩
      have hh := (hA n (Nat.ne_of_lt hn)).1 hhas
      obtain ⟨hs, hle⟩ := valueCommitEntry_le node n hh
      rcases hlt with hl | hl
      · rw [Option.isNone_iff_eq_none] at hl
        rw [hl] at hs
        exact absurd hs (by simp)
      · exact absurd
          (Nat.lt_of_lt_of_le hl (Nat.le_trans hle (Nat.le_of_lt hn)))
          (Nat.lt_irrefl _)
    have e := valueCommitEntry_unique node1 k hk1
    have hcc : c := ⟨hv, hlt⟩
    refine ⟨by rw [e, ite_eq_left hcc], ?_⟩
    rw [ite_eq_left hcc]
    unfold valueCommit
    simp [e, hD (hC.2 hv)]
  · rw [ite_eq_right hc, ite_eq_right hc]
    cases hK : valueCommitEntry node with
    | none =>
      have hno : ∀ n, ¬ HasValueCommitAt node n :=
        (valueCommitEntry_spec node).2 (by simp [hK])
      have hv : ¬ v.isSome := fun hv => hc ⟨hv, by simp [hK]⟩
      have hno1 : ∀ n, ¬ HasValueCommitAt node1 n := by
        intro n hn
        by_cases hnk : n = k
        · subst hnk; exact hv (hC.1 hn)
        · exact hno n ((hA n hnk).1 hn)
      have e1 : valueCommitEntry node1 = none := by
        unfold valueCommitEntry; simp [hno1]
      refine ⟨e1, ?_⟩
      unfold valueCommit
      simp [e1, hK]
    | some K =>
      have hl : IsLeastValueCommit node K := by
        simpa [hK] using (valueCommitEntry_spec node).1 (by simp [hK])
      have hKk : K ≠ k := fun h => hB (h ▸ hl.1)
      have hk1 : IsLeastValueCommit node1 K := by
        refine ⟨(hA K hKk).2 hl.1, fun n hn hhas => ?_⟩
        by_cases hnk : n = k
        · subst hnk
          have hv := hC.1 hhas
          exact hc ⟨hv, Or.inr (by simpa [hK] using hn)⟩
        · exact hl.2 n hn ((hA n hnk).1 hhas)
      have e := valueCommitEntry_unique node1 K hk1
      refine ⟨e, ?_⟩
      unfold valueCommit
      simp [e, hK, hA' K hKk hl.1]

end EphemeralLogRestriction
