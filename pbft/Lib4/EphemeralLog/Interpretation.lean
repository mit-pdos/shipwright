import Lib4.EphemeralLog.Entry

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum ViewValue ValueCertificate)
open Classical

namespace EphemeralLogRestriction

def interpretParams {P : Type} (extra : ExtraState P) :
    AbstractEphemeralLog.Parameters :=
  match extra 0 with
  | some e =>
    { leader0 := e.params.leader0, view := e.params.view, entry := theEntry }
  | none => { leader0 := 0, view := 0, entry := theEntry }

def EntryStable {P : Type} (extra : ExtraState P) : Prop :=
  match extra theEntry with
  | some e => e.pstable = true
  | none => False

noncomputable def interpretExtra {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) : AbstractEphemeralLog.ExtraState (Private P) :=
  let osend := entrySend st.extra

  { params := interpretParams st.extra,
    priv := interpretPrivate st,
    send := osend,
    sentry := if osend.isSome then some theEntry else none,
    evalues := entryValues st.extra st.nodes,
    pstable := decide (EntryStable st.extra),
    deadline := entryDeadline st.extra }

def nodePrepareHelper (node : Node) (num : SeqNum) (budget : Nat) : Option
      (ValueCertificate × ViewValue) :=
  if budget = 0 then
    none
  else
    let rest := nodePrepareHelper node (num+1) (budget-1)
    let here := if Dafny.IMap.Mem node num then (node num).get!.pcert else none
    if rest.isSome && (rest.get!.2.isSome || here.isNone) then rest else here
termination_by budget

def nodePrepare (node : Node) : Option (ValueCertificate × ViewValue) :=
  nodePrepareHelper node 0 EphemeralLogAPI.logWindow

theorem nodePrepareHelper_succ (node : Node) (num : SeqNum)
    (b : Nat) (h : Dafny.IMap.Mem node num) : nodePrepareHelper node num (b+1) =
      (let rest := nodePrepareHelper node (num+1) b
       let here := (node num).get!.pcert
       if rest.isSome &&
         (rest.get!.2.isSome || here.isNone) then rest else here) := by
  rw [nodePrepareHelper]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, h]

theorem nodePrepare_none_at (node : Node) (num : SeqNum) (budget : Nat)
    (h : ∀ k : SeqNum, Dafny.IMap.Mem node k) :
    (nodePrepareHelper node num budget).isNone ↔
      (∀ k : SeqNum, num ≤ k ∧ k < num + budget →
        (node k).get!.pcert.isNone) := by
  unfold SeqNum at *
  induction budget generalizing num with
  | zero =>
    rw [nodePrepareHelper]
    simp only [↓reduceIte, Option.isNone_none, true_iff]; intro k hk; omega
  | succ b ih =>
    rw [nodePrepareHelper_succ node num b (h num)]
    have ih' := ih (num+1)
    dsimp only
    split
    next hc =>
      simp only [Bool.and_eq_true] at hc
      have hrs := hc.1
      constructor
      · intro hn; cases hr : nodePrepareHelper node (num+1) b <;> simp_all
      · intro hall
        have : (nodePrepareHelper node (num+1) b).isNone :=
          ih'.2 (fun k hk => hall k ⟨by omega, by omega⟩)
        cases hr : nodePrepareHelper node (num+1) b <;> simp_all
    next hc =>
      constructor
      · intro hn k hk
        by_cases hk0 : k = num
        · subst hk0; exact hn
        · cases hr : (nodePrepareHelper node (num+1) b) with
          | none => exact ih'.1 (by simp [hr]) k ⟨by omega, by omega⟩
          | some r =>
            rw [hr] at hc
            simp [hn] at hc
      · intro hall
        exact hall num ⟨le_refl _, by omega⟩

theorem nodePrepare_at (node : Node) (num : SeqNum) (budget : Nat)
    (h1 : ∀ k : SeqNum, Dafny.IMap.Mem node k)
    (h2 : (nodePrepareHelper node num budget).isSome) :
    ∃ k : SeqNum, num ≤ k ∧ k < num + budget ∧
        (node k).get!.pcert = nodePrepareHelper node num budget := by
  unfold SeqNum at *
  induction budget generalizing num with
  | zero =>
    rw [nodePrepareHelper] at h2; simp at h2
  | succ b ih =>
    rw [nodePrepareHelper_succ node num b (h1 num)] at h2 ⊢
    dsimp only at h2 ⊢
    split
    next hc =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨k, hk1, hk2, hk3⟩ := ih (num+1) hc.1
      exact ⟨k, by omega, by omega, hk3⟩
    · exact ⟨num, le_refl _, by omega, rfl⟩

theorem nodePrepare_step (node : Node) (node1 : Node)
    (h1 : ∀ k : SeqNum, Dafny.IMap.Mem node k ∧
        Dafny.IMap.Mem node1 k) (h2 : ∀ k : SeqNum,
      (node k).get!.pcert.isSome → (node1 k).get!.pcert.isSome) :
    (nodePrepare node1).isNone → (nodePrepare node).isNone := by
  intro hn
  unfold nodePrepare at *
  rw [nodePrepare_none_at node1 0 _ (fun k => (h1 k).2)] at hn
  rw [nodePrepare_none_at node 0 _ (fun k => (h1 k).1)]
  intro k hk
  have := hn k hk
  cases hc : (node k).get!.pcert with
  | none => rfl
  | some c =>
    have := h2 k (by simp [hc])
    simp_all

noncomputable def interpretNodeAt (node : Node) : AbstractEphemeralLog.Node :=
  { vproof := if Dafny.IMap.Mem node theEntry then (node theEntry).get!.vproof else none,
    pcert := nodePrepare node,
    ccert := if Dafny.IMap.Mem node theEntry ∧ (node theEntry).get!.ccert.isSome
             then some (node theEntry).get!.ccert.get!.2 else none,
    vcommit := valueCommit node,
    ventry := valueCommitEntry node }

noncomputable def interpretNode {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (node : Node) : AbstractEphemeralLog.Node :=
  interpretNodeAt node

end EphemeralLogRestriction
