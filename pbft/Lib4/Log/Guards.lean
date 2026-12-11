import Lib4.Log.Spec
import Framework.HonestNodeProof

open Runtime (NodeID Event)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractLog

variable {Private Message Nonce : Type}

theorem retireOk_iff (st : State Private) (tr : Transition Private Nonce) :
    RetireOk st tr ↔ (match tr.base with
      | .local_ dest ctx _ =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true →
          ∀ num, num ∈ st.nodes[dest]!.get!.retired → num < ctx.low
      | .global _ => True) := by
  unfold RetireOk
  cases tr.base with
  | global _ => exact Iff.rfl
  | local_ dest ctx l =>
    dsimp only
    exact forall_honestNode_iff_get! st.nodes dest
        (fun n => ∀ num, num ∈ n.retired → num < ctx.low)

theorem noneRetired_iff (st : State Private)
    (num : SeqNum) : NoneRetired st num ↔
      ∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
        num ∉ st.nodes[h]!.get!.retired := by
  simp only [NoneRetired, forall_honestNode_iff_get!]

theorem leaderHonest_iff (st : State Private) (e : Nat) : LeaderHonest st e ↔
      (leaderOf st e < st.nodes.length ∧
          st.nodes[leaderOf st e]!.isSome = true) := by
  unfold LeaderHonest
  simpa using exists_honestNode_iff_get! st.nodes (leaderOf st e)
      (fun _ => True)

theorem leaderRetired_iff (st : State Private)
    (num : SeqNum) (e : Nat) : LeaderRetired st num e ↔
      (LeaderHonest st e ∧ num ∈ st.nodes[leaderOf st e]!.get!.retired) := by
  unfold LeaderRetired
  rw [leaderHonest_iff]
  rw [exists_honestNode_iff_get! st.nodes (leaderOf st e)
      (fun n => num ∈ n.retired), and_assoc]

theorem initNodes_iff (nodes : List (Option Node)) : InitNodes nodes ↔
      ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
        nodes[id]!.get! =
          { done := ∅, active := ∅, flags := ∅, entered := ∅,
             retired := ∅ } := by
  simp only [InitNodes, forall_honestNode_iff_get!]

theorem honestContextStep_iff (pcall : PrivateCall Private)
    (st : State Private) (tr : Transition Private Nonce) :
    HonestContextStep pcall st tr ↔ (match tr.base with
      | .local_ dest _ _ =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true →
            ContextStep pcall st tr
      | .global _ => True) := by
  unfold HonestContextStep
  cases tr.base with
  | global _ => exact Iff.rfl
  | local_ dest ctx l => dsimp only; rw [honestNode_iff_guard]

theorem allCommittedAfter_iff
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (num : SeqNum) :
    AllCommittedAfter pcall crypto codec st tr num ↔
      ∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome = true → num ∈
          (match tr.base with
           | .local_ dest _ _ =>
             if id = dest then
               (nextNodeLocal pcall crypto codec st tr st.nodes[id]!.get!).done
             else st.nodes[id]!.get!.done
           | .global _ =>
             st.nodes[id]!.get!.done) := by
  unfold AllCommittedAfter
  refine forall_congr' fun id => ?_
  exact forall_honestNode_iff_get! st.nodes id (fun n => num ∈
    (match tr.base with
     | .local_ dest _ _ =>
       if id = dest then (nextNodeLocal pcall crypto codec st tr n).done
       else n.done
     | .global _ => n.done))

theorem nextBase_old (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private)
    (tr : Transition Private Nonce) :
    nextBase pcall crypto codec st tr = (match tr.base with
      | .global _ => st.extra
      | .local_ dest _ _ =>
        if ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) then
          st.extra
        else
          nextExtra pcall crypto codec st tr) := by
  unfold nextBase
  cases h : tr.base with
  | global g => rfl
  | local_ dest ctx l =>
    simp only [ifHonest_eq_ite_get!]
    by_cases hg : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · rw [ite_eq_left hg, ite_eq_right (not_not.2 hg)]
    · rw [ite_eq_right hg, ite_eq_left hg]

theorem doneInLog_iff (st : State Private) (id : NodeID) :
    DoneInLog st id ↔ (id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
        ∀ num, num ∈ st.nodes[id]!.get!.done →
          (st.extra.log num).isSome = true) :=
  forall_honestNode_iff_get! st.nodes id
    (fun n => ∀ num, num ∈ n.done → (st.extra.log num).isSome = true)

theorem flagsProposed_iff (st : State Private) : FlagsProposed st ↔
      ∀ (h : NodeID) (f : SeqNum × Nat × ViewValue),
        h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
          f ∈ st.nodes[h]!.get!.flags → f ∈ st.extra.props := by
  unfold FlagsProposed
  constructor
  · intro H h f ⟨a, b, c⟩; exact H h _ f (honestNode_iff_get!.2 ⟨a, b, rfl⟩) c
  · intro H h node f hn hf
    obtain ⟨a, b, e⟩ := honestNode_iff_get!.1 hn
    exact H h f ⟨a, b, e ▸ hf⟩

theorem flagsSent_iff (st : State Private) : FlagsSent st ↔
      ∀ (h : NodeID) (f : SeqNum × Nat × ViewValue),
        h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
            f ∈ st.nodes[h]!.get!.flags ∧
            LeaderHonest st f.2.1 ∧ ¬ LeaderRetired st f.1 f.2.1 →
          (st.extra.sent (f.1, f.2.1)).isSome = true ∧
            (st.extra.sent (f.1, f.2.1)).get! = f.2.2 := by
  unfold FlagsSent
  constructor
  · intro H h f ⟨a, b, c, d⟩; exact H h _ f (honestNode_iff_get!.2 ⟨a, b, rfl⟩)
        ⟨c, d⟩
  · intro H h node f hn ⟨hf, d⟩
    obtain ⟨a, b, e⟩ := honestNode_iff_get!.1 hn
    exact H h f ⟨a, b, e ▸ hf, d⟩

theorem flagsHeld_iff (st : State Private) : FlagsHeld st ↔
      ∀ (h : NodeID) (f : SeqNum × Nat × ViewValue),
        h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
            f ∈ st.nodes[h]!.get!.flags ∧ NoneRetired st f.1 →
          ∃ pf : ViewProof, (f.1, f.2.1, pf, f.2.2) ∈ st.extra.pfs := by
  unfold FlagsHeld
  constructor
  · intro H h f ⟨a, b, c, d⟩; exact H h _ f (honestNode_iff_get!.2 ⟨a, b, rfl⟩)
        ⟨c, d⟩
  · intro H h node f hn ⟨hf, d⟩
    obtain ⟨a, b, e⟩ := honestNode_iff_get!.1 hn
    exact H h f ⟨a, b, e ▸ hf, d⟩

theorem nowCommitOkAt_iff
    (codec : Codec.Bytes Message) (pcall : PrivateCall Private)
    (st : State Private) (id : NodeID) (evt : Event) (nowCommit : Option
        (SeqNum × ViewValue))
    (unseal_ : LogAPI.UnsealQ) (checkEpoch : LogAPI.CheckEpochQ)
    (merge : LogAPI.MergeQ) :
    NowCommitOkAt codec pcall st id evt nowCommit unseal_ checkEpoch merge ↔
      (let res := commitAt pcall st.extra.priv id evt unseal_ checkEpoch merge
       let retiredAt : Prop :=
         id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
         (match evt with
          | .message msg _ =>
            (pcall.slotx msg).isSome = true ∧
              (pcall.slotx msg).get! ∈ st.nodes[id]!.get!.retired
          | _ => False)
       (nowCommit.isSome = true →
         match evt with
         | .message msg _ => pcall.slotx msg = some nowCommit.get!.1
         | _ => False) ∧
       (¬ retiredAt → (nowCommit.isSome = true → res = nowCommit ∧
           match evt with
           | .message msg _ => (codec.dec msg).isSome = true
           | _ => False) ∧
         (nowCommit.isSome = true ∧ nowCommit.get!.2.isSome = true →
           nowCommit.get!.2.get! ∈ st.extra.vals) ∧
         (nowCommit.isSome = true →
           (st.extra.log nowCommit.get!.1).isSome = true ∧
           nowCommit.get!.2 = (st.extra.log nowCommit.get!.1).get!) ∧
         (id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
             res.isSome = true ∧ res.get!.1 ∉ st.nodes[id]!.get!.done →
           nowCommit.isSome = true))) := by
  unfold NowCommitOkAt
  dsimp only
  rw [exists_honestNode_iff_get! st.nodes id,
      forall_honestNode_iff_get! st.nodes id]
  simp only [and_imp]
  exact Iff.rfl

theorem checkCertSecure_iff (pcall : PrivateCall Private) (st : State Private)
    (checkCert : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue) :
    CheckCertSecure pcall st checkCert ↔
      ∀ (num : SeqNum) (e kind : Nat) (cert : ValueCertificate),
        (checkCert num e kind cert ()).isSome = true →
          let v := (checkCert num e kind cert ()).get!
          (kind = 1 → pcall.certified st.extra.priv num e = some v) ∧
          (v.isSome = true → v.get! ∈ st.extra.vals) ∧
          (∀ (h : NodeID) (y : ViewValue),
            h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
                (num, e, y) ∈ st.nodes[h]!.get!.flags →
              y = v) ∧
          (NoneRetired st num →
            ∃ pf : ViewProof, (num, e, pf, v) ∈ st.extra.pfs) ∧
          (num, e, v) ∈ st.extra.props := by
  unfold CheckCertSecure
  refine forall_congr' fun num => forall_congr' fun e =>
      forall_congr' fun kind =>
    forall_congr' fun cert => imp_congr_right fun _ => ?_
  dsimp only
  refine and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_left fun _ => ?_
  constructor
  · intro H h y ⟨a, b, c⟩; exact H h _ y (honestNode_iff_get!.2 ⟨a, b, rfl⟩) c
  · intro H h node y hn hf
    obtain ⟨a, b, e⟩ := honestNode_iff_get!.1 hn
    exact H h y ⟨a, b, e ▸ hf⟩

theorem flaggedAfter_spec (st : State Private)
    (tr : Transition Private Nonce) (num : SeqNum) (w : Nat) (x : ViewValue) :
    (flaggedAfter st tr num w x).length = st.nodes.length := by
  simp [flaggedAfter]

end AbstractLog
