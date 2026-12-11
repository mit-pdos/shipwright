import Lib4.Core.Guards
import Lib4.Core.Window.LeafLemmas
import Framework.Std.Lemmas

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace CoreWindow

theorem release_suspected (node : AbstractCore.Node)
    (keys : List CoreAPI.Key) :
    (AbstractCore.release node keys).suspected = node.suspected := by
  induction keys generalizing node with
  | nil => rw [AbstractCore.release]; simp
  | cons k ks ih =>
    rw [AbstractCore.release, dite_eq_right (by simp)]
    simp only [List.getElem_cons_zero, List.drop_one, List.tail_cons]
    rw [ih]
    unfold AbstractCore.releaseKey
    split <;> rfl

theorem mark_suspected (node : AbstractCore.Node)
    (marks : List (SeqNum × Option CoreAPI.Key)) :
    (AbstractCore.mark node marks).suspected = node.suspected := by
  induction marks generalizing node with
  | nil => rw [AbstractCore.mark]; simp
  | cons m ms ih =>
    obtain ⟨slot, okey⟩ := m
    rw [AbstractCore.mark, dite_eq_right (by simp)]
    simp only [List.getElem_cons_zero, List.drop_one, List.tail_cons]
    rw [ih]
    cases okey with
    | none => rfl
    | some k => dsimp only; split <;> rfl

theorem bad_release_sent (node : AbstractCore.Node)
    (keys : List CoreAPI.Key) :
    (AbstractCore.release node keys).sent = node.sent := by
  induction keys generalizing node with
  | nil => rw [AbstractCore.release]; simp
  | cons k ks ih =>
    rw [AbstractCore.release, dite_eq_right (by simp)]
    simp only [List.getElem_cons_zero, List.drop_one, List.tail_cons]
    rw [ih]
    unfold AbstractCore.releaseKey
    split <;> rfl

theorem bad_mark_sent (node : AbstractCore.Node)
    (marks : List (SeqNum × Option CoreAPI.Key)) :
    (AbstractCore.mark node marks).sent = node.sent := by
  induction marks generalizing node with
  | nil => rw [AbstractCore.mark]; simp
  | cons m ms ih =>
    obtain ⟨slot, okey⟩ := m
    rw [AbstractCore.mark, dite_eq_right (by simp)]
    simp only [List.getElem_cons_zero, List.drop_one, List.tail_cons]
    rw [ih]
    cases okey with
    | none => rfl
    | some k => dsimp only; split <;> rfl

theorem bad_adopt_keeps (node : AbstractCore.Node)
    (cert : Option (Nat × ViewProof)) (now : Time) :
    (AbstractCore.adopt node cert now).suspected = node.suspected ∧
    (AbstractCore.adopt node cert now).sent = node.sent := by
  unfold AbstractCore.adopt
  split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem bad_store_keeps (node : AbstractCore.Node) (f : Option
        (SeqNum × Nat × ValueCertificate)) :
    (AbstractCore.store node f).suspected = node.suspected ∧
    (AbstractCore.store node f).sent = node.sent ∧
    (AbstractCore.store node f).epoch = node.epoch := by
  unfold AbstractCore.store
  split
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem bad_unflight_keeps (node : AbstractCore.Node)
    (slot : SeqNum) (okey : List CoreAPI.Key) :
    (AbstractCore.unflight node slot okey).suspected = node.suspected ∧
    (AbstractCore.unflight node slot okey).sent = node.sent ∧
    (AbstractCore.unflight node slot okey).epoch = node.epoch :=
  ⟨rfl, rfl, rfl⟩

theorem bad_track_keeps (node : AbstractCore.Node)
    (entered : Option (SeqNum × Nat)) (voting : Option Nat) :
    (AbstractCore.track node entered voting).suspected = node.suspected ∧
    (AbstractCore.track node entered voting).sent = node.sent ∧
    (AbstractCore.track node entered voting).epoch = node.epoch := by
  unfold AbstractCore.track
  cases entered <;> cases voting <;> dsimp only <;> (try split_ifs) <;>
      exact ⟨rfl, rfl, rfl⟩

theorem bad_admit_keeps
    (params : AbstractCore.Parameters) (node : AbstractCore.Node)
    (size : NodeID) (expected : CoreAPI.ExpectedQ)
    (wellformed : Runtime.Message → Bool)
    (oc : Option CoreAPI.Candidate) (now : Time) :
    let n' := AbstractCore.admit_ params node size expected
      wellformed oc now
    n'.suspected = node.suspected ∧ n'.sent = node.sent ∧
      n'.epoch = node.epoch := by
  unfold AbstractCore.admit_
  split
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem bad_learn_keeps {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (node : AbstractCore.Node)
    (mtr : AbstractCore.Transition P2 Nonce) (evt : Event) (now : Time) :
    (AbstractCore.learn pcall node mtr evt now).suspected =
      node.suspected ∧
    (AbstractCore.learn pcall node mtr evt now).sent = node.sent := by
  unfold AbstractCore.learn
  split
  · split
    · exact bad_adopt_keeps _ _ _
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem bad_keepAnswer_keeps {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (node : AbstractCore.Node) (size : NodeID)
    (mtr : AbstractCore.Transition P2 Nonce) (evt : Event) :
    (AbstractCore.keepAnswer pcall node size mtr evt).suspected =
      node.suspected ∧
    (AbstractCore.keepAnswer pcall node size mtr evt).sent = node.sent ∧
    (AbstractCore.keepAnswer pcall node size mtr evt).epoch =
      node.epoch := by
  unfold AbstractCore.keepAnswer
  split
  · cases evt with
    | message msg sigs =>
      dsimp only
      cases pcall.fetch msg with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some fv => dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
    | _ => exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem bad_count_keeps {P2 : Type} (pcall : AbstractCore.PrivateCall P2)
    (priv : P2) (params : AbstractCore.Parameters) (size : NodeID)
    (node : AbstractCore.Node) (evt : Event) :
    (AbstractCore.count pcall priv params size node evt).suspected =
      node.suspected ∧
    (AbstractCore.count pcall priv params size node evt).sent =
      node.sent ∧
    (AbstractCore.count pcall priv params size node evt).epoch =
      node.epoch := by
  unfold AbstractCore.count
  dsimp only
  cases AbstractCore.countedVote pcall priv params size node evt <;>
      exact ⟨rfl, rfl, rfl⟩

theorem bad_snapshot_keeps {P2 Nonce : Type}
    (params : AbstractCore.Parameters)
    (size : NodeID) (before : ExecutionLedger.Ledger)
    (node : AbstractCore.Node)
    (mtr : AbstractCore.Transition P2 Nonce) :
    (AbstractCore.snapshot params size before node mtr).suspected =
      node.suspected ∧
    (AbstractCore.snapshot params size before node mtr).sent =
      node.sent ∧
    (AbstractCore.snapshot params size before node mtr).epoch =
      node.epoch := by
  unfold AbstractCore.snapshot
  split
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem bad_stabilize_keeps {P2 : Type}
    (pcall : AbstractCore.PrivateCall P2) (priv : P2)
    (node : AbstractCore.Node) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message)) :
    (AbstractCore.stabilize pcall priv node stable).suspected =
      node.suspected ∧
    (AbstractCore.stabilize pcall priv node stable).sent =
      node.sent := by
  unfold AbstractCore.stabilize
  split
  · split
    · exact ⟨release_suspected _ _, bad_release_sent _ _⟩
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem bad_non_timeout_keeps {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => True) :
    (AbstractCore.nextNodeLocal pcall crypto codec mst mtr
      node).suspected = node.suspected ∧
    (AbstractCore.nextNodeLocal pcall crypto codec mst mtr node).sent =
        node.sent := by
  unfold AbstractCore.nextNodeLocal
  split
  next dest ctx l heq =>
    rw [heq] at h1
    cases l with
    | timeout t => simp at h1
    | interrupt =>
      dsimp only
      generalize ctx.decided = d
      simp only [bad_stabilize_keeps, bad_snapshot_keeps]
      cases d <;> simp only [bad_admit_keeps, AbstractCore.raise_suspected,
            AbstractCore.raise_sent, bad_track_keeps,
            mark_suspected, bad_mark_sent, bad_unflight_keeps,
          release_suspected, bad_release_sent, bad_store_keeps,
            bad_adopt_keeps, and_self]
    | message msg sigs =>
      dsimp only
      generalize ctx.decided = d
      simp only [bad_stabilize_keeps, bad_snapshot_keeps]
      cases d <;>
        simp only [bad_count_keeps, bad_keepAnswer_keeps, bad_learn_keeps,
            bad_admit_keeps, AbstractCore.raise_suspected, AbstractCore.raise_sent,
            bad_track_keeps, mark_suspected,
          bad_mark_sent, bad_unflight_keeps, release_suspected,
            bad_release_sent, bad_store_keeps,
          bad_adopt_keeps, and_self]
  · exact ⟨rfl, rfl⟩

export LeafStep (dueBoundOf)

variable {P2 Nonce : Type}

def dueBoundC (mst : AbstractCore.State P2) (h : NodeID) : Nat :=
  dueBoundOf mst.extra.clocks h mst.nodes[h]!.get!.sent
    mst.extra.params.duration mst.delay

def HbArmedC (mst : AbstractCore.State P2) (h : NodeID) : Prop :=
  ∃ b : SeqNum, Dafny.IMap.Mem mst.extra.fetchreach (h, h, b)

noncomputable def hbDlC (mst : AbstractCore.State P2) (h : NodeID) : Nat :=
  if hx : ∃ d : Nat, ∃ b : SeqNum,
      Dafny.IMap.Mem mst.extra.fetchreach (h, h, b) ∧
      (mst.extra.fetchreach (h, h, b)).get! = d then
    Nat.find hx
  else 0

noncomputable def hbNextC (mst : AbstractCore.State P2) (h : NodeID) : Nat :=
  if HbArmedC mst h then hbDlC mst h + 1
  else dueBoundC mst h + mst.delay + 2

theorem hb_kept_core (prev n : Option Nat) (c : Prop)
    [Decidable c] (t : Nat)
    (hn : n = if c then some (CoreAPI.rearm prev t) else prev) :
    (prev.isSome = true → n.isSome = true ∧ n.get! ≤ prev.get!) ∧
    (n.isSome = true ∧ ¬ prev.isSome = true → n.get! = t) ∧
    (c → n.isSome = true ∧ n.get! ≤ t) := by
  subst hn
  unfold CoreAPI.rearm
  cases prev with
  | none => by_cases hc : c <;> simp [hc]
  | some v =>
    by_cases hc : c
    · by_cases hv : v < t
      · simp [hc, hv]; omega
      · simp [hc, hv]; omega
    · simp [hc]

theorem hb_of_pred_get {K V : Type} [Inhabited V]
    (f : K → Option V) (k : K) :
    Dafny.IMap.ofPred (fun k => (f k).isSome = true) (fun k => (f k).get!) k =
      f k := by
  simp only [Dafny.IMap.ofPred]; cases f k <;> rfl

theorem hb_fetch_kept
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (k : NodeID × NodeID × SeqNum)
    (h2 : k.2.1 < mst.nodes.length ∧ mst.nodes[k.2.1]!.isSome = true)
    (h3 : ¬ (match mtr.base, EnumeratedNetwork.transitionEvent crypto mtr.base with
      | .local_ dest _ _, .message msg _ => dest = k.2.1 ∧
          pcall.fetch msg = some (k.1, k.2.2)
      | _, _ => False)) :
    let m := mst.extra.fetchreach
    let m' := AbstractCore.nextFetchreach pcall crypto codec mst mtr
    (Dafny.IMap.Mem m k → Dafny.IMap.Mem m' k ∧ (m' k).get! ≤ (m k).get!) ∧
    (Dafny.IMap.Mem m' k ∧ ¬ Dafny.IMap.Mem m k →
        (m' k).get! = mst.time + mst.delay) ∧
    (mst.stable = true ∧ AbstractCore.SendsFetch pcall crypto mst mtr k →
        Dafny.IMap.Mem m' k ∧ (m' k).get! ≤ mst.time + mst.delay) := by
  intro m m'
  apply hb_kept_core
  simp only [m', m, AbstractCore.nextFetchreach, hb_of_pred_get]
  simp only [AbstractCore.fetchreachAt, honestNode_iff_guard, h2,
      Dafny.IMap.dite_mem_get, not_true_eq_false, and_self, ↓reduceIte]
  apply ite_eq_right_iff.mpr
  intro hx; exfalso; apply h3
  revert hx
  generalize EnumeratedNetwork.transitionEvent crypto mtr.base = e
  cases mtr.base <;> cases e <;> simp_all

theorem hbDlC_spec (mst : AbstractCore.State P2) (h : NodeID)
    (ha : HbArmedC mst h) :
    (∃ b : SeqNum, Dafny.IMap.Mem mst.extra.fetchreach (h, h, b) ∧
      (mst.extra.fetchreach (h, h, b)).get! = hbDlC mst h) ∧
    (∀ b : SeqNum, Dafny.IMap.Mem mst.extra.fetchreach (h, h, b) →
      hbDlC mst h ≤ (mst.extra.fetchreach (h, h, b)).get!) := by
  obtain ⟨b0, hb0⟩ := ha
  have hx : ∃ d : Nat, ∃ b : SeqNum,
      Dafny.IMap.Mem mst.extra.fetchreach (h, h, b) ∧
      (mst.extra.fetchreach (h, h, b)).get! = d := ⟨_, b0, hb0, rfl⟩
  have he : hbDlC mst h = Nat.find hx := by unfold hbDlC; rw [dite_eq_left hx]
  rw [he]
  exact ⟨Nat.find_spec hx, fun b hb => Nat.find_min' hx ⟨b, hb, rfl⟩⟩

theorem hbC_kept (mst mst' : AbstractCore.State P2) (h : NodeID)
    (hk : ∀ b : SeqNum, Dafny.IMap.Mem mst.extra.fetchreach (h, h, b) →
      Dafny.IMap.Mem mst'.extra.fetchreach (h, h, b) ∧
      (mst'.extra.fetchreach (h, h, b)).get! ≤
        (mst.extra.fetchreach (h, h, b)).get!)
    (ha : HbArmedC mst h) : HbArmedC mst' h ∧ hbDlC mst' h ≤ hbDlC mst h := by
  obtain ⟨⟨b, hm, hv⟩, -⟩ := hbDlC_spec mst h ha
  obtain ⟨hm', hle⟩ := hk b hm
  have ha' : HbArmedC mst' h := ⟨b, hm'⟩
  refine ⟨ha', ?_⟩
  have h1 := (hbDlC_spec mst' h ha').2 b hm'
  exact le_trans h1 (le_trans hle (le_of_eq hv))

theorem hb_due_timeout (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2) (mtr : AbstractCore.Transition P2 Nonce)
    (h : NodeID) (c : CoreAPI.Context) (lt : Time)
    (hb : mtr.base = .local_ h c (.timeout lt))
    (hcl : AbstractCore.Clocked mst.nodes[h]!.get!)
    (hnd : ¬ AbstractCore.TicksDue mst mtr mst.nodes[h]!.get!) :
    (AbstractCore.nextNodeLocal pcall crypto codec mst mtr mst.nodes[h]!.get!).sent =
      mst.nodes[h]!.get!.sent ∧
    dueBoundOf (AbstractCore.nextClocks mst mtr) h mst.nodes[h]!.get!.sent
        mst.extra.params.duration mst.delay ≤
      dueBoundOf mst.extra.clocks h mst.nodes[h]!.get!.sent
        mst.extra.params.duration mst.delay := by
  unfold AbstractCore.TicksDue at hnd
  rw [hb] at hnd
  dsimp only at hnd
  by_cases hlt : lt ≤ mst.time
  · have hT : ¬ (mst.nodes[h]!.get!.sent + mst.extra.params.duration <
        (if lt > mst.nodes[h]!.get!.time then lt else mst.nodes[h]!.get!.time)) :=
      fun hc => hnd ⟨Or.inl hcl, hlt, hc⟩
    constructor
    · unfold AbstractCore.nextNodeLocal
      rw [hb]
      dsimp only
      by_cases hc : ¬ (AbstractCore.Clocked mst.nodes[h]!.get! ∨
          (c.behind = true ∧ mst.nodes[h]!.get! ≠ AbstractCore.initNode)) ∨
          lt > mst.time
      · rw [ite_eq_left hc]
      · rw [ite_eq_right hc]
        simp only [hT, decide_false, Bool.false_eq_true, ↓reduceIte]
    · unfold AbstractCore.nextClocks
      rw [hb]
      dsimp only
      split_ifs with hc
      · have hle : lt ≤ mst.nodes[h]!.get!.sent + mst.extra.params.duration := by
          refine Nat.not_lt.mp fun h' => hT ?_
          split_ifs <;> (unfold Time at *; omega)
        have hg : (mst.extra.clocks.insert h lt).get! h = lt := by
          unfold Dafny.Map.get!; rw [Dafny.Map.get?_insert]; rfl
        unfold dueBoundOf
        simp only [Dafny.Map.mem_insert, true_or, ↓reduceIte, hg, gt_iff_lt,
          Nat.not_lt.mpr hle]
        split_ifs <;> (unfold Time at *; omega)
      · exact le_refl _
  · constructor
    · unfold AbstractCore.nextNodeLocal
      rw [hb]
      dsimp only
      rw [ite_eq_left (Or.inr (Nat.lt_of_not_le hlt))]
    · unfold AbstractCore.nextClocks
      rw [hb]
      dsimp only
      rw [ite_eq_right (fun hc => hlt hc.1)]

theorem dueBoundOf_in (clocks : Dafny.Map NodeID Time) (h : NodeID)
    (sent duration delay time : Time)
    (hc : h ∈ clocks) (hcf : time ≤ clocks.get! h + delay + 1)
    (hcl : clocks.get! h ≤ time) (hs : sent ≤ time) :
    time ≤ dueBoundOf clocks h sent duration delay + 1 ∧
    dueBoundOf clocks h sent duration delay ≤ time + duration + delay := by
  simp only [dueBoundOf, hc, ↓reduceIte]
  unfold Time at *
  split_ifs <;> omega

theorem hbNextC_in (mst : AbstractCore.State P2) (h : NodeID)
    (hc : h ∈ mst.extra.clocks)
    (hcf : mst.time ≤ mst.extra.clocks.get! h + mst.delay + 1)
    (hcl : mst.extra.clocks.get! h ≤ mst.time)
    (hs : mst.nodes[h]!.get!.sent ≤ mst.time)
    (hfr : ∀ b, Dafny.IMap.Mem mst.extra.fetchreach (h, h, b) →
      (mst.extra.fetchreach (h, h, b)).get! ≤ mst.time + mst.delay) :
    mst.time ≤ (if hbNextC mst h > mst.time then hbNextC mst h else mst.time) ∧
    (if hbNextC mst h > mst.time then hbNextC mst h else mst.time) ≤
      mst.time + (mst.extra.params.duration + 2 * mst.delay + 3) := by
  have hd := dueBoundOf_in mst.extra.clocks h mst.nodes[h]!.get!.sent
    mst.extra.params.duration mst.delay mst.time hc hcf hcl hs
  unfold hbNextC
  by_cases ha : HbArmedC mst h
  · obtain ⟨⟨b, hm, hv⟩, -⟩ := hbDlC_spec mst h ha
    have hr := hfr b hm
    rw [hv] at hr
    simp only [ha, ↓reduceIte]
    unfold Time at *
    split_ifs <;> omega
  · simp only [ha, ↓reduceIte, dueBoundC]
    unfold Time at *
    split_ifs <;> omega

theorem hb_core_step_at (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2) (mtr : AbstractCore.Transition P2 Nonce)
    (h : NodeID) (c : CoreAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : mtr.base = .local_ h c l)
    (hh : h < mst.nodes.length ∧ mst.nodes[h]!.isSome = true)
    (hst : mst.stable = true)
    (hheld : mst.nodes[h]!.get!.held.size > 0)
    (hnd : ∀ b : SeqNum, ¬ (match mtr.base,
        EnumeratedNetwork.transitionEvent crypto mtr.base with
      | .local_ dest _ _, .message msg _ => dest = h ∧
          pcall.fetch msg = some (h, b)
      | _, _ => False)) :
    let m' := AbstractCore.nextFetchreach pcall crypto codec mst mtr
    (∀ b : SeqNum, Dafny.IMap.Mem mst.extra.fetchreach (h, h, b) →
      Dafny.IMap.Mem m' (h, h, b) ∧
      (m' (h, h, b)).get! ≤ (mst.extra.fetchreach (h, h, b)).get!) ∧
    (¬ (∃ b : SeqNum, Dafny.IMap.Mem m' (h, h, b)) →
      dueBoundOf (AbstractCore.nextClocks mst mtr) h
          (AbstractCore.nextNodeLocal pcall crypto codec mst mtr
            mst.nodes[h]!.get!).sent mst.extra.params.duration mst.delay ≤
        dueBoundC mst h) := by
  intro m'
  have hK := fun b => hb_fetch_kept pcall crypto codec mst mtr (h, h, b) hh (hnd b)
  refine ⟨fun b hm => (hK b).1 hm, fun hn => ?_⟩
  have hclk : AbstractCore.Clocked mst.nodes[h]!.get! := Or.inl hheld
  unfold dueBoundC
  cases l with
  | timeout lt =>
    by_cases htd : AbstractCore.TicksDue mst mtr mst.nodes[h]!.get!
    · exfalso
      apply hn
      have hsf : AbstractCore.SendsFetch pcall crypto mst mtr (h, h, c.base) := by
        unfold AbstractCore.SendsFetch
        rw [hb]
        exact ⟨rfl, rfl, Or.inl ⟨htd, Or.inr hheld⟩⟩
      exact ⟨_, ((hK _).2.2 ⟨hst, hsf⟩).1⟩
    · obtain ⟨hs, hle⟩ := hb_due_timeout pcall crypto codec mst mtr h c lt hb hclk htd
      rw [hs]
      exact hle
  | interrupt =>
    rw [(bad_non_timeout_keeps pcall crypto codec mst mtr _
      (by rw [hb]; simp)).2]
    unfold AbstractCore.nextClocks; rw [hb]
  | message a b' msg e =>
    rw [(bad_non_timeout_keeps pcall crypto codec mst mtr _
      (by rw [hb]; simp)).2]
    unfold AbstractCore.nextClocks; rw [hb]

end CoreWindow
