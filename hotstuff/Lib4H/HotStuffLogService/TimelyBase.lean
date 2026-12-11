import Lib4H.HotStuffLogService.FailureBound
import Lib4H.HotStuffLogService.ViewsHyps
import Lib4H.HotStuffLogService.LiveCtxCore

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace TimelyBase

open LiveRef LiveGlue LiveViews LiveTaskLS PhaseCover CoverFacts MeasureV3 InvarChain
open PhaseGhost EntryLearned CoverFacts4 EntryLearned2 EntryArms EntryArms2
open FailureBound PhaseViews ViewsHyps

noncomputable def cnt (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | W + 1 => cnt P W + (if P W then 1 else 0)

theorem cnt_le (P : Nat → Prop) (W : Nat) : cnt P W ≤ W := by
  induction W with
  | zero => exact Nat.le_refl _
  | succ W ih => simp only [cnt]; split <;> omega

theorem cnt_mono (P : Nat → Prop) {W W' : Nat} (h : W ≤ W') : cnt P W ≤ cnt P W' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [cnt]; omega

theorem cnt_mono_pred {P Q : Nat → Prop} (W : Nat) (h : ∀ u, u < W → P u → Q u) :
    cnt P W ≤ cnt Q W := by
  induction W with
  | zero => exact Nat.le_refl _
  | succ W ih =>
    simp only [cnt]
    have ih' := ih (fun u hu hp => h u (Nat.lt_succ_of_lt hu) hp)
    by_cases hp : P W
    · have hq := h W (Nat.lt_succ_self W) hp
      simp only [hp, hq, if_true]; omega
    · simp only [hp, if_false]; omega

theorem cnt_hit (P : Nat → Prop) (W : Nat) (h : P W) : cnt P W + 1 = cnt P (W + 1) := by
  simp [cnt, h]

theorem cnt_add (P : Nat → Prop) (a k : Nat) :
    cnt P (a + k) = cnt P a + cnt (fun i => P (a + i)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [cnt]
    rw [ih]; omega

theorem cnt_compl (P : Nat → Prop) (k : Nat) : cnt P k + cnt (fun i => ¬ P i) k = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [cnt]
    by_cases hp : P k <;> simp only [hp, if_true, if_false, not_true, not_false_eq_true] <;> omega

theorem cnt_pos (P : Nat → Prop) (m : Nat) (h : ∃ i, i < m ∧ P i) : 1 ≤ cnt P m := by
  induction m with
  | zero => obtain ⟨i, hi, -⟩ := h; omega
  | succ m ih =>
    simp only [cnt]
    by_cases hp : P m
    · simp only [hp, if_true]; omega
    · obtain ⟨i, hi, hpi⟩ := h
      have hne : i ≠ m := fun e => hp (e ▸ hpi)
      have := ih ⟨i, by omega, hpi⟩
      omega

theorem cnt_window (H : Nat → Prop) (n b : Nat)
    (hw : ∀ a, b ≤ a → ∃ u, a ≤ u ∧ u < a + n ∧ H u) (k : Nat) :
    k ≤ cnt (fun i => H (b + i)) (n * k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Nat.mul_succ, cnt_add]
    obtain ⟨u, h1, h2, hu⟩ := hw (b + n * k) (Nat.le_add_right _ _)
    have := cnt_pos (fun i => H (b + (n * k + i))) n
      ⟨u - (b + n * k), by omega, by
        show H (b + (n * k + (u - (b + n * k))))
        have e : b + (n * k + (u - (b + n * k))) = u := by omega
        rw [e]; exact hu⟩
    omega

theorem sub_ge_cnt (Hit H : Nat → Prop) (b cv ce : Nat) (hb : b ≤ cv)
    (hce : ce ≤ cnt Hit cv) (hno : ∀ u, b ≤ u → Hit u → ¬ H u) :
    cnt (fun i => H (b + i)) (cv - b) ≤ cv - ce := by
  have e : cv = b + (cv - b) := by omega
  have h1 : cnt Hit cv = cnt Hit b + cnt (fun i => Hit (b + i)) (cv - b) := by
    rw [← cnt_add, ← e]
  have h2 : cnt (fun i => Hit (b + i)) (cv - b) ≤ cnt (fun i => ¬ H (b + i)) (cv - b) :=
    cnt_mono_pred _ (fun u _ hh => hno (b + u) (Nat.le_add_right b u) hh)
  have h3 := cnt_compl (fun i => H (b + i)) (cv - b)
  have h4 := cnt_le Hit b
  omega

theorem duration_ge (d0 : Time) (n : NodeID) (F : Nat) :
    F ≤ ProtocolDefinitions.duration d0 n F := by
  induction F with
  | zero => exact Nat.zero_le _
  | succ F ih => rw [ProtocolDefinitions.duration_succ]; omega

variable {M CS P1 P2 Nonce : Type}

def nN (st : State P1 P2) : Nat := (chainSt st).nodes.length

def DelayAt (st : State P1 P2) (F : Nat) : Prop :=
  AbstractChain.DelayOk (chainSt st).delay
    (ProtocolDefinitions.duration (chainSt st).extra.params.duration0 (nN st) F)

theorem delayAt_exists (st : State P1 P2) : ∃ F, DelayAt st F := by
  refine ⟨AbstractChain.delayLowerBound (chainSt st).delay + 1, ?_⟩
  unfold DelayAt AbstractChain.DelayOk
  have := duration_ge (chainSt st).extra.params.duration0 (nN st)
    (AbstractChain.delayLowerBound (chainSt st).delay + 1)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) this

noncomputable def Fstar (st : State P1 P2) : Nat := Nat.find (delayAt_exists st)

noncomputable def J (st : State P1 P2) : Nat := nN st * (Fstar st + 1) + 1

noncomputable def wJ (st : State P1 P2) : View := baseC st + J st

theorem delayOk_of_failures (st : State P1 P2) {F : Nat} (h : Fstar st ≤ F) :
    DelayAt st F := by
  have hs : DelayAt st (Fstar st) := Nat.find_spec (delayAt_exists st)
  unfold DelayAt AbstractChain.DelayOk at *
  exact Nat.lt_of_lt_of_le hs (ProtocolDefinitions.duration_grows _ _ _ _ h)

def CommitEntriesHit (st : State P1 P2) : Prop :=
  ∀ id node, HonestNode st.nodes id node →
    node.first.second.commitEntries ≤ cnt (CommitHit st) node.first.second.curView

theorem commitEntriesHit_init {pcall0 : PrePrivateCall M CS CL P1 P2}
    {st : State P1 P2} (hi : ChildInit pcall0 st) : CommitEntriesHit st := by
  intro id node hn
  rw [(node_init hi hn).2.1]
  simp [AbstractChainState.initNode]

def HonestLed (st : State P1 P2) (u : View) : Prop :=
  ∃ node, HonestNode st.nodes
    (ProtocolDefinitions.leader (chainSt st).extra.params.leader0 (nN st) u) node

def HitHonestSend (st : State P1 P2) : Prop :=
  ∀ u, CommitHit st u → HonestLed st u → AbstractChain.HonestSend (Ex st) u

theorem hit_not_honestLed {st : State P1 P2} (hf : CommitsFinite st)
    (hS : HitHonestSend st) : ∀ u, baseC st ≤ u → CommitHit st u → ¬ HonestLed st u :=
  fun u hu hh hl => baseOf_spec hf u hu ⟨hS u hh hl, hh⟩

def HonestWindow (st : State P1 P2) : Prop :=
  ∀ a, 1 ≤ a → ∃ u, a ≤ u ∧ u < a + nN st ∧ HonestLed st u

theorem leader_closed_succ (l0 n : Nat) (hn : 0 < n) :
    ∀ v, ProtocolDefinitions.leader l0 n (v + 1) = ((if l0 + 1 ≥ n then 0 else l0 + 1) + v) % n := by
  intro v
  induction v with
  | zero =>
    rw [ProtocolDefinitions.leader_succ,
      show ProtocolDefinitions.leader l0 n 0 = l0 by simp [ProtocolDefinitions.leader]]
    split
    · simp [Nat.zero_mod]
    · rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  | succ v ih =>
    rw [ProtocolDefinitions.leader_succ, ih, show (if l0 + 1 ≥ n then 0 else l0 + 1) + (v + 1) =
      ((if l0 + 1 ≥ n then 0 else l0 + 1) + v) + 1 by omega, ← Nat.mod_add_mod _ n 1]
    generalize (if l0 + 1 ≥ n then 0 else l0 + 1) + v = y
    have hx := Nat.mod_lt y hn
    generalize y % n = x at hx ⊢
    split
    · rw [show x + 1 = n by omega, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega)]

theorem leader_hits (l0 n i a : Nat) (hi : i < n) (ha : 1 ≤ a) :
    ∃ u, a ≤ u ∧ u < a + n ∧ ProtocolDefinitions.leader l0 n u = i := by
  have hpos : 0 < n := by omega
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have hc := leader_closed_succ l0 n hpos
  generalize (if l0 + 1 ≥ n then 0 else l0 + 1) = s at hc
  have hL := Nat.mod_lt (s + a') hpos
  have hd := Nat.mod_lt (i + n - (s + a') % n) hpos
  refine ⟨a' + (i + n - (s + a') % n) % n + 1, by omega, by omega, ?_⟩
  rw [hc, ← Nat.add_assoc, ← Nat.mod_add_mod (s + a') n, Nat.add_mod_mod]
  have e : (s + a') % n + (i + n - (s + a') % n) = i + n := by omega
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem honestWindow_of {st : State P1 P2}
    (hh : ∃ i node, i < nN st ∧ HonestNode st.nodes i node) : HonestWindow st := by
  intro a ha
  obtain ⟨i, node, hi, hn⟩ := hh
  obtain ⟨u, h1, h2, hl⟩ := leader_hits (chainSt st).extra.params.leader0 (nN st) i a hi ha
  exact ⟨u, h1, h2, node, by rw [hl]; exact hn⟩

theorem failures_ge_honestLed {st : State P1 P2} (hB : CommitEntriesHit st)
    (hf : CommitsFinite st) (hS : HitHonestSend st) {id : NodeID} {n : Node}
    (hn : HonestNode st.nodes id n) (hcv : baseC st ≤ n.first.second.curView) :
    cnt (fun i => HonestLed st (baseC st + i)) (n.first.second.curView - baseC st) ≤
      n.first.second.curView - n.first.second.commitEntries :=
  sub_ge_cnt _ _ _ _ _ hcv (hB id n hn) (hit_not_honestLed hf hS)

theorem honestLed_count {st : State P1 P2} (hW : HonestWindow st) {b : Nat} (hb : 1 ≤ b)
    (k : Nat) : k ≤ cnt (fun i => HonestLed st (b + i)) (nN st * k) :=
  cnt_window _ _ b (fun a ha => hW a (Nat.le_trans hb ha)) k

theorem fstar_lt_failures {st : State P1 P2} (hB : CommitEntriesHit st)
    (hf : CommitsFinite st) (hS : HitHonestSend st) (hW : HonestWindow st)
    {id : NodeID} {n : Node} (hn : HonestNode st.nodes id n)
    (hcv : wJ st ≤ n.first.second.curView) :
    Fstar st < n.first.second.curView - n.first.second.commitEntries := by
  unfold wJ J at hcv
  unfold View at *
  have h1 := failures_ge_honestLed hB hf hS hn (Nat.le_trans (Nat.le_add_right _ _) hcv)
  have h2 := honestLed_count hW (Nat.le_add_left 1 (baseC st)) (Fstar st + 1)
  have h3 := cnt_mono (fun i => HonestLed st (baseC st + i))
    (show 1 + nN st * (Fstar st + 1) ≤ n.first.second.curView - baseC st by omega)
  rw [cnt_add] at h3
  simp only [Nat.add_assoc] at h2
  omega

def EntryBelowCur (st : State P1 P2) : Prop :=
  ∀ id (node : Node) u, HonestNode st.nodes id node →
    ((node.first.first.views u).entry).isSome = true → u ≤ node.first.second.curView

theorem timelyAt_of (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hB : CommitEntriesHit st) (hf : CommitsFinite st) (hS : HitHonestSend st)
    (hW : HonestWindow st) (hE : EntryBelowCur st) {w : View} (hw : wJ st ≤ w) :
    AbstractChain.TimelyAt w (chainSt st) (JoinStep.chainTr wf crypto codec st tr qy) := by
  unfold AbstractChain.TimelyAt
  cases hb : (JoinStep.chainTr wf crypto codec st tr qy).base with
  | global _ => trivial
  | local_ d c l =>
    intro node hn hor
    obtain ⟨N, hN, hNe, hfail, hcur, -⟩ :=
      LiveCtxCore.ctx_reads wf pcall0 crypto codec st tr qy hq hb hn
    have hcv : w ≤ N.first.second.curView := by
      rcases hor with h | ⟨u, hu, he⟩
      · rw [hcur] at h; exact h
      · rw [← hNe] at he; exact Nat.le_trans hu (hE d N u hN he)
    rw [hfail]
    exact delayOk_of_failures st
      (Nat.le_of_lt (fstar_lt_failures hB hf hS hW hN (Nat.le_trans hw hcv)))

end TimelyBase

end HotStuffLogServiceRestriction
