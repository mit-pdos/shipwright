import Lib4.ReplicationService.LiveInv

open Runtime (NodeID Event)
open ProtocolDefinitions (SeqNum ViewValue Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ReplicationServiceRestriction

def eAt {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result)
    (src h : NodeID) : Nat :=
  (lsN st h).frontier src

noncomputable def honestSet {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result) : Finset Nat :=
  (Finset.range (rDir st).size).filter (fun h => ((sSt st).nodes[h]!).isSome = true)

def sumOver (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => f x + sumOver f xs

theorem sumOver_le (f g : Nat → Nat) (l : List Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    sumOver f l ≤ sumOver g l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [sumOver]
    have := h x List.mem_cons_self
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sumOver_eq (f g : Nat → Nat) (l : List Nat) (h : ∀ x ∈ l, f x ≤ g x)
    (he : sumOver f l = sumOver g l) : ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => intro x hx; cases hx
  | cons x xs ih =>
    simp only [sumOver] at he
    have h1 := h x List.mem_cons_self
    have h2 := sumOver_le f g xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · omega
    · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) (by omega) y hy

theorem sumOver_zero (f : Nat → Nat) (l : List Nat) (he : sumOver f l = 0) :
    ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [sumOver] at he
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact ih (by omega) x hx

noncomputable def aSum {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result) (src : NodeID)
    (c : Nat) : Nat :=
  sumOver (fun h => if ((sSt st).nodes[h]!).isSome = true then c + 1 - eAt st src h else 0)
    (List.range (rDir st).size)

noncomputable def tFront {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result) (src : NodeID)
    (c : Nat) : Nat :=
  min (c + 1) ((honestSet st).sup (eAt st src))

noncomputable def lagSet {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result) (src : NodeID)
    (c : Nat) : Finset Nat :=
  (honestSet st).filter (fun h => eAt st src h < tFront st src c)

theorem mem_honestSet {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result) (h : Nat) :
    h ∈ honestSet st ↔ SHonest st h := by
  simp [honestSet, SHonest]

theorem aSum_eq {P1 P3 P5 Machine Result : Type} (st st' : State P1 P3 P5 Machine Result) (src : NodeID) (c : Nat)
    (hlen : (rDir st').size = (rDir st).size)
    (hsome : ∀ i : Nat, ((sSt st').nodes[i]!).isSome = ((sSt st).nodes[i]!).isSome)
    (hmono : ∀ h ∈ honestSet st, eAt st src h ≤ eAt st' src h) :
    aSum st' src c ≤ aSum st src c ∧
    (aSum st' src c = aSum st src c → ∀ h ∈ honestSet st, eAt st src h ≤ c →
      eAt st' src h = eAt st src h) := by
  unfold aSum
  rw [hlen]
  have hle : ∀ h ∈ List.range (rDir st).size,
      (if ((sSt st').nodes[h]!).isSome = true then c + 1 - eAt st' src h else 0) ≤
      (if ((sSt st).nodes[h]!).isSome = true then c + 1 - eAt st src h else 0) := by
    intro h hh
    have hh' := List.mem_range.1 hh
    rw [hsome h]
    split_ifs with hs
    · have := hmono h ((mem_honestSet st h).2 ⟨hh', hs⟩); omega
    · exact Nat.le_refl _
  refine ⟨sumOver_le _ _ _ hle, fun he h hh hc => ?_⟩
  have hh' := (mem_honestSet st h).1 hh
  have := sumOver_eq _ _ _ hle he h (List.mem_range.2 hh'.1)
  rw [hsome h] at this
  simp only [hh'.2, ↓reduceIte] at this
  have := hmono h hh
  omega

theorem tFront_lag_same {P1 P3 P5 Machine Result : Type} (st st' : State P1 P3 P5 Machine Result) (src : NodeID)
    (c : Nat) (hset : honestSet st' = honestSet st)
    (hmono : ∀ h ∈ honestSet st, eAt st src h ≤ eAt st' src h)
    (hsame : ∀ h ∈ honestSet st, eAt st src h ≤ c → eAt st' src h = eAt st src h) :
    tFront st' src c = tFront st src c ∧ lagSet st' src c = lagSet st src c := by
  have hT : tFront st' src c = tFront st src c := by
    unfold tFront
    rw [hset]
    by_cases hm : c + 1 ≤ (honestSet st).sup (eAt st src)
    · have : (honestSet st).sup (eAt st src) ≤ (honestSet st).sup (eAt st' src) :=
        Finset.sup_mono_fun hmono
      omega
    · have heq : (honestSet st).sup (eAt st' src) = (honestSet st).sup (eAt st src) := by
        apply Finset.sup_congr rfl
        intro h hh
        exact hsame h hh (Nat.le_trans (Finset.le_sup hh) (by omega))
      rw [heq]
  refine ⟨hT, ?_⟩
  unfold lagSet
  rw [hset, hT]
  apply Finset.filter_congr
  intro h hh
  have h2 : tFront st src c ≤ c + 1 := min_le_left _ _
  constructor
  · intro hl
    exact Nat.lt_of_le_of_lt (hmono h hh) hl
  · intro hl
    have hc : eAt st src h ≤ c := by omega
    rw [hsame h hh hc]; exact hl

theorem someAt_front {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result)
    (src : NodeID) (c : Nat) (hne : (honestSet st).Nonempty) :
    ∃ q ∈ honestSet st, tFront st src c ≤ eAt st src q := by
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image (honestSet st) (eAt st src) hne
  refine ⟨q, hq, ?_⟩
  have : (honestSet st).sup (eAt st src) ≤ eAt st src q := Finset.sup_le hmax
  unfold tFront
  exact Nat.le_trans (min_le_right _ _) this

theorem lag_facts {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result) (src : NodeID) (c : Nat)
    (p : Nat) (hp : p ∈ lagSet st src c) :
    SHonest st p ∧
    eAt st src p < tFront st src c ∧ tFront st src c ≤ c + 1 := by
  simp only [lagSet, Finset.mem_filter] at hp
  exact ⟨(mem_honestSet st p).1 hp.1, hp.2, min_le_left _ _⟩

theorem level0_at {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result) (src : NodeID) (c : Nat)
    (ha : aSum st src c = 0) : ∀ h ∈ honestSet st, c < eAt st src h := by
  intro h hh
  have hh' := (mem_honestSet st h).1 hh
  have := sumOver_zero _ _ ha h (List.mem_range.2 hh'.1)
  simp only [hh'.2, ↓reduceIte] at this
  omega

theorem eAt_le_submitted {P1 P3 P5 : Type} (A : ReplicationServiceAPI.App)
    (st : State P1 P3 P5 A.Machine A.Result) (src h : NodeID)
    (h3 : InvarHelper A st)
    (hs : HonestAt st src) (hh : SHonest st h) :
    eAt st src h ≤ (feN st src).submitted := by
  obtain ⟨-, hdone, hnodes⟩ := h3
  obtain ⟨s, hsh⟩ := (sHonest_iff st h).1 hh
  have hfr := (hnodes.2 h s hsh).2 src hs.1
  unfold eAt
  rw [lsN_eq st h s hsh, feN_eq st src hs]
  exact hfr.trans (hdone.2 src hs).2

noncomputable def leastOf (S : Finset Nat) : Nat :=
  if h : S.Nonempty then S.min' h else 0

theorem leastOf_spec (S : Finset Nat) (h : S.Nonempty) :
    leastOf S ∈ S ∧ ∀ x ∈ S, leastOf S ≤ x := by
  unfold leastOf
  rw [dite_eq_left h]
  exact ⟨Finset.min'_mem S h, fun x hx => Finset.min'_le S x hx⟩

def RepliedC {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result)
    (h src c : Nat) : Prop :=
  ∃ r, (h, src, c, r) ∈ st.extra.first.replied

def HeldSrc (n : AbstractReplica.Node) (src : NodeID) : Prop :=
  ∃ k, (src, k) ∈ n.held

noncomputable def dissSet {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) (src : NodeID) (c : Nat) : Finset Nat :=
  (honestSet st).filter (fun h => eAt st src h ≤ c ∧ (src, c) ∉ (lsN st h).held ∧
    ¬ (eAt st src h < tFront st src c ∧ HeldSrc (lsN st h) src))

noncomputable def advOf {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) (src : NodeID) (c : Nat) : Nat :=
  if (lagSet st src c).Nonempty then leastOf (lagSet st src c) else leastOf (honestSet st)

theorem advance_at {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result)
    (src : NodeID) (c : Nat) (hD : ¬ (dissSet st src c).Nonempty)
    (ha : 0 < aSum st src c) (hq : ∃ q ∈ honestSet st, c ≤ eAt st src q)
    (hSC : AbstractReplica.Configured (sSt st)) (hstab : st.stable = true) :
    advOf st src c ∈ honestSet st ∧ eAt st src (advOf st src c) ≤ c ∧
      AbstractReplica.AdvanceEnabled (sSt st) (advOf st src c) src := by
  have hhonne : (honestSet st).Nonempty := by
    obtain ⟨q, hq, -⟩ := hq
    exact ⟨q, hq⟩
  by_cases hL : (lagSet st src c).Nonempty
  · have hpd : advOf st src c = leastOf (lagSet st src c) := by
      simp only [advOf, hL, ↓reduceIte]
    obtain ⟨hp, -⟩ := leastOf_spec _ hL
    rw [← hpd] at hp
    generalize advOf st src c = p at hp ⊢
    obtain ⟨hpH, hpT, hTc1⟩ := lag_facts st src c p hp
    have hpE : eAt st src p ≤ c := by omega
    have hheld : HeldSrc (lsN st p) src := by
      by_contra hn
      apply hD
      refine ⟨p, ?_⟩
      simp only [dissSet, Finset.mem_filter]
      exact ⟨(mem_honestSet st p).2 hpH, hpE, fun hin => hn ⟨c, hin⟩, fun hh2 => hn hh2.2⟩
    obtain ⟨m, hm, hmT⟩ := someAt_front st src c hhonne
    exact ⟨(mem_honestSet st p).2 hpH, hpE, ⟨_, ls_honestN st p hpH, hheld,
      Or.inl ⟨m, _, ls_honestN st m ((mem_honestSet st m).1 hm),
        show eAt st src p < eAt st src m by omega⟩⟩, hSC, hstab⟩
  · have hlag : lagSet st src c = ∅ := Finset.not_nonempty_iff_eq_empty.1 hL
    have hpd : advOf st src c = leastOf (honestSet st) := by
      simp only [advOf, hL, ↓reduceIte]
    obtain ⟨h0, hh0, hlt0⟩ : ∃ h0 ∈ honestSet st, eAt st src h0 ≤ c := by
      by_contra hn
      push Not at hn
      have : aSum st src c = 0 := by
        have hz : aSum st src c ≤ sumOver (fun _ => 0) (List.range (rDir st).size) := by
          unfold aSum
          apply sumOver_le
          intro h hh
          split_ifs with hs
          · have := hn h ((mem_honestSet st h).2 ⟨List.mem_range.1 hh, hs⟩); omega
          · exact Nat.le_refl _
        have h0 : sumOver (fun _ => 0) (List.range (rDir st).size) = 0 := by
          induction (List.range (rDir st).size) with
          | nil => rfl
          | cons _ _ ih => simp only [sumOver]; omega
        omega
      omega
    have hall0 : ∀ h ∈ honestSet st, tFront st src c ≤ eAt st src h := by
      intro h hh
      by_contra hn
      have : h ∈ lagSet st src c := by
        simp only [lagSet, Finset.mem_filter]; exact ⟨hh, Nat.lt_of_not_le hn⟩
      rw [hlag] at this; exact absurd this (Finset.notMem_empty _)
    obtain ⟨q, hq, hcq⟩ := hq
    have hsupq : eAt st src q ≤ (honestSet st).sup (eAt st src) := Finset.le_sup hq
    have h0T := hall0 h0 hh0
    have hsup_le : (honestSet st).sup (eAt st src) ≤ c := by
      by_contra hn
      have : tFront st src c = c + 1 := by unfold tFront; omega
      omega
    have hT : tFront st src c = c := by unfold tFront; omega
    have hall : ∀ h ∈ honestSet st, eAt st src h = c := by
      intro h hh
      have h1 := hall0 h hh
      have h2 : eAt st src h ≤ (honestSet st).sup (eAt st src) := Finset.le_sup hh
      omega
    have hheld : ∀ x ∈ honestSet st, (src, c) ∈ (lsN st x).held := by
      intro x hxs
      by_contra hn
      apply hD
      refine ⟨x, ?_⟩
      simp only [dissSet, Finset.mem_filter]
      refine ⟨hxs, le_of_eq (hall x hxs), hn, fun hlt2 => ?_⟩
      have := hlt2.1
      rw [hall x hxs, hT] at this
      exact lt_irrefl _ this
    obtain ⟨hat, -⟩ := leastOf_spec _ hhonne
    rw [← hpd] at hat
    generalize advOf st src c = p at hat ⊢
    have hatH := (mem_honestSet st p).1 hat
    have hEp : (lsN st p).frontier src = c := hall p hat
    refine ⟨hat, le_of_eq (hall p hat), ⟨_, ls_honestN st p hatH, ⟨c, hheld p hat⟩,
      Or.inr fun x nx hnx => ?_⟩, hSC, hstab⟩
    obtain ⟨hx, rfl⟩ := ls_honestN_inv st x nx hnx
    have hxs := (mem_honestSet st x).2 hx
    rw [hEp]
    exact ⟨hall x hxs, hheld x hxs⟩

noncomputable def unheard {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) (src : NodeID) (c : Counter) : Finset Nat :=
  (Finset.range (rDir st).size).filter (fun h => ((sSt st).nodes[h]!).isSome = true ∧
    ((feN st src).replies.getD c Dafny.Map.empty).get? (toF st h) = none)

theorem ls_step_frame {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Operation] [DecidableEq A.Machine] [DecidableEq A.Result]
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A).Qyp crypto
        codec pcall0) st tr.base qy)
    (h3 : InvarHelper A st)
    (hva : VouchedAuthentic st) (h : NodeID) (hh0 : SHonest st h)
    (hI : ∀ {i : Nat}, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      SizesFit st) (hz : ZShape crypto st) :
    (∀ src, src < st.nodes.length →
      eAt st src h ≤ eAt (nextState A pcall0 cparams crypto codec st tr qy) src h) ∧
    (∀ k ∈ (lsN st h).held,
      (lsN (nextState A pcall0 cparams crypto codec st tr qy)
        h).frontier k.1 ≤ k.2 →
      k ∈ (lsN (nextState A pcall0 cparams crypto codec st tr qy) h).held) := by
  have hsame : lsN (nextState A pcall0 cparams crypto codec st tr qy) h = lsN st h →
      (∀ src, src < st.nodes.length →
        eAt st src h ≤ eAt (nextState A pcall0 cparams crypto codec st tr qy) src h) ∧
      (∀ k ∈ (lsN st h).held,
        (lsN (nextState A pcall0 cparams crypto codec st tr qy)
          h).frontier k.1 ≤ k.2 →
        k ∈ (lsN (nextState A pcall0 cparams crypto codec st tr qy) h).held) := by
    intro e
    refine ⟨fun src _ => ?_, fun k hk _ => ?_⟩
    · unfold eAt; rw [e]
    · rw [e]; exact hk
  by_cases hh : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
      | .global _ => False)
  swap
  · exact hsame ((nodes_byz A pcall0 cparams crypto codec st tr qy h3 hva hz.1
      hh).2.2.2.1 h)
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact hh.elim
  have hq : qy.isSome = true := h2.1.mp hh
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
  obtain ⟨-, -, -, -, -, -, hsome, -, hsother, -, hstep⟩ :=
    ls_local A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ (some q)
      hh h2 hva hz
  obtain ⟨s, hs⟩ := (sHonest_iff st h).1 hh0
  obtain ⟨s', hs'⟩ := (sHonest_iff _ h).1 (by
    rw [sHonest_step A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ (some q)]; exact hh0)
  by_cases hv : toM st dest = some h
  swap
  · apply hsame
    rw [lsN_eq _ h s' hs', lsN_eq st h s' (hsother h s' hs' hv)]
  unfold eAt
  rw [lsN_eq _ h s' hs', lsN_eq st h s hs]
  refine ⟨fun src hsrc => ls_dest_frontier A pcall0 cparams crypto codec st dest ctx l abs
    q hh h2 hva (hI hh) hz h hv s s' hs hs' src hsrc, fun k hk he => ?_⟩
  rcases stepped_node A pcall0 cparams crypto codec st dest ctx l abs q hh h2 hva hz h hv
    s s' hs hs' with ⟨-, e⟩ | ⟨-, a, -, -, e⟩
  · rw [e]; exact hk
  · rw [e] at he ⊢
    exact nodeAfter_keep _ _ _ _ _ _ _ _ _ k hk he

theorem notified_mono_step {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A).Qyp crypto
        codec pcall0) st tr.base qy)
    (h3 : InvarHelper A st)
    (hva : VouchedAuthentic st) (hz : ZShape crypto st) (src : NodeID)
    (hs : HonestAt st src) :
    (feN st src).notified ≤
      (feN (nextState A pcall0 cparams crypto codec st tr qy) src).notified := by
  by_cases hh : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
      | .global _ => False)
  · rcases tr with ⟨base, abs⟩
    rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
    · exact hh.elim
    have hq : qy.isSome = true := h2.1.mp hh
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
    obtain ⟨-, hN, -, -, -⟩ := fe_step_parts A pcall0 cparams crypto codec st dest ctx l
      abs q hh hz.2.2
    show (fSt st).nodes[src]!.get!.notified ≤ ((fSt _).nodes[src]!.get!).notified
    rw [hN src hs, AbstractFrontend.nextNode_notified]
    split
    · split
      · exact Nat.le_add_right _ _
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · obtain ⟨e1, -⟩ := fe_step_frame A pcall0 cparams crypto codec st tr qy h3 hva hz.1 hh
    show (fSt st).nodes[src]!.get!.notified ≤ ((fSt _).nodes[src]!.get!).notified
    rw [e1]

theorem honestSet_eq {P1 P3 P5 Machine Result : Type}
    (st st' : State P1 P3 P5 Machine Result) (hH : SHonest st' = SHonest st) :
    honestSet st' = honestSet st := by
  ext h
  rw [mem_honestSet, mem_honestSet, hH]

theorem mem_honestSet' {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) (h : Nat) :
    h ∈ honestSet st ↔ SHonest st h := mem_honestSet st h

theorem dissSet_sub {P1 P3 P5 Machine Result : Type}
    (st st' : State P1 P3 P5 Machine Result) (src : NodeID) (c : Nat)
    (hset : honestSet st' = honestSet st)
    (hmonoE : ∀ h ∈ honestSet st, eAt st src h ≤ eAt st' src h)
    (hsame : ∀ h ∈ honestSet st, eAt st src h ≤ c → eAt st' src h = eAt st src h)
    (hkeep : ∀ h ∈ honestSet st, ∀ k ∈ (lsN st h).held,
      (lsN st' h).frontier k.1 ≤ k.2 → k ∈ (lsN st' h).held)
    (hHB : HeldBounds st) :
    dissSet st' src c ⊆ dissSet st src c := by
  obtain ⟨hT, -⟩ := tFront_lag_same st st' src c hset hmonoE hsame
  intro h hm
  simp only [dissSet, Finset.mem_filter] at hm ⊢
  obtain ⟨hh', he', hn', hl'⟩ := hm
  rw [hset] at hh'
  have he : eAt st src h ≤ c := le_trans (hmonoE h hh') he'
  have hE := hsame h hh' he
  refine ⟨hh', he, fun hin => hn' ?_, fun ⟨hlt, k, hk⟩ => hl' ?_⟩
  · apply hkeep h hh' _ hin
    show eAt st' src h ≤ c
    rw [hE]; exact he
  · refine ⟨by rw [hE, hT]; exact hlt, k, hkeep h hh' _ hk ?_⟩
    show eAt st' src h ≤ k
    rw [hE]
    obtain ⟨s, hs⟩ := (sHonest_iff st h).1 ((mem_honestSet' st h).1 hh')
    have hk' : (src, k) ∈ s.held := by rw [← lsN_eq st h s hs]; exact hk
    have := ((hHB h s hs).1 _ hk').2
    unfold eAt
    rw [lsN_eq st h s hs]
    exact this

theorem fair_ls_is {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (t : AbstractReplica.Task) :
    let vx := cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A
    ProofBuilder.Fair vx.Tickp (vx.Fair crypto codec pcall0)
      (.extraF (.client t)) st (rTr A pcall0 cparams crypto codec tr qy) ↔
    AbstractReplica.Fair (wf A.opcodec) (rpCall pcall0 codec (rDir st))
      (sCrypto crypto st) (AbstractProtocol2OptionalBroadcast.codec2 codec) t (sSt st)
      (pTr A pcall0 cparams crypto codec st tr qy) :=
  Iff.rfl

theorem fair_fe_is {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (t : AbstractFrontend.Task) :
    let vx := cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A
    ProofBuilder.Fair vx.Tickp (vx.Fair crypto codec pcall0)
      (.extraF (.view t)) st (rTr A pcall0 cparams crypto codec tr qy) ↔
    AbstractFrontend.Fair (fepCall pcall0 codec) crypto t
      (fSt st) (fTr A pcall0 cparams crypto codec st tr qy) := Iff.rfl

theorem lTr_global_base {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) (g : EnumeratedNetwork.GlobalTransition)
    (abs : ExtraTransition P1 P3 P5) (qy : Option (Query A.Result)) :
    ∃ g', (lTr A pcall0 cparams crypto codec st ⟨.global g, abs⟩ qy).base = .global g' ∧
      (fTr A pcall0 cparams crypto codec st ⟨.global g, abs⟩ qy).base = .global g' := by
  refine ⟨g, ?_, ?_⟩
  · simp only [lTr, AbstractReplica.lsTr, AbstractReplica.lsBase, pTr, zTr, ZeroExtensionSpec.projAtr,
      ZeroExtensionSpec.projBase,
      AbstractProtocol2OptionalBroadcast.transition2, rTr,
      ProofBuilder.restrictTransition,
      AbstractProtocol2OptionalBroadcast.wrapTransition,
      AbstractProtocol2OptionalBroadcast.lockstep2]
  · simp only [fTr, AbstractProtocol2OptionalBroadcast.transition1, rTr,
      ProofBuilder.restrictTransition,
      AbstractProtocol2OptionalBroadcast.wrapTransition,
      AbstractProtocol2OptionalBroadcast.lockstep1]

theorem ls_fair_running {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A).Qyp crypto
        codec pcall0) st tr.base qy)
    (hz : ZShape crypto st) (i : NodeID)
    (hd : SHonest st i)
    (hm : ∃ c' cr ms m p, (lTr A pcall0 cparams crypto codec st tr qy).base =
      .local_ i c' (.message cr ms m p)) :
    SHonest (nextState A pcall0 cparams crypto codec st tr qy) i ∧
    lsN (nextState A pcall0 cparams crypto codec st tr qy) i =
      AbstractReplica.stepNode (wf A.opcodec)
        (AbstractProtocol2OptionalBroadcast.codec2 codec)
        (rpCall pcall0 codec (rDir st)) (sCrypto crypto st) (sSt st)
        (pTr A pcall0 cparams crypto codec st tr qy)
        (lsN st i) := by
  obtain ⟨c', cr, ms, m, p, hb⟩ := hm
  have hd' : SHonest (nextState A pcall0 cparams crypto codec st tr qy) i := by
    rw [sHonest_step]; exact hd
  refine ⟨hd', ?_⟩
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · obtain ⟨g', hg, -⟩ := lTr_global_base A pcall0 cparams crypto codec st g abs qy
    rw [hg] at hb; cases hb
  have hv : toM st dest = some i := by
    rcases hv : toM st dest with _ | i'
    · have e := (child_dest_nonmember A pcall0 cparams crypto codec st dest ctx l
        abs qy hv)
      rw [e] at hb
      cases hb
    · obtain ⟨c1, l1, hb1⟩ :=
        child_dest_member A pcall0 cparams crypto codec st dest ctx l abs qy hv
      rw [hb1] at hb
      simp only [EnumeratedNetwork.Transition.local_.injEq] at hb
      rw [hb.1]
  have htoF : toF st i = dest := (ZeroExtensionRanks.toMember_some hv).2.2
  obtain ⟨s, hs⟩ := (sHonest_iff st i).1 hd
  have hh := honestAt_toF st i hd
  rw [htoF] at hh
  have hq : qy.isSome = true := h2.1.mp hh
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
  obtain ⟨-, -, -, hstk, -, -⟩ := child_step_local A pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial hz.1
  simp only at hstk
  obtain ⟨-, hiff⟩ := hstk.1 i hv
  obtain ⟨s', hs'⟩ := (sHonest_iff _ i).1 hd'
  obtain ⟨n, hn, he⟩ := (hiff i s').1 hs'
  obtain ⟨c1, l1, hp1⟩ := pTr_member A pcall0 cparams crypto codec st dest ctx l abs
    (some q) hv
  rw [lsN_eq _ i s' hs', lsN_eq st i s hs, ← he, HonestNode.unique hn hs]
  simp only [AbstractReplica.nextNode, hp1, ↓reduceIte]

theorem heldCard_bound (H : Finset CoreAPI.Key) (n a : Nat) (h1 : ∀ k ∈ H, k.1 < n)
    (h2 : ∀ s, ReplicatedLogServiceAPI.heldOf H s ≤ a) : H.card ≤ n * a := by
  have key : ∀ m, (H.filter (fun k => k.1 < m)).card ≤ m * a := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : H.filter (fun k => k.1 < m + 1) =
          H.filter (fun k => k.1 < m) ∪ H.filter (fun k => k.1 = m) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_or_ge k.1 m with h | h
          · exact Or.inl ⟨h1, h⟩
          · exact Or.inr ⟨h1, Nat.le_antisymm (Nat.lt_succ_iff.1 h2) h⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, Nat.lt_succ_of_lt h2⟩
          · exact ⟨h1, h2 ▸ Nat.lt_succ_self m⟩
      rw [e]
      have := Finset.card_union_le (H.filter (fun k => k.1 < m)) (H.filter (fun k => k.1 = m))
      have h3 := h2 m
      unfold ReplicatedLogServiceAPI.heldOf at h3
      rw [Nat.succ_mul]
      omega
  have e : H.filter (fun k => k.1 < n) = H := Finset.filter_true_of_mem h1
  rw [← e]; exact key n

theorem mem_window (E sub x : Nat) :
    x ∈ (Finset.range (sub - E)).image (· + E) ↔ E ≤ x ∧ x < sub := by
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨y, hy, rfl⟩; omega
  · intro h; exact ⟨x - E, by omega, by omega⟩

theorem card_window (E sub : Nat) :
    ((Finset.range (sub - E)).image (· + E)).card = sub - E := by
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]

theorem full_room (K : Finset CoreAPI.Key) (src c E allot sub : Nat)
    (hK : ∀ k ∈ K, k.1 = src → E ≤ k.2 ∧ k.2 < sub ∧ k.2 ≠ c)
    (hsub : sub ≤ c + allot) (hal : 0 < allot)
    (hfull : allot ≤ ReplicatedLogServiceAPI.heldOf K src) : E < c := by
  unfold ReplicatedLogServiceAPI.heldOf at hfull
  have himg : ((K.filter (fun k => k.1 = src)).image (·.2)).card =
      (K.filter (fun k => k.1 = src)).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    exact Prod.ext (hx.2.trans hy.2.symm) hxy
  have hsubset : (K.filter (fun k => k.1 = src)).image (·.2) ⊆
      ((Finset.range (sub - E)).image (· + E)).erase c := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨k, ⟨hk, hks⟩, rfl⟩ := hx
    obtain ⟨a1, a2, a3⟩ := hK k hk hks
    rw [Finset.mem_erase, mem_window]
    exact ⟨a3, a1, a2⟩
  have hc := Finset.card_le_card hsubset
  rw [himg] at hc
  by_cases hcin : c ∈ (Finset.range (sub - E)).image (· + E)
  · rw [Finset.card_erase_of_mem hcin, card_window] at hc
    rw [mem_window] at hcin
    omega
  · have h4 := Finset.card_erase_le (s := (Finset.range (sub - E)).image (· + E)) (a := c)
    rw [card_window] at h4
    rw [mem_window] at hcin
    by_contra hn
    have : c ≤ E := Nat.le_of_not_lt hn
    omega

theorem nodeAfter_admit {P1 P3 Machine Result Nonce : Type} (wf : Runtime.Message → Bool)
    (ast : AbstractReplica.State P1 P3 Machine Result)
    (inc : Unit → Option CoreAPI.Candidate) (chk : ReplicatedLogServiceAPI.CheckQ)
    (relayed : Option CoreAPI.Key) (nd : AbstractReplica.Node) (cm f' : NodeID → Counter)
    (cand : CoreAPI.Candidate) (hc : inc () = some cand)
    (hA : AbstractReplica.AdmitOk wf ast nd cm cand) (hf : f' cand.key.1 ≤ cand.key.2) :
    cand.key ∈ (AbstractReplica.nodeAfter wf ast inc chk
      (.interrupt : EnumeratedNetwork.LocalTransition Nonce) relayed nd cm f').held := by
  simp only [AbstractReplica.nodeAfter, hc, hA, ↓reduceIte, Finset.mem_filter,
    Finset.mem_union, Finset.mem_singleton]
  exact ⟨by simp, hf⟩

theorem not_ls_of_fe {LM : Type} (codec : Codec.Bytes (MessageL LM)) (m : Runtime.Message)
    (hm : IsFEMsg codec m) : ¬ IsLSMsg codec m := by
  simp only [IsFEMsg] at hm
  simp only [IsLSMsg]
  revert hm
  rcases codec.dec m with _ | (y | (y | y)) <;> simp

theorem diss_admits {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Operation] [DecidableEq A.Machine] [DecidableEq A.Result]
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A).Qyp crypto
        codec pcall0) st tr.base qy)
    (hva : VouchedAuthentic st) (hI : SizesFit st) (hz : ZShape crypto st)
    (src i0 c : Nat) (hs : HonestAt st src) (hi0 : SHonest st i0)
    (hF : AbstractFrontend.Fair (fepCall pcall0 codec) crypto
      (.requestF src c (toF st i0)) (fSt st)
      (fTr A pcall0 cparams crypto codec st tr qy))
    (hen : AbstractFrontend.RequestEnabled (fSt st)
      (fTr A pcall0 cparams crypto codec st tr qy) src c (toF st i0))
    (hE : eAt st src i0 ≤ c) (hnh : (src, c) ∉ (lsN st i0).held)
    (hnl : ¬ (eAt st src i0 < c ∧ HeldSrc (lsN st i0) src))
    (hHB : HeldBounds st)
    (hsubc : (feN st src).submitted ≤ c + st.extra.second.a.first.params.allotment)
    (hcap : st.extra.second.a.first.params.allotment * st.nodes.length <
      st.extra.second.a.first.params.capacity)
    (hal : 0 < st.extra.second.a.first.params.allotment)
    (hiss : c < (feN st src).issued.length)
    (hdec : (A.opcodec.dec (feN st src).issued[c]!).isSome = true) :
    (src, c) ∈ (lsN (nextState A pcall0 cparams crypto codec st tr qy) i0).held := by
  have hF' := hF hen
  have hh0' : HonestAt st (toF st i0) := honestAt_toF st i0 hi0
  have hv : toM st (toF st i0) = some i0 := toM_toF hz.1 hi0.1
  obtain ⟨s, hs0⟩ := (sHonest_iff st i0).1 hi0
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · obtain ⟨g', -, hg⟩ := lTr_global_base A pcall0 cparams crypto codec st g abs qy
    simp only [hg] at hF'
  obtain ⟨C, L, hCL⟩ := child_dest A pcall0 cparams crypto codec st dest ctx l abs qy
  have hdd : dest = toF st i0 := by
    simp only [hCL] at hF'
    cases L with
    | message => exact hF'.1
    | _ => exact hF'.elim
  subst hdd
  have hh : (match (EnumeratedNetwork.Transition.local_ (toF st i0) ctx l :
      EnumeratedNetwork.Transition (ReplicationServiceAPI.Context A.Operation) Nonce) with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
      | .global _ => False) := hh0'
  have hq : qy.isSome = true := h2.1.mp hh
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
  have hqv := h2.2 q rfl
  obtain ⟨-, -, -, -, hftr⟩ := fe_step_parts A pcall0 cparams crypto codec st (toF st i0)
    ctx l abs q hh0' hz.2.2
  rw [hftr] at hF'
  cases l with
  | timeout t => rw [relabel_timeout] at hF'; exact hF'.elim
  | interrupt => rw [relabel_interrupt] at hF'; exact hF'.elim
  | message cr sm m p =>
  by_cases hm : IsFEMsg codec m
  swap
  · rw [relabel_drop _ _ _ _ _ hm] at hF'; exact hF'.elim
  rw [relabel_keep _ _ hm] at hF'
  simp only [EnumeratedNetwork.transitionEvent] at hF'
  obtain ⟨-, proof, hreq⟩ := hF'
  obtain ⟨-, hIV, -⟩ := query_parts_fe A pcall0 crypto codec st (toF st i0)
    (EnumeratedNetwork.transitionEvent crypto
      (.local_ (toF st i0) ctx (.message cr sm m p))) q hqv hh0'
  simp only [AbstractFrontend.IngressValid, EnumeratedNetwork.transitionEvent] at hIV
  obtain ⟨cand, hing, hck, hcv, -, hok⟩ := hIV.2.2 _ _ _ hreq
  obtain ⟨s', hs'⟩ := (sHonest_iff _ i0).1 (by
    rw [sHonest_step A pcall0 cparams crypto codec st
      ⟨.local_ (toF st i0) ctx (.message cr sm m p), abs⟩ (some q)]; exact hi0)
  have hinc : ((cCtx A.opcodec crypto codec
      ⟨.local_ (toF st i0) ctx (.message cr sm m p), abs⟩ q).second).incoming () =
      some cand := by
    obtain ⟨n, hn⟩ := honestNode_iff_guard.2 hh0'
    obtain ⟨q2, -, hq2, -, -, -⟩ := query_parts A pcall0 cparams crypto codec st
      (toF st i0) _ q hqv hz.2.2 hn hv
    rw [cCtx_checkRequest A crypto codec (toF st i0) ctx _ abs q hq2]
    exact hing
  rw [lsN_eq _ i0 s' hs', ← hck]
  rcases stepped_node A pcall0 cparams crypto codec st (toF st i0) ctx
    (.message cr sm m p) abs q hh h2 hva hz i0 hv s s' hs0 hs' with
    ⟨hT, -⟩ | ⟨-, a, -, hnone, e⟩
  · exfalso
    simp only [ZeroExtensionSpec.projLocal] at hT
    rw [relabel_drop _ _ _ _ _ (not_ls_of_fe codec m hm)] at hT
    exact hT
  simp only [ZeroExtensionSpec.projLocal] at hnone e
  rw [relabel_drop _ _ _ _ _ (not_ls_of_fe codec m hm)] at hnone e
  rw [hnone rfl] at e
  rw [e]
  have hsl : s = lsN st i0 := (lsN_eq st i0 s hs0).symm
  obtain ⟨b1, b2, b3⟩ := hHB i0 s hs0
  have hl1 : (sSt st).extra.first.params.issuers = st.nodes.length := hI.1
  refine nodeAfter_admit _ _ _ _ _ _ _ _ cand hinc ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, hok⟩ ?_
  · rw [hck, hl1]; exact hs.1
  · rw [hck, hsl]; exact hnh
  · rw [hck]
    show c ≥ _
    rw [hsl]; exact hE
  · show (Finset.filter _ _).card < (sSt st).extra.first.params.capacity
    refine lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ _)) ?_
    refine lt_of_le_of_lt (heldCard_bound _ st.nodes.length _ (fun k hk => (b1 k hk).1) b2) ?_
    rw [Nat.mul_comm]; exact hcap
  · rw [hck]
    by_contra hfull
    have hfull' := Nat.le_of_not_lt hfull
    apply hnl
    rw [hsl] at hfull'
    refine ⟨full_room _ src c (eAt st src i0) st.extra.second.a.first.params.allotment
      (feN st src).submitted (fun k hk hks => ?_) hsubc hal hfull', ?_⟩
    · simp only [Finset.mem_filter] at hk
      obtain ⟨hk, hkE⟩ := hk
      rw [← hsl] at hk hkE
      rw [hks] at hkE
      refine ⟨by unfold eAt; rw [← hsl]; exact hkE, ?_, fun he => hnh ?_⟩
      · have := b3 k hk (by rw [hks]; exact hs.1) (by rw [hks]; exact hs.2)
        rw [hks] at this; exact this
      · have : k = (src, c) := Prod.ext hks he
        rw [← this, ← hsl]; exact hk
    · unfold ReplicatedLogServiceAPI.heldOf at hfull'
      obtain ⟨k, hk⟩ := Finset.card_pos.1 (lt_of_lt_of_le hal hfull')
      simp only [Finset.mem_filter] at hk
      refine ⟨k.2, ?_⟩
      have : (src, k.2) = k := Prod.ext hk.2.symm rfl
      rw [this]; exact hk.1.1
  · rw [hcv, ClientValueCodec.decode_encode]
    exact hdec
  · rw [hck, hsl]; exact hE

theorem advance_moves {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A).Qyp crypto
        codec pcall0) st tr.base qy)
    (hz : ZShape crypto st) (h src : Nat)
    (hh : SHonest st h)
    (hen : AbstractReplica.AdvanceEnabled (sSt st) h src)
    (hF : AbstractReplica.Fair (wf A.opcodec) (rpCall pcall0 codec (rDir st))
      (sCrypto crypto st) (AbstractProtocol2OptionalBroadcast.codec2 codec)
      (.advanceF h src) (sSt st) (pTr A pcall0 cparams crypto codec st tr qy)) :
    eAt st src h < eAt (nextState A pcall0 cparams crypto codec st tr qy) src h := by
  have hF' := hF (lsN st h) (ls_honestN st h hh) hen
  split at hF'
  next dest c'' cr ms m p heq =>
    obtain ⟨hd, hlt⟩ := hF'
    subst hd
    obtain ⟨-, e⟩ := ls_fair_running A pcall0 cparams crypto codec st tr qy h2 hz dest
      hh ⟨c'', cr, ms, m, p, heq⟩
    unfold eAt; rw [e]; exact hlt
  · exact hF'.elim

open FrontendAPI (acceptLoop collect winner keepResult keepResults)

theorem acceptLoop_le_same (rl : List NodeID) (b n : Nat) (rs : FrontendAPI.Replies)
    (acc : List (AbstractFrontend.Counter × Runtime.Message)) :
    n ≤ (FrontendAPI.acceptLoop rl b n rs acc).1 ∧
    ((FrontendAPI.acceptLoop rl b n rs acc).1 = n → (FrontendAPI.acceptLoop rl b n rs acc).2.1 = rs) := by
  induction b generalizing n rs acc with
  | zero => exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | succ b ih =>
    simp only [FrontendAPI.acceptLoop]
    split
    · next r0 _ =>
      obtain ⟨a3, -⟩ := ih (n + 1) (rs.erase n) (acc ++ [(n, r0)])
      refine ⟨by omega, fun h => ?_⟩
      have h' : @Eq Nat (FrontendAPI.acceptLoop rl b (n + 1) (rs.erase n) (acc ++ [(n, r0)])).1 n := h
      omega
    · exact ⟨Nat.le_refl _, fun _ => rfl⟩

theorem collect_records (rl : List NodeID) (self no sub : Nat) (reps : FrontendAPI.Replies)
    (h : NodeID) (c : Nat) (r : Runtime.Message) (hc : no = c) (hsub : c < sub)
    (hn : (reps.getD c Dafny.Map.empty).get? h = none) :
    no < (FrontendAPI.collect rl self no sub reps (some (h, self, c, r))).1 ∨
    ((FrontendAPI.collect rl self no sub reps (some (h, self, c, r))).2.1.getD c
      Dafny.Map.empty).get? h = some r := by
  unfold FrontendAPI.collect
  dsimp only
  rw [ite_eq_left ⟨rfl, Nat.le_of_eq hc, hsub, hn⟩]
  rcases Nat.lt_or_ge no (FrontendAPI.acceptLoop rl (sub - no) no
      (reps.insert c ((reps.getD c Dafny.Map.empty).insert h r)) []).1 with hlt | hge
  · exact Or.inl hlt
  · right
    have hle := (acceptLoop_le_same rl (sub - no) no
      (reps.insert c ((reps.getD c Dafny.Map.empty).insert h r)) []).1
    have heq := le_antisymm hge hle
    rw [(acceptLoop_le_same rl (sub - no) no _ []).2 heq]
    unfold Dafny.Map.getD
    rw [Dafny.Map.get?_insert]
    simp

theorem mem_nextReplyReach {P5 Nonce : Type} (pc : AbstractFrontend.PrivateCall P5)
    (crypto : Cryptosystem Nonce) (fst : AbstractFrontend.State P5)
    (ftr : AbstractFrontend.Transition P5 Nonce) (k : NodeID × NodeID × Counter) :
    Dafny.IMap.Mem (AbstractFrontend.nextReplyReach pc crypto fst ftr) k ↔
      (AbstractFrontend.replyReachAt pc crypto fst ftr k).isSome = true := by
  unfold AbstractFrontend.nextReplyReach Dafny.IMap.ofPred Dafny.IMap.Mem
  dsimp only
  by_cases h : (AbstractFrontend.replyReachAt pc crypto fst ftr k).isSome = true
  · simp [h]
  · simp [h]

theorem fe_disarm {P5 Nonce : Type} (pc : AbstractFrontend.PrivateCall P5)
    (crypto : Cryptosystem Nonce) (fst : AbstractFrontend.State P5)
    (ftr : AbstractFrontend.Transition P5 Nonce) (k : NodeID × NodeID × Counter)
    (hk : ∃ node, HonestNode fst.nodes k.2.1 node)
    (hm : Dafny.IMap.Mem fst.extra.replyreach k)
    (hn : ¬ Dafny.IMap.Mem (AbstractFrontend.nextReplyReach pc crypto fst ftr) k) :
    AbstractFrontend.DeliversReplyAt pc crypto fst ftr k := by
  rw [mem_nextReplyReach] at hn
  by_contra hd
  apply hn
  unfold AbstractFrontend.replyReachAt
  simp only [hk, not_true_eq_false, ↓reduceIte, hd]
  rw [dite_eq_left hm]
  split_ifs <;> rfl

theorem fe_arm {P5 Nonce : Type} (pc : AbstractFrontend.PrivateCall P5)
    (crypto : Cryptosystem Nonce) (fst : AbstractFrontend.State P5)
    (ftr : AbstractFrontend.Transition P5 Nonce) (k : NodeID × NodeID × Counter)
    (hk : ∃ node, HonestNode fst.nodes k.2.1 node) (hst : fst.stable = true)
    (hs : AbstractFrontend.SendsReply pc crypto fst ftr k) :
    Dafny.IMap.Mem (AbstractFrontend.nextReplyReach pc crypto fst ftr) k ∨
      AbstractFrontend.DeliversReplyAt pc crypto fst ftr k := by
  by_cases hd : AbstractFrontend.DeliversReplyAt pc crypto fst ftr k
  · exact Or.inr hd
  left
  rw [mem_nextReplyReach]
  unfold AbstractFrontend.replyReachAt
  simp only [hk, not_true_eq_false, ↓reduceIte, hd, hst, hs, and_self]
  rfl

theorem fe_step_any {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result)) :
    (fSt (nextState A pcall0 cparams crypto codec st tr qy)).extra =
      AbstractFrontend.nextBase (fepCall pcall0 codec) crypto (fSt st)
        (fTr A pcall0 cparams crypto codec st tr qy) ∧
    ∀ i, HonestAt st i →
      (fSt (nextState A pcall0 cparams crypto codec st tr qy)).nodes[i]!.get! =
      AbstractFrontend.nextNode (fepCall pcall0 codec) crypto (fSt st)
        (fTr A pcall0 cparams crypto codec st tr qy) i ((fSt st).nodes[i]!.get!) := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · obtain ⟨g', -, hg⟩ := lTr_global_base A pcall0 cparams crypto codec st g abs qy
    obtain ⟨e1, -, -, -, e6, -⟩ := child_step_global A pcall0 cparams crypto codec st
      ⟨.global g, abs⟩ qy trivial
    refine ⟨?_, fun i _ => ?_⟩
    · show (nextState A pcall0 cparams crypto codec st _ qy).extra.first = _
      rw [e6]; unfold AbstractFrontend.nextBase; rw [hg]; rfl
    · unfold AbstractFrontend.nextNode; rw [hg]
      simp only [fSt, AbstractProtocol2OptionalBroadcast.state1, e1]
  · obtain ⟨hfe, hnode⟩ := child_step_local_fe A pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy trivial
    obtain ⟨-, -, hlen, hsome⟩ := nextState_params A pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy
    refine ⟨hfe, fun i hi => ?_⟩
    have hi' : (nextState A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy).nodes[i]!.isSome = true := by rw [hsome i hi.1]; exact hi.2
    have e1 : (fSt (nextState A pcall0 cparams crypto codec st _ qy)).nodes[i]!.get! =
        feN (nextState A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy) i := rfl
    have e0 : (fSt st).nodes[i]!.get! = feN st i := rfl
    rw [e1, e0, feN_eq _ i ⟨by rw [hlen]; exact hi.1, hi'⟩, feN_eq st i hi]
    exact hnode i hi hi'

section FEReply
variable {P5 Nonce : Type} (pc : AbstractFrontend.PrivateCall P5)
  (crypto : Cryptosystem Nonce) (fst fst' : AbstractFrontend.State P5)
  (ftr : AbstractFrontend.Transition P5 Nonce) (H : NodeID → Prop)

theorem heard_kept_fe
    (hN : ∀ i, H i → fst'.nodes[i]!.get! =
      AbstractFrontend.nextNode pc crypto fst ftr i (fst.nodes[i]!.get!))
    (hC : FColl fst H) (src : NodeID) (c : Nat) (hs : H src)
    (hc : (fst.nodes[src]!.get!).notified = c)
    (hc' : (fst'.nodes[src]!.get!).notified = c)
    (x : NodeID) (r : Runtime.Message)
    (hx : ((fst.nodes[src]!.get!).replies.getD c Dafny.Map.empty).get? x = some r) :
    ((fst'.nodes[src]!.get!).replies.getD c Dafny.Map.empty).get? x = some r := by
  rw [hN src hs] at hc' ⊢
  rcases ftr with ⟨⟨g⟩ | ⟨d, fctx, fl⟩, fabs⟩
  · exact hx
  by_cases hid : src = d
  · subst hid
    obtain ⟨-, d2, d3⟩ := fe_next_dest pc crypto fst src fctx fl fabs (fst.nodes[src]!.get!)
    by_cases hto : LIsTimeout fl
    · rw [(d2 hto).1]; exact hx
    · obtain ⟨r1, n1, -⟩ := d3 hto
      rw [r1]
      rw [n1] at hc'
      obtain ⟨w0, k0, -⟩ := hC src hs
      obtain ⟨-, -, -, h4⟩ := collect_inv fst.extra.params.replicas src
        (fst.nodes[src]!.get!).notified (fst.nodes[src]!.get!).submitted
        (fst.nodes[src]!.get!).replies _ w0 k0
      exact h4 (hc'.trans hc.symm) c x r hx
  · rw [fe_nextNode_other pc crypto fst _ d src ⟨fctx, fl, rfl⟩ hid]; exact hx

theorem delivered_heard_fe
    (hN : ∀ i, H i → fst'.nodes[i]!.get! =
      AbstractFrontend.nextNode pc crypto fst ftr i (fst.nodes[i]!.get!))
    (src h : NodeID) (c : Nat) (hs : H src)
    (hc : (fst.nodes[src]!.get!).notified = c)
    (hsub : c < (fst.nodes[src]!.get!).submitted)
    (hn : ((fst.nodes[src]!.get!).replies.getD c Dafny.Map.empty).get? h = none)
    (hd : AbstractFrontend.DeliversReplyAt pc crypto fst ftr (h, src, c)) :
    c < (fst'.nodes[src]!.get!).notified ∨
    ∃ r, ((fst'.nodes[src]!.get!).replies.getD c Dafny.Map.empty).get? h = some r := by
  rw [hN src hs]
  rcases ftr with ⟨⟨g⟩ | ⟨d, fctx, fl⟩, fabs⟩
  · exact hd.elim
  obtain ⟨hd1, hd2⟩ := hd
  simp only at hd1
  subst hd1
  obtain ⟨-, -, d3⟩ := fe_next_dest pc crypto fst d fctx fl fabs (fst.nodes[d]!.get!)
  cases fl with
  | timeout t => exact hd2.elim
  | interrupt => exact hd2.elim
  | message cr sm m p =>
  obtain ⟨r1, n1, -⟩ := d3 id
  rw [r1, n1]
  obtain ⟨r, hr⟩ := hd2
  have hrd : AbstractFrontend.readingOf pc fst.extra.priv (EnumeratedNetwork.transitionEvent
      crypto (.local_ d fctx (.message cr sm m p))) = some (h, d, c, r) := hr
  rw [hrd]
  rcases collect_records fst.extra.params.replicas d _ _ _ h c r hc hsub hn with a | b
  · exact Or.inl (lt_of_eq_of_lt hc.symm a)
  · exact Or.inr ⟨r, b⟩

theorem rr_keep (hX : fst'.extra = AbstractFrontend.nextBase pc crypto fst ftr)
    (k : NodeID × NodeID × Counter) (hk : ∃ node, HonestNode fst.nodes k.2.1 node)
    (hm : Dafny.IMap.Mem fst.extra.replyreach k)
    (hnd : ¬ AbstractFrontend.DeliversReplyAt pc crypto fst ftr k) :
    Dafny.IMap.Mem fst'.extra.replyreach k := by
  rw [hX]
  unfold AbstractFrontend.nextBase
  split
  · exact hm
  · split_ifs
    all_goals first
      | exact hm
      | (by_contra hn; exact hnd (fe_disarm pc crypto fst ftr k hk hm hn))

theorem request_rearms_fe (hX : fst'.extra = AbstractFrontend.nextBase pc crypto fst ftr)
    (src c h : Nat) (hst : fst.stable = true)
    (hs : ∃ node, HonestNode fst.nodes src node)
    (hkept : ∃ r, (((fst.nodes[h]!.get!).kept.getD src Dafny.Map.empty).get? c) = some r)
    (hF : AbstractFrontend.FairHelper pc crypto (.requestF src c h) fst ftr)
    (hen : AbstractFrontend.RequestEnabled fst ftr src c h) :
    Dafny.IMap.Mem fst'.extra.replyreach (h, src, c) ∨
      AbstractFrontend.DeliversReplyAt pc crypto fst ftr (h, src, c) := by
  have hF' := hF hen
  obtain ⟨-, dn, -, hdn, -⟩ := hen
  obtain ⟨r0, hr0⟩ := hkept
  rcases ftr with ⟨⟨g⟩ | ⟨d, fctx, fl⟩, fabs⟩
  · exact hF'.elim
  cases fl with
  | timeout _ => exact hF'.elim
  | interrupt => exact hF'.elim
  | message cr sr msg ps =>
  simp only [EnumeratedNetwork.transitionEvent] at hF'
  obtain ⟨hfd, proof, hreq⟩ := hF'
  subst hfd
  rw [hX]
  unfold AbstractFrontend.nextBase
  simp only [show ∃ node, HonestNode fst.nodes d node from ⟨dn, hdn⟩, not_true_eq_false,
    ↓reduceIte]
  apply fe_arm pc crypto fst _ (d, src, c) hs hst
  unfold AbstractFrontend.SendsReply
  refine ⟨rfl, ?_, trivial, Or.inr ⟨r0, ?_⟩⟩
  · obtain ⟨n, hn⟩ := hs; exact hn.lt
  · unfold AbstractFrontend.rereplyOf
    simp only [EnumeratedNetwork.transitionEvent]
    rw [hreq]
    simp only [hr0, Option.map_some]

end FEReply

theorem honest_exists {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) (hs : HonestSuper st) : ∃ h, SHonest st h := by
  replace hs := hs.1
  unfold Quorum.supermajority at hs
  simp only [Partition.count, List.count, List.countP_map, decide_eq_true_eq] at hs
  rw [countP_range_getElem!] at hs
  simp only [Function.comp_def, beq_true, sSt_nodes_length] at hs
  have hc : (List.range (rDir st).size).countP (fun _ => true) = (rDir st).size := by
    simp
  obtain ⟨i, hi, -, h2⟩ := range_countP_meet (rDir st).size (fun _ => true)
    (fun i => ((sSt st).nodes[i]!).isSome) (by omega)
  exact ⟨i, hi, h2⟩

theorem kept_at {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result)
    (src h : NodeID) (c : Nat)
    (hK : KeptOk st) (hh : SHonest st h) (hs : src < st.nodes.length)
    (hrep : RepliedC st (toF st h) src c)
    (hexec : ∀ k r, (toF st h, src, k, r) ∈ st.extra.first.replied → k < eAt st src h)
    (hbound : eAt st src h ≤ c + st.extra.first.params.allotment) :
    ∃ r, (((feN st (toF st h)).kept.getD src Dafny.Map.empty).get? c) = some r := by
  obtain ⟨r, hr⟩ := hrep
  rcases hK (toF st h) (honestAt_toF st h hh) src c r hr (by rw [fSt_length]; exact hs)
    with a | ⟨k', r', hm, hle⟩
  · exact Option.isSome_iff_exists.1 a
  · have := hexec k' r' hm
    have hle' : c + st.extra.first.params.allotment ≤ k' := hle
    nat_unab
    omega

theorem unheard_ne {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result)
    (src : NodeID) (c : Nat)
    (hC : CollectorOk st) (hsup : HonestSuper st)
    (hsub : ZeroExtensionRanks.Sub (rDir st) (nDir st)) (hs : HonestAt st src)
    (hc : (feN st src).notified = c)
    (hagree : ∀ i1 i2 r1 r2, SHonest st i1 → SHonest st i2 →
      (toF st i1, src, c, r1) ∈ st.extra.first.replied →
      (toF st i2, src, c, r2) ∈ st.extra.first.replied → r1 = r2) :
    unheard st src c ≠ ∅ := by
  intro hU
  obtain ⟨hw, -, hsnd⟩ := hC src hs
  change FrontendAPI.winner (repsOf st) _ = none at hw
  have hw' : FrontendAPI.winner (repsOf st) ((feN st src).replies.getD c Dafny.Map.empty) = none := by
    rw [← hc]; exact hw
  set m := (feN st src).replies.getD c Dafny.Map.empty with hm
  have hheard : ∀ i, SHonest st i → ∃ r, m.get? (toF st i) = some r := by
    intro i hi
    by_contra hn
    push Not at hn
    have : i ∈ unheard st src c := by
      simp only [unheard, Finset.mem_filter, Finset.mem_range]
      refine ⟨hi.1, hi.2, ?_⟩
      cases hg : m.get? (toF st i) with
      | none => rfl
      | some r => exact absurd hg (hn r)
    rw [hU] at this; exact absurd this (Finset.notMem_empty _)
  obtain ⟨i0, hi0⟩ := honest_exists st hsup
  obtain ⟨r0, hr0⟩ := hheard i0 hi0
  have hall : ∀ i, SHonest st i → m.get? (toF st i) = some r0 := by
    intro i hi
    obtain ⟨r, hr⟩ := hheard i hi
    have e := hagree i i0 r r0 hi hi0 (hsnd c _ r hr (honestAt_toF st i hi))
      (hsnd c _ r0 hr0 (honestAt_toF st i0 hi0))
    rw [hr, e]
  obtain ⟨hsm, hR⟩ := hsup
  have hnd : (repsOf st).Nodup := by rw [hR]; exact List.nodup_range.filter _
  have hA : FrontendAPI.countFor (repsOf st) m r0 =
      ((repsOf st).toFinset.filter (fun j => (m.get? j == some r0) = true)).card := by
    unfold FrontendAPI.countFor
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _),
      List.toFinset_filter]
  have hS : (repsOf st).toFinset.card = (repsOf st).length :=
    List.toFinset_card_of_nodup hnd
  have hH : Partition.count ((sSt st).nodes.map Option.isSome) =
      ((Finset.range (rDir st).size).filter
        (fun i => ((sSt st).nodes[i]!).isSome = true)).card := by
    simp only [Partition.count, List.count, List.countP_map]
    rw [countP_range_getElem!, sSt_nodes_length, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
      List.toFinset_filter]
    congr 1
    ext i
    simp
  have himg : ((Finset.range (rDir st).size).filter
      (fun i => ((sSt st).nodes[i]!).isSome = true)).image (toF st) ⊆
      (repsOf st).toFinset.filter (fun j => (m.get? j == some r0) = true) := by
    intro j hj
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨i, ⟨hi, hsi⟩, rfl⟩ := hj
    rw [Finset.mem_filter, List.mem_toFinset, hR, List.mem_filter, List.mem_range]
    refine ⟨⟨(honestAt_toF st i ⟨hi, hsi⟩).1, by rw [toM_toF hsub hi]; rfl⟩, ?_⟩
    rw [hall i ⟨hi, hsi⟩]
    simp
  have hcard_img : (((Finset.range (rDir st).size).filter
      (fun i => ((sSt st).nodes[i]!).isSome = true)).image (toF st)).card =
      ((Finset.range (rDir st).size).filter
        (fun i => ((sSt st).nodes[i]!).isSome = true)).card := by
    apply Finset.card_image_of_injOn
    intro i hi i' hi' he
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hi'
    exact ZeroExtensionRanks.toFull_inj hsub hi.1 hi'.1 he
  have hSle : (repsOf st).toFinset.card ≤ (rDir st).size := by
    have : (repsOf st).toFinset ⊆ (Finset.range (rDir st).size).image (toF st) := by
      intro j hj
      rw [List.mem_toFinset, hR, List.mem_filter, List.mem_range] at hj
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hj.2
      obtain ⟨hi1, -, he⟩ := ZeroExtensionRanks.toMember_some hi
      exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi1, he⟩
    exact (Finset.card_le_card this).trans (Finset.card_image_le.trans
      (Finset.card_range _).le)
  have hcount := Finset.card_le_card himg
  rw [hcard_img] at hcount
  have hsmin : Quorum.superminority (repsOf st).length
      (FrontendAPI.countFor (repsOf st) m r0) = true := by
    unfold Quorum.supermajority at hsm
    unfold Quorum.superminority
    rw [hH] at hsm
    rw [hA]
    simp only [decide_eq_true_eq] at hsm ⊢
    omega
  have hmem0 : toF st i0 ∈ repsOf st := by
    rw [hR, List.mem_filter, List.mem_range]
    exact ⟨(honestAt_toF st i0 hi0).1, by rw [toM_toF hsub hi0.1]; rfl⟩
  apply absurd hw'
  unfold FrontendAPI.winner
  intro hn
  rw [List.findSome?_eq_none_iff] at hn
  have := hn _ hmem0
  rw [hr0] at this
  simp only [hsmin, ↓reduceIte] at this
  cases this

noncomputable def yBit {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) (src : NodeID) (c : Nat) : Nat :=
  if Dafny.IMap.Mem st.extra.first.replyreach
      (toF st (leastOf (unheard st src c)), src, c) then 0
  else 1

noncomputable def replyTask {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) (src : NodeID) (c : Nat) : AbstractFrontend.Task :=
  if Dafny.IMap.Mem st.extra.first.replyreach
      (toF st (leastOf (unheard st src c)), src, c) then
    .replyF (toF st (leastOf (unheard st src c))) src c
  else .requestF src c (toF st (leastOf (unheard st src c)))

theorem reply_step {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Operation] [DecidableEq A.Machine] [DecidableEq A.Result]
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (src : NodeID) (c : Nat) (hC : CollectorOk st) (hst : st.stable = true)
    (hs : HonestAt st src)
    (hc : (feN st src).notified = c)
    (hc' : (feN (nextState A pcall0 cparams crypto codec st tr qy) src).notified = c)
    (hsub : c < (feN st src).submitted) (hlow : (feN st src).low ≤ c)
    (hkept : ∀ h, SHonest st h →
      ∃ r, (((feN st (toF st h)).kept.getD src Dafny.Map.empty).get? c) = some r)
    (hreps : ∀ i, SHonest st i → toF st i ∈ (fSt st).extra.params.replicas)
    (hU : unheard st src c ≠ ∅) :
    let st' := nextState A pcall0 cparams crypto codec st tr qy
    (unheard st' src c).card < (unheard st src c).card ∨
    ((unheard st' src c).card = (unheard st src c).card ∧ yBit st' src c < yBit st src c) ∨
    ((unheard st' src c).card = (unheard st src c).card ∧ yBit st' src c = yBit st src c ∧
      replyTask st' src c = replyTask st src c ∧
      ¬ AbstractFrontend.Fair (fepCall pcall0 codec) crypto (replyTask st src c) (fSt st)
        (fTr A pcall0 cparams crypto codec st tr qy)) := by
  intro st'
  obtain ⟨hX, hN⟩ := fe_step_any A pcall0 cparams crypto codec st tr qy
  obtain ⟨-, -, -, hrd, -, hF⟩ := nextState_zdirs A pcall0 cparams crypto codec st tr qy
  have hsm := sSt_isSome_step A pcall0 cparams crypto codec st tr qy
  have hsubU : unheard st' src c ⊆ unheard st src c := by
    intro x hx
    simp only [unheard, Finset.mem_filter, Finset.mem_range] at hx ⊢
    obtain ⟨hx1, hx2, hx3⟩ := hx
    simp only [st', hrd, hsm, hF] at hx1 hx2 hx3
    refine ⟨hx1, hx2, ?_⟩
    by_contra hne
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hne
    have := heard_kept_fe (fepCall pcall0 codec) crypto (fSt st) (fSt st') _ (HonestAt st)
      hN hC src c hs hc hc' _ r hr
    have e : (fSt st').nodes[src]!.get! = feN st' src := rfl
    rw [e, hx3] at this; cases this
  rcases Nat.lt_or_ge (unheard st' src c).card (unheard st src c).card with hlt | hge
  · exact Or.inl hlt
  have hUeq : unheard st' src c = unheard st src c :=
    Finset.eq_of_subset_of_card_le hsubU hge
  have hUne : (unheard st src c).Nonempty := Finset.nonempty_iff_ne_empty.2 hU
  obtain ⟨hhU, -⟩ := leastOf_spec _ hUne
  set i := leastOf (unheard st src c) with hidef
  have hhU' : i ∈ unheard st' src c := hUeq ▸ hhU
  have hhU0 := hhU
  simp only [unheard, Finset.mem_filter, Finset.mem_range] at hhU0 hhU'
  obtain ⟨hh1, hh2, hhn⟩ := hhU0
  obtain ⟨-, -, hhn'⟩ := hhU'
  simp only [st', hF] at hhn'
  have hhh : SHonest st i := ⟨hh1, hh2⟩
  set h := toF st i with hhdef
  have hhN : HonestAt st h := honestAt_toF st i hhh
  have hsF : ∃ node, HonestNode (fSt st).nodes src node := ⟨_, fe_honestN st src hs⟩
  have hnd : ¬ AbstractFrontend.DeliversReplyAt (fepCall pcall0 codec) crypto
      (fSt st) (fTr A pcall0 cparams crypto codec st tr qy) (h, src, c) := by
    intro hd
    rcases delivered_heard_fe (fepCall pcall0 codec) crypto (fSt st) (fSt st') _
        (HonestAt st) hN src h c hs hc hsub hhn hd with a | ⟨r, b⟩
    · have e : (fSt st').nodes[src]!.get! = feN st' src := rfl
      rw [e, hc'] at a; exact lt_irrefl _ a
    · have e : (fSt st').nodes[src]!.get! = feN st' src := rfl
      rw [e, hhn'] at b; cases b
  have hy : ∀ S : State P1 P3 P5 A.Machine A.Result, unheard S src c = unheard st src c →
      toF S = toF st →
      yBit S src c = (if Dafny.IMap.Mem S.extra.first.replyreach (h, src, c) then 0 else 1) ∧
      replyTask S src c = (if Dafny.IMap.Mem S.extra.first.replyreach (h, src, c) then
        .replyF h src c else .requestF src c h) := by
    intro S hS hSF
    refine ⟨?_, ?_⟩ <;> simp only [yBit, replyTask, hS, hSF, ← hidef, ← hhdef]
  obtain ⟨y1, t1⟩ := hy st rfl rfl
  obtain ⟨y2, t2⟩ := hy st' hUeq hF
  right
  rw [y1, y2, t1, t2, hUeq]
  by_cases hA : Dafny.IMap.Mem st.extra.first.replyreach (h, src, c)
  ·
    have hA' : Dafny.IMap.Mem st'.extra.first.replyreach (h, src, c) :=
      rr_keep (fepCall pcall0 codec) crypto (fSt st) (fSt st') _ hX (h, src, c) hsF hA hnd
    right
    simp only [hA, hA', ↓reduceIte, true_and]
    intro hf
    apply hnd
    have hRE : AbstractFrontend.ReplyEnabled (fSt st) h src c :=
      ⟨⟨_, fe_honestN st h hhN⟩, hsF, hA, hst⟩
    have hF0 := hf hRE
    unfold AbstractFrontend.DeliversReplyAt
    revert hF0
    cases (fTr A pcall0 cparams crypto codec st tr qy).base with
    | global g => intro hF0; exact hF0.elim
    | local_ d dctx dl =>
      cases dl with
      | message cr sr msg ps => intro hF0; exact ⟨hF0.1, hF0.2⟩
      | _ => intro hF0; exact hF0.elim
  · by_cases hA' : Dafny.IMap.Mem st'.extra.first.replyreach (h, src, c)
    · left
      simp only [hA, hA', ↓reduceIte, true_and]
      exact Nat.zero_lt_one
    right
    simp only [hA, hA', ↓reduceIte, true_and]
    intro hf
    have hRE : AbstractFrontend.RequestEnabled (fSt st)
        (fTr A pcall0 cparams crypto codec st tr qy) src c h :=
      ⟨_, _, fe_honestN st src hs, fe_honestN st h hhN, hsub, Nat.le_of_eq hc, hlow, hst,
        hreps i hhh⟩
    rcases request_rearms_fe (fepCall pcall0 codec) crypto (fSt st) (fSt st') _ hX src c h
      hst hsF (hkept i hhh) hf hRE with a | b
    · exact hA' a
    · exact hnd b

end ReplicationServiceRestriction
