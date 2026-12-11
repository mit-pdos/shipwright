import ABC.Consensus.Edge.Safety

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.ConsensusRestriction

theorem sum_map_le (l : List Nat) (f g : Nat → Nat)
    (h : ∀ j ∈ l, g j ≤ f j) : (l.map g).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun j hj => h j (by simp [hj]))
    omega

theorem sum_map_lt (l : List Nat) (f g : Nat → Nat)
    (h : ∀ j ∈ l, g j ≤ f j) (j : Nat) (hj : j ∈ l) (hlt : g j < f j) :
    (l.map g).sum < (l.map f).sum := by
  induction l with
  | nil => simp at hj
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := sum_map_le l f g (fun j hj => h j (by simp [hj]))
    rcases List.mem_cons.mp hj with rfl | hj'
    · omega
    · have h3 := ih (fun j hj => h j (by simp [hj])) hj'
      omega

theorem weight_at (st : State) (j : Nat) (x : CSig.Node)
    (h : HonestNode st.nodes j x) :
    weight st j = if x.first.recorded = none then 2
      else if x.second.submitted = none then 1 else 0 := by
  unfold weight
  rw [show st.nodes[j]? = some (some x) from h]

theorem weight_mono {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State) (tr : Transition Nonce)
    (qy : Option Query) (j : Nat) :
    weight (cnext crypto codec pc st tr qy) j ≤ weight st j := by
  cases hj : st.nodes[j]? with
  | none =>
    unfold weight
    rw [cnext_getElem?, hj]
    simp
  | some o =>
    cases o with
    | none =>
      unfold weight
      rw [cnext_getElem?, hj]
      simp
    | some x =>
      rw [weight_at st j x hj,
        weight_at _ j _ (cnext_honestNode_of crypto codec pc st tr qy j x hj)]
      have hr : ∀ v, x.first.recorded = some v →
          (stepNode crypto codec st tr qy j x).first.recorded = some v :=
        fun v h => dissem_recorded_mono _ _ _ _ v h
      have hs : ∀ v, x.second.submitted = some v →
          (stepNode crypto codec st tr qy j x).second.submitted = some v :=
        fun v h => AbstractAC.stepNode_submitted_mono _ _ _ _ _ v h
      cases h1 : x.first.recorded with
      | none => split_ifs <;> simp_all
      | some r =>
        rw [hr r h1]
        cases h2 : x.second.submitted with
        | none => simp only [reduceCtorEq, ↓reduceIte]; split_ifs <;> omega
        | some w => rw [hs w h2]

theorem weight_eq {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State) (tr : Transition Nonce)
    (qy : Option Query)
    (h : total (cnext crypto codec pc st tr qy) = total st) :
    weight (cnext crypto codec pc st tr qy) = weight st := by
  funext j
  by_cases hj : j < st.nodes.length
  · by_contra hne
    have hlt : weight (cnext crypto codec pc st tr qy) j < weight st j :=
      lt_of_le_of_ne (weight_mono crypto codec pc st tr qy j) hne
    have := sum_map_lt (List.range st.nodes.length) (weight st)
      (weight (cnext crypto codec pc st tr qy))
      (fun j _ => weight_mono crypto codec pc st tr qy j) j
      (List.mem_range.mpr hj) hlt
    unfold total at h
    rw [cnext_length] at h
    omega
  · have h1 : st.nodes[j]? = none := List.getElem?_eq_none (by omega)
    unfold weight
    rw [cnext_getElem?, h1]
    rfl

theorem weight_two (st : State) (j : Nat) (h : weight st j = 2) :
    ∃ x, HonestNode st.nodes j x ∧ x.first.recorded = none := by
  unfold weight at h
  split at h
  · rename_i x hx
    refine ⟨x, hx, ?_⟩
    split_ifs at h with h1 h2 <;>
      first | exact h1 | exact absurd h (by decide)
  · cases h

theorem weight_one (st : State) (j : Nat) (h : weight st j = 1) :
    ∃ x, HonestNode st.nodes j x ∧ x.first.recorded.isSome = true ∧
      x.second.submitted = none := by
  unfold weight at h
  split at h
  · rename_i x hx
    refine ⟨x, hx, ?_⟩
    split_ifs at h with h1 h2 <;>
      first | exact absurd h (by decide) |
        exact ⟨Option.isSome_iff_ne_none.mpr h1, h2⟩
  · cases h

theorem honest_submitted {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (hI : Invar crypto codec st)
    (hl : AbstractDissem.HonestLeader (state1 st)) (p : ByteArray)
    (hp : st.extra.first.proposal = some p)
    (hall : ∀ j x, HonestNode st.nodes j x → x.second.submitted.isSome = true) :
    AbstractAC.submitters (nodes2 st) p = AbstractAC.honest (nodes2 st) := by
  unfold AbstractAC.submitters AbstractAC.honest
  apply Finset.filter_congr
  intro j _
  constructor
  · rintro ⟨y, hy, -⟩
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := honestNode_of_second hy
    refine ⟨x.second, hy, ?_⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hall j x hx)
    have hr := hI.submitted_recorded j x hx w hw
    have hpw : st.extra.first.proposal = some w :=
      hI.dissem j x.first (honestNode_first hx) w hr hl
    rw [hp] at hpw
    cases hpw
    exact hw

theorem decides_of_ac {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State) (tr : Transition Nonce)
    (qy : Option Query) (hI : Invar crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) st tr.base qy)
    (i : NodeID) (x : CSig.Node) (hx : HonestNode st.nodes i x)
    (hch : postAC crypto codec st tr qy i x.second ≠ x.second) :
    AbstractConsensus.nextNode (interp codec st)
        { base := tr.base, abs := interpretTransition crypto codec st tr qy }
        i (absNode x) = absNode (stepNode crypto codec st tr qy i x) := by
  rcases hb : tr.base with g | ⟨d, ctx, l⟩
  · exfalso
    apply hch
    unfold postAC
    rw [acStep_global crypto codec st tr qy g hb]
    rfl
  · rw [← hb]
    exact (node_step crypto codec pc st tr qy hI hqv i x hx d ctx l hb).symm

theorem task_core {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (atask : AbstractConsensus.Task)
    (st : State) (tr : Transition Nonce) (qy : Option Query)
    (hI : Invar crypto codec st) (hqv : ProofBuilder.QueryValidity crypto codec
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) st tr.base qy) :
    AbstractConsensus.Fair atask (interp codec st)
        { base := tr.base, abs := interpretTransition crypto codec st tr qy } ∨
      Orders.Nat_ (measure_ codec atask (cnext crypto codec pc st tr qy)).1
        (measure_ codec atask st).1 ∨
      (¬ProofBuilder.Fair ((cvx (Nonce := Nonce)).Fair crypto codec pc)
          (measure_ codec atask st).2 st (restricted crypto codec tr qy) ∧
        (measure_ codec atask st).1 =
          (measure_ codec atask (cnext crypto codec pc st tr qy)).1 ∧
        (measure_ codec atask st).2 =
          (measure_ codec atask (cnext crypto codec pc st tr qy)).2) := by
  cases atask with
  | notifyF i =>
    by_cases hE : AbstractConsensus.NotifyEnabled (interp codec st) i
    swap
    · exact Or.inl (fun h => absurd h hE)
    obtain ⟨node, hnode, hdec, hnot⟩ := hE
    obtain ⟨x, hx, rfl⟩ := honestNode_of_abs hnode
    have hEn : AbstractAC.NotifyEnabled (nodes2 st) i :=
      ⟨x.second, honestNode_second hx, hdec, hnot⟩
    by_cases hN : AbstractAC.Notifies crypto.threshold (nodes2 st)
        (acStep crypto codec st tr qy) i
    · left
      intro _
      obtain ⟨y, hy, hyn⟩ := hN
      obtain rfl := HonestNode.unique hy (honestNode_second hx)
      have hyn' : (postAC crypto codec st tr qy i x.second).notified = true :=
        hyn
      have hch : postAC crypto codec st tr qy i x.second ≠ x.second := by
        intro h
        rw [h] at hyn'
        have : x.second.notified = false := hnot
        rw [this] at hyn'
        cases hyn'
      refine ⟨absNode x, honestNode_abs hx, ?_⟩
      rw [decides_of_ac crypto codec pc st tr qy hI hqv i x hx hch]
      exact hyn'
    · right; right
      exact ⟨fun h => hN (h hEn), rfl, rfl⟩
  | decideF i =>
    by_cases hE : AbstractConsensus.DecideEnabled (interp codec st) i
    swap
    · exact Or.inl (fun h => absurd h hE)
    obtain ⟨hl, hprop, hquor, node, hnode, hdec⟩ := hE
    obtain ⟨x, hx, rfl⟩ := honestNode_of_abs hnode
    have hl1 := (honestLeader_iff codec st).1 hl
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hprop
    have hp' : st.extra.first.proposal = some p := hp
    have hle := sum_map_le (List.range st.nodes.length) (weight st)
      (weight (cnext crypto codec pc st tr qy))
      (fun j _ => weight_mono crypto codec pc st tr qy j)
    by_cases hlt : total (cnext crypto codec pc st tr qy) < total st
    · right; left
      exact hlt
    have heq : total (cnext crypto codec pc st tr qy) = total st := by
      unfold total at hlt ⊢
      rw [cnext_length] at hlt ⊢
      omega
    have hw := weight_eq crypto codec pc st tr qy heq
    have hm : measure_ codec (.decideF i) (cnext crypto codec pc st tr qy) =
        measure_ codec (.decideF i) st := by
      simp only [measure_, hw, heq]
      rw [cnext_length]
    rw [hm]
    have hw' : ∀ j, weight (cnext crypto codec pc st tr qy) j = weight st j :=
      fun j => congrFun hw j
    have hx' := honestNode_iff_getElem!.1 hx
    cases h2 : (List.range st.nodes.length).find? (fun j => weight st j == 2)
      with
    | some j =>
      have hj : weight st j = 2 := by
        have := List.find?_some h2
        simpa using this
      obtain ⟨xj, hxj, hrec⟩ := weight_two st j hj
      have hpick : pick st.nodes.length (weight st) i =
          .extraF (.first (.recordF j)) := by
        simp only [pick, h2]
      have hEn : AbstractDissem.RecordEnabled (state1 st) j :=
        ⟨hl1, by show st.extra.first.proposal.isSome = true; rw [hp']; rfl,
          xj.first, honestNode_first hxj, hrec⟩
      have hR : ¬AbstractDissem.Records (state1 st)
          (child1 crypto codec st tr qy) j := by
        rintro ⟨y, hy, hyr⟩
        obtain rfl := HonestNode.unique hy (honestNode_first hxj)
        have h1 := weight_at _ j _
          (cnext_honestNode_of crypto codec pc st tr qy j xj hxj)
        rw [hw', hj] at h1
        have h3 : (stepNode crypto codec st tr qy j xj).first.recorded ≠ none :=
          by
            intro h
            have : (stepNode crypto codec st tr qy j xj).first.recorded.isSome
                = true := hyr
            rw [h] at this
            cases this
        simp only [h3, ↓reduceIte] at h1
        split_ifs at h1
        exact absurd h1 (by decide)
      right; right
      refine ⟨?_, rfl, rfl⟩
      change ¬ProofBuilder.Fair _ (pick st.nodes.length (weight st) i) st _
      rw [hpick]
      exact fun h => hR (h hEn)
    | none =>
    have hn2 : ∀ j, j < st.nodes.length → weight st j ≠ 2 := by
      intro j hj h
      have := List.find?_eq_none.mp h2 j (List.mem_range.mpr hj)
      simp [h] at this
    cases h1 : (List.range st.nodes.length).find? (fun j => weight st j == 1)
      with
    | some j =>
      have hj : weight st j = 1 := by
        have := List.find?_some h1
        simpa using this
      obtain ⟨xj, hxj, hrec, hsub⟩ := weight_one st j hj
      have hpick : pick st.nodes.length (weight st) i =
          .extraF (.first (.notifyF j)) := by
        simp only [pick, h2, h1]
      have hnf : xj.first.notified = false := by
        cases h : xj.first.notified with
        | false => rfl
        | true =>
          have := hI.notified_submitted j xj hxj h
          rw [hsub] at this
          cases this
      have hEn : AbstractDissem.NotifyEnabled (state1 st) j :=
        ⟨xj.first, honestNode_first hxj, hrec, hnf⟩
      have hN : ¬AbstractDissem.Notifies (state1 st)
          (child1 crypto codec st tr qy) j := by
        rintro ⟨y, hy, hyn⟩
        obtain rfl := HonestNode.unique hy (honestNode_first hxj)
        have hI' := invar_next crypto codec pc st tr qy hI hqv
        have hxj' := cnext_honestNode_of crypto codec pc st tr qy j xj hxj
        have hs' := hI'.notified_submitted j _ hxj' hyn
        have h3 := weight_at _ j _ hxj'
        rw [hw', hj] at h3
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hrec
        have hr' : (stepNode crypto codec st tr qy j xj).first.recorded =
            some r := dissem_recorded_mono _ _ _ _ r hr
        rw [hr'] at h3
        obtain ⟨w, hw2⟩ := Option.isSome_iff_exists.mp hs'
        rw [hw2] at h3
        simp at h3
      right; right
      refine ⟨?_, rfl, rfl⟩
      change ¬ProofBuilder.Fair _ (pick st.nodes.length (weight st) i) st _
      rw [hpick]
      exact fun h => hN (h hEn)
    | none =>
      have hn1 : ∀ j, j < st.nodes.length → weight st j ≠ 1 := by
        intro j hj h
        have := List.find?_eq_none.mp h1 j (List.mem_range.mpr hj)
        simp [h] at this
      have hpick : pick st.nodes.length (weight st) i =
          .extraF (.second (.confirmF i)) := by
        simp only [pick, h2, h1]
      have hall : ∀ j y, HonestNode st.nodes j y →
          y.second.submitted.isSome = true := by
        intro j y hy
        have hjl := HonestNode.lt hy
        have hwj := weight_at st j y hy
        cases hr : y.first.recorded with
        | none =>
          rw [hr] at hwj
          exact absurd hwj.symm (fun h => hn2 j hjl h.symm)
        | some r =>
          cases hs : y.second.submitted with
          | none =>
            rw [hr, hs] at hwj
            simp only [reduceCtorEq, ↓reduceIte] at hwj
            exact absurd hwj (hn1 j hjl)
          | some w => rfl
      have hsubm := honest_submitted crypto codec st hI hl1 p hp' hall
      have hxp : x.second.submitted = some p := by
        obtain ⟨w, hw2⟩ := Option.isSome_iff_exists.mp (hall i x hx)
        have hr := hI.submitted_recorded i x hx w hw2
        have hpw : st.extra.first.proposal = some w :=
          hI.dissem i x.first (honestNode_first hx) w hr hl1
        rw [hp'] at hpw
        cases hpw
        exact hw2
      have hEnC : AbstractAC.ConfirmEnabled (nodes2 st) i := by
        refine ⟨x.second, p, honestNode_second hx, hxp, hdec, ?_⟩
        rw [hsubm, honest_eq codec st, nodes2_length, ← interp_length codec st]
        exact hquor
      by_cases hC : AbstractAC.Confirms crypto.threshold (nodes2 st)
          (acStep crypto codec st tr qy) i
      · left
        intro _
        obtain ⟨y, hy, hyc⟩ := hC
        obtain rfl := HonestNode.unique hy (honestNode_second hx)
        have hyc' : (postAC crypto codec st tr qy i x.second).confirmed.isSome
            = true := hyc
        have hch : postAC crypto codec st tr qy i x.second ≠ x.second := by
          intro h
          rw [h] at hyc'
          have : x.second.confirmed = none := hdec
          rw [this] at hyc'
          cases hyc'
        refine ⟨absNode x, honestNode_abs hx, ?_⟩
        rw [decides_of_ac crypto codec pc st tr qy hI hqv i x hx hch]
        exact hyc'
      · right; right
        refine ⟨?_, rfl, rfl⟩
        change ¬ProofBuilder.Fair _ (pick st.nodes.length (weight st) i) st _
        rw [hpick]
        exact fun h => hC (h hEnC)

end Async.ConsensusRestriction
