import Lib4.ReplicatedLogService.GoodAdmit

open Runtime (NodeID Event)
open ProtocolDefinitions (SeqNum ViewProof Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep

namespace ReplicatedLogServiceRestriction

theorem good_release_inflight_aux (node : AbstractCoreReq.Node)
    (keys : List CoreAPI.Key) :
    ∀ k, k ∈ (AbstractCoreReq.release node keys).inflight →
      k ∈ node.inflight := by
  induction keys generalizing node with
  | nil => intro k hk; rw [AbstractCoreReq.release] at hk; simpa using hk
  | cons x xs ih =>
    intro k hk
    rw [AbstractCoreReq.release] at hk
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_one, List.tail_cons] at hk
    have := ih _ k hk
    unfold AbstractCoreReq.releaseKey at this
    split at this
    · simp only [Dafny.Map.mem_erase] at this; exact this.2
    · exact this

theorem good_ops_inflight {Nonce : Type}
    (pcall : AbstractCoreReq.PrivateCall)
    (node : AbstractCoreReq.Node)
    (tr : AbstractCoreReq.Transition Nonce) (k : CoreAPI.Key) :
    (∀ params size expected wellformed oc now,
      k ∈ (AbstractCoreReq.admit_ params node size expected
        wellformed oc now).inflight → k ∈ node.inflight) ∧ (∀ evt now,
      k ∈ (AbstractCoreReq.learn pcall node tr evt now).inflight →
      k ∈ node.inflight) ∧
    (∀ entered voting,
      k ∈ (AbstractCoreReq.track node entered voting).inflight →
      k ∈ node.inflight) ∧
    (∀ cert now, k ∈ (AbstractCoreReq.adopt node cert now).inflight →
        k ∈ node.inflight) := by
  have hAdopt :
      ∀ cert now, k ∈ (AbstractCoreReq.adopt node cert now).inflight →
      k ∈ node.inflight := by
    intro cert now h
    unfold AbstractCoreReq.adopt at h
    split at h
    · split at h
      · simp [Dafny.Map.empty] at h
      · exact h
    · exact h
  refine ⟨?_, ?_, ?_, hAdopt⟩
  · intro params size expected wellformed oc now h
    unfold AbstractCoreReq.admit_ at h
    split at h
    · split at h <;> exact h
    · exact h
  · intro evt now h
    unfold AbstractCoreReq.learn at h
    split at h
    · split at h
      · exact hAdopt _ _ h
      · exact h
    · exact h
  · intro entered voting h
    unfold AbstractCoreReq.track at h
    dsimp only at h
    repeat' (split at h)
    all_goals exact h

private theorem adopt_repro_pairwise (log : LogAPI.Query)
    (merged : SummaryCodec.Merged) (num limit : SeqNum) (woken : SeqNum → Bool)
    (epoch : Nat) (cert : ViewProof) :
    (∀ p, p ∈ ReplicatedLogServiceImplementation.reproposals log merged num
      limit woken epoch cert → p.1 ≥ num) ∧
    (ReplicatedLogServiceImplementation.reproposals log merged num limit woken
      epoch cert).Pairwise (fun a b => a.1 < b.1) := by
  rw [ReplicatedLogServiceImplementation.reproposals]
  split
  · simp
  next hlt =>
    obtain ⟨ih1, ih2⟩ :=
        adopt_repro_pairwise log merged (num + 1) limit woken epoch cert
    have hhere : ∀ (here : List LogAPI.Proposal), (∀ p, p ∈ here → p.1 = num) →
        (∀ p, p ∈ here ++ ReplicatedLogServiceImplementation.reproposals log
          merged (num + 1) limit woken epoch cert → p.1 ≥ num) ∧
        here.Pairwise (fun a b => a.1 < b.1) →
        (here ++ ReplicatedLogServiceImplementation.reproposals log merged
          (num + 1) limit woken
          epoch cert).Pairwise (fun a b => a.1 < b.1) := by
      intro here hh _
      rw [List.pairwise_append]
      refine ⟨‹_ ∧ _›.2, ih2, ?_⟩
      intro a ha b hb
      rw [hh a ha]; exact ih1 b hb
    have hhere1 : ∀ (here : List LogAPI.Proposal), (∀ p, p ∈ here → p.1 = num) →
        here.Pairwise (fun a b => a.1 < b.1) →
        (∀ p, p ∈ here ++ ReplicatedLogServiceImplementation.reproposals log
          merged (num + 1) limit woken epoch cert → p.1 ≥ num) ∧
        (here ++ ReplicatedLogServiceImplementation.reproposals log merged
          (num + 1) limit woken
          epoch cert).Pairwise (fun a b => a.1 < b.1) := by
      intro here hh hpw
      have h1 : ∀ p, p ∈ here ++
          ReplicatedLogServiceImplementation.reproposals log merged
          (num + 1) limit woken epoch cert → p.1 ≥ num := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact (hh p hp).ge
        · exact Nat.le_of_succ_le (ih1 p hp)
      exact ⟨h1, hhere here hh ⟨h1, hpw⟩⟩
    apply hhere1
    · intro p hp
      split at hp
      · dsimp only at hp
        split at hp
        · simp at hp; rw [hp]
        · simp at hp
      · simp at hp
    · split
      · dsimp only
        split <;> simp
      · simp
termination_by merged.hi - num
decreasing_by unfold SeqNum at *; omega

private theorem adopt_repro_facts_aux (log : LogAPI.Query)
    (merged : SummaryCodec.Merged) (num limit : SeqNum) (woken : SeqNum → Bool)
    (epoch : Nat) (cert : ViewProof) : (∀ i : Nat, 0 ≤ i ∧ i <
      (ReplicatedLogServiceImplementation.reproposals log merged num limit woken
      epoch cert).length →
      ((ReplicatedLogServiceImplementation.reproposals log merged num limit
          woken epoch cert)[i]!).1 ≥ num) ∧ (∀ i j : Nat, 0 ≤ i ∧ i < j ∧
        j < (ReplicatedLogServiceImplementation.reproposals log merged num limit
            woken epoch cert).length →
      ((ReplicatedLogServiceImplementation.reproposals log merged num limit
        woken epoch cert)[i]!).1 <
        ((ReplicatedLogServiceImplementation.reproposals log merged num limit
            woken epoch cert)[j]!).1) := by
  obtain ⟨hge, hpw⟩ :=
      adopt_repro_pairwise log merged num limit woken epoch cert
  set rp := ReplicatedLogServiceImplementation.reproposals log merged num limit
      woken epoch cert
  refine ⟨?_, ?_⟩
  · rintro i ⟨-, hi⟩
    rw [getElem!_pos rp i hi]
    exact hge _ (List.getElem_mem hi)
  · rintro i j ⟨-, hij, hj⟩
    rw [getElem!_pos rp i (by omega), getElem!_pos rp j hj]
    exact List.pairwise_iff_getElem.mp hpw i j (by omega) hj hij

private theorem adopt_props_pure_aux (props : List LogAPI.Proposal)
    (addressed : Option SeqNum) (reqat : Option (SeqNum × CoreAPI.Key))
    (merged : SummaryCodec.Merged) (exec num limit : SeqNum) (h1 : exec ≤ num)
    (h2 : ∀ i : Nat, 0 ≤ i ∧ i < props.length → (props[i]!).1 ≥ num)
    (h3 : ∀ i j : Nat, 0 ≤ i ∧ i < j ∧ j < props.length →
        (props[i]!).1 < (props[j]!).1)
    (h4 : ∀ n, n ∈ AbstractLog.slotsOf props → n ∈ merged.m)
    (h5 : ∀ i : Nat, i < props.length → (props[i]!).1 < limit) :
    AbstractLog.DistinctSlots props ∧ (∀ n, n ∈ markSlots
      (ReplicatedLogServiceImplementation.marks props addressed reqat) →
      n ∈ merged.m ∧ exec ≤ n ∧ n < limit) := by
  refine ⟨?_, ?_⟩
  · rintro i j ⟨hij, hj⟩
    exact Nat.ne_of_lt (h3 i j ⟨Nat.zero_le _, hij, hj⟩)
  · intro n hn
    have hs := ((good_markSlots_is props addressed reqat n).mp hn).1
    obtain ⟨i, hi, he⟩ := hs
    refine ⟨h4 n ⟨i, hi, he⟩, ?_, ?_⟩
    · have := h2 i ⟨Nat.zero_le _, hi⟩
      unfold SeqNum at *; omega
    · have := h5 i hi
      rw [he] at this; exact this

private theorem adopt_slot_none_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : CountedInvar pcall0 codec st)
    (ha : (stepAdopting codec evt qy).isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    (ReplicatedLogServiceImplementation.slotOf codec evt).isNone = true := by
  have hac := (adopting_checks wf pcall0 cparams crypto codec st id evt qy
      h1 h2 h4 hci ha).2
  revert hac
  cases evt with
  | message msg sigs => intro hac; rw [slotOf_none_aux codec msg sigs hac]; rfl
  | _ => intro hac; exact hac.elim

theorem good_adopt_props {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : AdoptCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    match tr.base, qy with
    | .local_ l _ _, some q =>
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      let a := stepAdopting codec evt q
      let c := cCtx wf crypto codec tr q
      let marks := c.first.second.proposed
      let mn := st.nodes[l]!.get!.first.second
      a.isSome = true ∧ a.get!.1 > mn.epoch ∧
      a.get!.1 > 0 ∧
      edgeCheckEpoch q a.get!.1 a.get!.2 () = true ∧
          (edgeMerge q a.get!.1 a.get!.2).isSome = true ∧
      stepEpoch codec evt q = a.get!.1 ∧
      AbstractLog.DistinctSlots (c.first.first.proposals ()) ∧
      (ReplicatedLogServiceImplementation.slotOf codec evt).isNone = true ∧
      stepOm codec evt q = edgeMerge q a.get!.1 a.get!.2 ∧
      (∀ n, n ∈ markSlots marks →
        n ∈ (edgeMerge q a.get!.1 a.get!.2).get!.m ∧ mn.ledger.exec ≤ n ∧
          n < stepLimit codec evt q) ∧
      stepLimit codec evt q =
        (if (edgeMerge q a.get!.1 a.get!.2).get!.low > mn.ledger.low then
          (edgeMerge q a.get!.1 a.get!.2).get!.low else mn.ledger.low) +
        st.extra.first.second.second.params.window ∧
      (∀ i : Nat, 0 ≤ i ∧ i < marks.length → (marks[i]!).2.isNone = true)
    | _, _ => True := by
  obtain ⟨hp2, hm⟩ := h1
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨l, ctx, lt⟩
  · cases qy <;> exact hm.elim
  rcases qy with _ | q
  · exact hm.elim
  obtain ⟨hl, hls, hto, ha, -, -, -, -, -, -, -⟩ := hm
  dsimp (config := { zeta := false }) only at hp2 ha ⊢
  intro evt a c marks mn
  have hinv := hp2.1.1
  have hqv :
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st l
      evt q :=
    (query_at_local wf pcall0 cparams crypto codec st ⟨.local_ l ctx lt, abs⟩
      (some q) hp2.1.2.1 ⟨hl, hls⟩).2
  obtain ⟨a', ha'⟩ : ∃ a', stepAdopting codec evt q = some a' :=
      Option.isSome_iff_exists.mp ha
  have hag : a = some a' := ha'
  have hgt := adopting_gt_aux codec evt q a' ha'
  obtain ⟨hmc, hlq⟩ :=
      mcqv_aux wf pcall0 cparams crypto codec st l evt q hqv ⟨hl, hls⟩
  have hep : q.first.second.second.epoch () = mn.epoch := hmc.1
  obtain ⟨hlow, -, -, -, hwin, -⟩ := hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hprog : q.first.second.first.progress () = mn.ledger.exec := hlq.2.2.2.2.2.1
  have hac :=
    adopting_checks wf pcall0 cparams crypto codec st l evt q hqv ⟨hl, hls⟩
    hinv.2.2.2.2.2.2.2.2.2.1
  simp only [ha', Option.isSome_some, Option.get!_some, forall_const] at hac
  obtain ⟨-, -, hce', hmq, -, -, hsec, -⟩ :=
    ep_qv_aux wf pcall0 cparams crypto codec st l evt q hqv ⟨hl, hls⟩
  have hms : (edgeMerge q a'.1 a'.2).isSome = true := by
    rw [edgeMerge, hmq]
    exact checked_merges_aux _ (eSt st) _ _ _ hsec ((hce' _ _ _).mp hac.1)
      (fun e0 pay h => checkSummary_decodes_aux _ _ e0 pay h)
  have hE : stepEpoch codec evt q = a'.1 := by simp [stepEpoch, ha']
  have hC : stepEcert codec evt q = a'.2 := by simp [stepEcert, ha']
  have hom : stepOm codec evt q = edgeMerge q a'.1 a'.2 := by
    simp only [stepOm, ha', Option.isSome_some, Bool.or_true, ↓reduceIte,
        hE, hC, edgeMerge]
  have hslot :
      (ReplicatedLogServiceImplementation.slotOf codec evt).isNone = true :=
    adopt_slot_none_aux wf pcall0 cparams crypto codec st l evt q
      hqv ⟨hl, hls⟩ hinv.2.2.2.2.2.2.2.2.2.1 ha
  have hfresh : stepFresh wf codec evt q ctx = [] := by simp [stepFresh, ha']
  have hreqat : stepReqat wf codec evt q ctx = none := by simp [stepReqat, hfresh]
  have hshape :=
      proposals_shape wf crypto codec ⟨.local_ l ctx lt, abs⟩ q trivial
  have hprops : c.first.first.proposals () = stepRepro codec evt q := by
    rw [hshape.2]; dsimp only [stepCtx_local]; rw [hfresh, List.append_nil]
  have hmarks : marks = ReplicatedLogServiceImplementation.marks
      (c.first.first.proposals ())
      (ReplicatedLogServiceImplementation.slotOf codec evt)
        (stepReqat wf codec evt q ctx) := by
    have h : marks = ReplicatedLogServiceImplementation.marks
        (c.first.first.proposals ())
        (ReplicatedLogServiceImplementation.slotOf codec evt)
          (stepReqat wf codec evt q ctx) ++
        ReplicatedLogServiceImplementation.extraMarks
          (ReplicatedLogServiceImplementation.slotOf codec evt)
          (stepReqat wf codec evt q ctx) (stepExtra wf codec evt q ctx) :=
      cCtx_marks wf crypto codec ⟨.local_ l ctx lt, abs⟩ q trivial
    rw [h, hreqat]
    simp [ReplicatedLogServiceImplementation.extraMarks]
  have hlim :
      stepLimit codec evt q =
        (if (edgeMerge q a'.1 a'.2).get!.low > mn.ledger.low then
          (edgeMerge q a'.1 a'.2).get!.low else mn.ledger.low) +
        st.extra.first.second.second.params.window := by
    unfold stepLimit stepKlead stepKraise
    rw [hom]
    simp only [hms, Bool.true_and, decide_eq_true_eq]
    leaf_norm at hlow hwin ⊢
    simp only [hlow, hwin]
    rfl
  have hbelow :=
      proposals_below_limit wf crypto codec ⟨.local_ l ctx lt, abs⟩ q trivial
  have hA : (∀ i : Nat, 0 ≤ i ∧ i < (c.first.first.proposals ()).length →
        ((c.first.first.proposals ())[i]!).1 ≥ stepStart codec evt q) ∧
      (∀ i j : Nat, 0 ≤ i ∧ i < j ∧ j < (c.first.first.proposals ()).length →
        ((c.first.first.proposals ())[i]!).1 <
          ((c.first.first.proposals ())[j]!).1) ∧
      (∀ n, n ∈ AbstractLog.slotsOf (c.first.first.proposals ()) →
        n ∈ (edgeMerge q a'.1 a'.2).get!.m) := by
    rw [hprops]
    simp only [stepRepro]
    split
    next hc =>
      rw [← hom]
      have hf := adopt_repro_facts_aux q.first.first (stepOm codec evt q).get!
        (stepStart codec evt q)
        (stepLimit codec evt q) (ReplicatedLogServiceImplementation.woken (mqy q))
          (stepEpoch codec evt q)
        (stepPayCert codec evt q)
      refine ⟨hf.1, hf.2, ?_⟩
      rintro n ⟨i, hi, rfl⟩
      rw [getElem!_pos _ i hi]
      exact (reproposals_mem_aux _ _ _ _ _ _ _ _ (List.getElem_mem hi)).1
    · refine ⟨?_, ?_, ?_⟩
      · rintro i ⟨-, hi⟩; simp at hi
      · rintro i j ⟨-, -, hj⟩; simp at hj
      · rintro n ⟨i, hi, -⟩; simp at hi
  have hA0 : mn.ledger.exec ≤ stepStart codec evt q := by
    rw [← hprog]
    simp only [stepStart]
    split
    · simp only [ReplicatedLogServiceImplementation.max_]; split <;>
        unfold SeqNum at * <;> omega
    · exact Nat.le_refl _
  have hpure := adopt_props_pure_aux (c.first.first.proposals ())
    (ReplicatedLogServiceImplementation.slotOf codec evt)
      (stepReqat wf codec evt q ctx)
    (edgeMerge q a'.1 a'.2).get! mn.ledger.exec (stepStart codec evt q)
      (stepLimit codec evt q) hA0
    hA.1 hA.2.1 hA.2.2 hbelow
  rw [hag]
  simp only [Option.isSome_some, Option.get!_some]
  refine ⟨trivial, by rw [← hep]; exact hgt, by omega, hac.1, hms, hE,
                                                 hpure.1, hslot, hom,
    by rw [hmarks]; exact hpure.2, hlim, ?_⟩
  rintro i ⟨-, hi⟩
  cases hk : (marks[i]!).2 with
  | none => rfl
  | some k =>
    exfalso
    have hk' :
        ((ReplicatedLogServiceImplementation.marks (c.first.first.proposals ())
        (ReplicatedLogServiceImplementation.slotOf codec evt)
          (stepReqat wf codec evt q ctx))[i]!).2.isSome
        = true := by rw [← hmarks, hk]; rfl
    have := good_marks_key _ _ _ i (by rw [← hmarks]; exact hi) hk'
    rw [hreqat] at this
    exact absurd this (by simp)

private theorem good_adopt_pool_aux {Nonce : Type}
    (pcall : AbstractCoreReq.PrivateCall) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes AbstractCoreReq.Message) (st : AbstractCoreReq.State)
    (dest : NodeID) (ctx : CoreReqAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (ext : AbstractCoreReq.ExtraTransition)
    (node : AbstractCoreReq.Node)
    (h1 : ¬ (match l with | .timeout _ => True | _ => False))
    (h2 : (ctx.newCertificate).isSome = true ∧
      (ctx.newCertificate).get!.1 > node.epoch)
    (h3 : ∀ i : Nat, 0 ≤ i ∧ i < (ctx.proposed).length →
      ((ctx.proposed)[i]!).2.isNone = true) :
    (AbstractCoreReq.nextNodeLocal pcall crypto codec st ⟨.local_ dest ctx l, ext⟩
      node).inflight = Dafny.Map.empty := by
  have hnone : ∀ k, k ∉ (LeafStep.crNode4 pcall crypto st ⟨.local_ dest ctx l, ext⟩
      node).inflight := by
    intro k hk
    simp only [LeafStep.crNode4] at hk
    have hk1 := (good_ops_inflight pcall _ ⟨.local_ dest ctx l, ext⟩ k).2.2.1 _ _ hk
    rcases (good_mark_pool _ (ctx.proposed)).2.2.2.1 k hk1 with ⟨hk3, -⟩ | ⟨i, -, hi, he⟩
    ·
      have hk2 : k ∈ (LeafStep.crNode2 st ⟨.local_ dest ctx l, ext⟩ node).inflight := by
        unfold LeafStep.crNode3 at hk3
        have hops := good_ops_inflight pcall (LeafStep.crNode2 st ⟨.local_ dest ctx l, ext⟩ node)
          ⟨.local_ dest ctx l, ext⟩ k
        cases l with
        | interrupt => exact hops.1 _ _ _ _ _ _ hk3
        | _ =>
          exact hops.1 _ _ _ _ _ _
            ((good_ops_inflight pcall _ ⟨.local_ dest ctx _, ext⟩ k).2.1 _ _ hk3)
      unfold LeafStep.crNode2 at hk2
      simp only at hk2
      have hk4 : k ∈ (AbstractCoreReq.release
          (AbstractCoreReq.adopt node (ctx.newCertificate)
            (LeafStep.crNow st ⟨.local_ dest ctx l, ext⟩ node)) (ctx.executed)).inflight := by
        split at hk2
        · unfold AbstractCoreReq.unflight at hk2
          exact (Dafny.Map.mem_filter _ _ _).mp hk2 |>.1
        · exact hk2
      have hk6 := good_release_inflight_aux _ _ k hk4
      obtain ⟨hs, hgt⟩ := h2
      unfold AbstractCoreReq.adopt at hk6
      cases hc : ctx.newCertificate with
      | none => rw [hc] at hs; simp at hs
      | some c =>
        rw [hc] at hk6 hgt
        simp only [Option.get!_some] at hgt
        simp only [hgt, ↓reduceIte, Dafny.Map.empty] at hk6
        exact Dafny.Map.not_mem_empty k hk6
    · have := h3 i ⟨Nat.zero_le _, hi⟩
      rw [he] at this; simp at this
  have hS := LeafStep.cr_step pcall crypto codec st ⟨.local_ dest ctx l, ext⟩ node h1
  simp only at hS
  rw [hS]
  apply Dafny.Map.ext
  intro k
  rw [Dafny.Map.empty, Dafny.Map.get?_empty, Dafny.Map.get?_eq_none_iff]
  intro hk
  apply hnone k
  simp only [AbstractCoreReq.install] at hk
  split at hk
  · have := ((Dafny.Map.mem_filter _ _ _).mp (good_release_inflight_aux _ _ k hk)).1
    rwa [AbstractCoreReq.raise_inflight] at this
  · rwa [AbstractCoreReq.raise_inflight] at hk

private theorem not_timeout_aux {C Nonce : Type}
    (crypto : Cryptosystem Nonce) (l : Nat) (ctx : C)
    (lt ml : EnumeratedNetwork.LocalTransition Nonce)
    (hto : ¬ (match lt with | .timeout _ => True | _ => False)) :
    (match ml with | .timeout _ => true | _ => false) =
      (match EnumeratedNetwork.transitionEvent crypto (.local_ l ctx lt) with
       | .timeout _ => true | _ => false) →
    ¬ (match ml with | .timeout _ => True | _ => False) := by
  intro hmto
  cases lt <;> cases ml <;>
    first | exact hto.elim | exact fun h => h.elim | exact Bool.noConfusion hmto

private theorem event_not_timeout_aux {C Nonce : Type}
    (crypto : Cryptosystem Nonce) (l : Nat)
    (ctx : C) (lt : EnumeratedNetwork.LocalTransition Nonce)
    (hto : ¬ (match lt with | .timeout _ => True | _ => False)) :
    ¬ (match EnumeratedNetwork.transitionEvent crypto (.local_ l ctx lt) with
      | .timeout _ => True | _ => False) := by
  cases lt <;> exact hto.elim

private theorem adopt_leader_aux {M P1 P2 P4 : Type}
    (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (l : NodeID) (E : Nat)
    (hinv : InvarHelper wf pcall0 codec st)
    (hl : l < st.nodes.length) (hls : st.nodes[l]!.isSome = true)
    (hlead : l = ProtocolDefinitions.leader st.extra.first.second.second.params.leader0
        st.nodes.length E) :
    l = AbstractLog.leaderOf (lSt st) E ∧
      AbstractLog.LeaderHonest (lSt st) E := by
  have hgi : GoodInvar st := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hn := nodes_honest st
  have hlo : AbstractLog.leaderOf (lSt st) E = l := by
    rw [hlead]
    simp only [AbstractLog.leaderOf, hn.1.1]
    exact congrArg (fun x => ProtocolDefinitions.leader x st.nodes.length E)
        hgi.1
  refine ⟨hlo.symm, ?_⟩
  rw [AbstractLog.leaderHonest_iff]
  rw [hlo, hn.1.1, (hn.2.1 l hl).1]
  exact ⟨hl, hls⟩

theorem good_adopt_inflight {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : AdoptCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    match tr.base with
    | .local_ l _ _ =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
      st'.nodes[l]!.get!.first.second.second.inflight = Dafny.Map.empty
    | .global _ => True := by
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨l, ctx, lt⟩
  · trivial
  rcases qy with _ | q
  · exact h1.2.elim
  have hprops :=
      good_adopt_props wf pcall0 cparams crypto codec st _ _ src at_ cnt h1
  obtain ⟨hl, hls, hto, ha, -⟩ := h1.2
  obtain ⟨hlen, hsome, -⟩ := stepViewsL_at wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) ⟨hl, hls⟩ rfl
  have hcr := stepViewsL_cr wf pcall0 cparams crypto codec st ⟨.local_ l ctx lt, abs⟩ q
    ⟨hl, hls⟩
  simp only at hprops hcr
  obtain ⟨-, hgt, -, -, -, -, -, -, -, -, -, hkey⟩ := hprops
  dsimp only
  refine ⟨hlen, (hsome l hl) ▸ hls, ?_⟩
  rw [hcr]
  have hsh :=
      (cCtx_shape3 wf crypto codec ⟨.local_ l ctx lt, abs⟩ q trivial).2.2.2.2.1
  obtain ⟨l', hT, hl'⟩ := crTr_local wf crypto codec l ctx lt abs q hto
  rw [hT]
  exact good_adopt_pool_aux _ _ _ _ _ _ _ _ _ hl' ⟨by rw [← hsh] at ha; exact ha,
    by rw [← hsh] at hgt; exact hgt⟩ hkey

theorem good_adopt_shape {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : AdoptCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    match tr.base, qy with
    | .local_ l _ _, some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      let a := stepAdopting codec evt q
      let c := cCtx wf crypto codec tr q
      let marks := c.first.second.proposed
      st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
      let ml := st'.nodes[l]!.get!.first.second
      let mn := st.nodes[l]!.get!.first.second
      ml.epoch = a.get!.1 ∧ ml.ecert = a.get!.2 ∧
      ml.proposed = keptAbove (markSlots marks) mn.ledger.low ml.ledger.low ∧
      ml.inflight = Dafny.Map.empty ∧
      a.get!.1 > 0 ∧
      edgeCheckEpoch q a.get!.1 a.get!.2 () = true ∧
          (edgeMerge q a.get!.1 a.get!.2).isSome = true ∧
      stepEpoch codec evt q = a.get!.1 ∧
      AbstractLog.DistinctSlots (c.first.first.proposals ()) ∧
      (ReplicatedLogServiceImplementation.slotOf codec evt).isNone = true ∧
      stepOm codec evt q = edgeMerge q a.get!.1 a.get!.2 ∧
      (∀ n, n ∈ markSlots marks →
        n ∈ (edgeMerge q a.get!.1 a.get!.2).get!.m ∧ mn.ledger.exec ≤ n ∧
          n < stepLimit codec evt q) ∧
      stepLimit codec evt q =
        (if (edgeMerge q a.get!.1 a.get!.2).get!.low > mn.ledger.low then
          (edgeMerge q a.get!.1 a.get!.2).get!.low else mn.ledger.low) +
        st.extra.first.second.second.params.window
    | _, _ => True := by
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨l, ctx, lt⟩
  · cases qy <;> trivial
  rcases qy with _ | q
  · trivial
  have hprops :=
      good_adopt_props wf pcall0 cparams crypto codec st _ _ src at_ cnt h1
  have hinf :=
      good_adopt_inflight wf pcall0 cparams crypto codec st _ _ src at_ cnt h1
  obtain ⟨hl, hls, hto, ha, -⟩ := h1.2
  have hqv := (query_at_local wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) h1.1.1.2.1 ⟨hl, hls⟩).2
  have hlead := mc_lead_shape wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) ⟨hl, hls⟩ rfl hqv h1.1.1.1
  simp only at hprops hinf hlead ⊢
  obtain ⟨hlen, hsome, -, -, hlead⟩ := hlead
  obtain ⟨e1, e2, e3⟩ := hlead ⟨event_not_timeout_aux crypto l ctx lt hto, ha⟩
  obtain ⟨-, -, p3, p4, p5, p6, p7, p8, p9, p10, p11, -⟩ := hprops
  exact ⟨hlen, hsome, e1, e2, e3, hinf.2.2, p3, p4, p5, p6, p7,
      p8, p9, p10, p11⟩

private theorem proposeAt_proposed_aux {Private Nonce : Type}
    (pcall : AbstractLog.PrivateCall Private)
    (tr : AbstractLog.Transition Private Nonce) (n : SeqNum)
    (e : Nat) (h : AbstractLog.ProposeAt pcall tr n e) :
      n ∈ AbstractLog.proposed pcall tr := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | local_ d c l => exact h.1
  | global g => exact h.elim

theorem good_adopt_sent {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : AdoptCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    match tr.base, qy with
    | .local_ dest _ _, some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let E :=
          (stepAdopting codec (EnumeratedNetwork.transitionEvent crypto tr.base) q).get!.1
      let marks := (cCtx wf crypto codec tr q).first.second.proposed
      st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
      (∀ n : SeqNum,
        Dafny.IMap.Mem st'.extra.first.first.sent (n, E) ↔ n ∈ markSlots marks)
    | _, _ => True := by
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨l, ctx, lt⟩
  · cases qy <;> trivial
  rcases qy with _ | q
  · trivial
  have hshape :=
      good_adopt_shape wf pcall0 cparams crypto codec st _ _ src at_ cnt h1
  obtain ⟨hl, hls, hto, ha, -, -, hlead, hnosent, -⟩ := h1.2
  have hinv := h1.1.1.1
  have hqv := (query_at_local wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) h1.1.1.2.1 ⟨hl, hls⟩).2
  have hgi : GoodInvar st := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnok := hinv.2.2.2.1 l ⟨hl, hls⟩
  have hlowx := hnok.1.2.2.2.1
  set E :=
    (stepAdopting codec (EnumeratedNetwork.transitionEvent crypto (.local_ l ctx lt))
    q).get!.1
    with hEdef
  have hn := nodes_honest st
  have hLE : l = AbstractLog.leaderOf (lSt st) E ∧
      AbstractLog.LeaderHonest (lSt st) E := by
    have hlo : AbstractLog.leaderOf (lSt st) E = l := by
      rw [hlead]
      simp only [AbstractLog.leaderOf, hn.1.1]
      exact congrArg (fun x => ProtocolDefinitions.leader x st.nodes.length E)
          hgi.1
    refine ⟨hlo.symm, ?_⟩
    rw [AbstractLog.leaderHonest_iff]
    rw [hlo, hn.1.1, (hn.2.1 l hl).1]
    exact ⟨hl, hls⟩
  simp only at hshape
  obtain ⟨hlen, hsome, -, -, -, -, -, -, -, hEp, hdist, -, -, hmk, -⟩ := hshape
  have hsends := good_l_sends wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) E ⟨hl, hls⟩ rfl hqv hinv hto hEp hLE hdist
  have hlog := good_log_is wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) ⟨hl, hls⟩ rfl hqv hinv
  have hmp := good_marks_proposed wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) ⟨hl, hls⟩ rfl hqv hinv hto hdist
  simp only at hsends hmp ⊢
  refine ⟨hlen, hsome, fun n => ?_⟩
  by_cases hnl : n ≥ st.nodes[l]!.get!.first.second.first.ledger.low
  · rw [hsends.1 n hnl]
    exact ⟨fun h => h.resolve_left (hnosent n), Or.inr⟩
  · constructor
    · intro hmem
      exfalso
      obtain ⟨hext, hcs, -⟩ := hlog
      rw [hext] at hmem
      simp only [AbstractLog.nextExtra] at hmem
      unfold Dafny.IMap.Mem AbstractLog.nextSent at hmem
      split_ifs at hmem with hc
      all_goals first
        | exact Bool.noConfusion hmem
        | (rcases hc with ⟨hs, -⟩ | ⟨⟨hpa, -, -⟩, -⟩
           · exact hnosent n hs
           · exact hnl (Nat.le_trans hlowx
               (hmk n ((hmp.2 n).mp (proposeAt_proposed_aux _ _ _ _ hpa))).2.1))
    · intro hm
      exact absurd (Nat.le_trans hlowx (hmk n hm).2.1) hnl

theorem adopt_low {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : AdoptCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    match tr.base, qy with
    | .local_ l _ _, some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let a := stepAdopting codec (EnumeratedNetwork.transitionEvent crypto tr.base) q
      st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
      (edgeMerge q a.get!.1 a.get!.2).isSome = true ∧
      st'.nodes[l]!.get!.first.second.first.ledger.low ≥
          st.nodes[l]!.get!.first.second.first.ledger.low ∧
      st'.nodes[l]!.get!.first.second.first.ledger.exec ≥
          st.nodes[l]!.get!.first.second.first.ledger.exec
    | _, _ => True := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨l, ctx, lt⟩
  · cases qy <;> trivial
  rcases qy with _ | q
  · trivial
  have hshape :=
      good_adopt_shape wf pcall0 cparams crypto codec st _ _ src at_ cnt h1
  obtain ⟨hl, hls, hto, ha, -⟩ := h1.2
  have hinv := h1.1.1.1
  have hqv := (query_at_local wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) h1.1.1.2.1 ⟨hl, hls⟩).2
  have hgrow := x_logs_grow (hcore := hcore) wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) h1.1.1.2.1
  have hsx := stepViewsX_at (hcore := hcore) wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) ⟨hl, hls⟩ rfl
  simp only at hshape hgrow hsx ⊢
  obtain ⟨hlen, hsome, -, -, -, -, -, hck, hms, -, -, -, hom, -, -⟩ := hshape
  obtain ⟨-, -, hg⟩ := hgrow
  obtain ⟨-, -, hexec, hlow⟩ := hg l ⟨hl, hls⟩
  exact ⟨hlen, hsome, hms, hlow, hexec⟩

theorem good_adopt_merged {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter) (m : SeqNum)
    (h1 : AdoptCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : Dafny.IMap.Mem st.extra.first.first.log m ∧
      (match tr.base with
       | .local_ l _ _ => m ≥ st.nodes[l]!.get!.first.second.first.ledger.low
       | .global _ => False))
    (h3 : match qy with
      | some q =>
        let a := stepAdopting codec (EnumeratedNetwork.transitionEvent crypto tr.base) q
        (edgeMerge q a.get!.1 a.get!.2).isSome = true ∧
            m ≥ (edgeMerge q a.get!.1 a.get!.2).get!.low
      | none => False) :
    match qy with
    | some q =>
      let a := stepAdopting codec (EnumeratedNetwork.transitionEvent crypto tr.base) q
      (edgeMerge q a.get!.1 a.get!.2).isSome = true ∧
          m ∈ (edgeMerge q a.get!.1 a.get!.2).get!.m
    | none => True := by
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨l, ctx, lt⟩
  · exact h2.2.elim
  rcases qy with _ | q
  · trivial
  have hshape :=
      good_adopt_shape wf pcall0 cparams crypto codec st _ _ src at_ cnt h1
  obtain ⟨hl, hls, -, ha, hge, -, hlead, hnosent, hvoted, -⟩ := h1.2
  have hinv := h1.1.1.1
  have hqv := (query_at_local wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) h1.1.1.2.1 ⟨hl, hls⟩).2
  simp only at hshape h2 h3 hlead hnosent hvoted ⊢
  obtain ⟨-, -, -, -, -, -, -, hck, hms, -⟩ := hshape
  obtain ⟨hmem, hml⟩ := h2
  set E :=
    (stepAdopting codec (EnumeratedNetwork.transitionEvent crypto (.local_ l ctx lt))
    q).get!.1
    with hEdef
  obtain ⟨hLO, hLH⟩ := adopt_leader_aux wf pcall0 codec st l E hinv hl hls hlead
  have hnr : ¬ AbstractLog.LeaderRetired (lSt st) m E := by
    intro hlr
    obtain ⟨-, hr⟩ := (AbstractLog.leaderRetired_iff _ _ _).1 hlr
    rw [← hLO] at hr
    have hv := nodeViews_at st l ⟨hl, hls⟩
    rw [hv.2.2.2.1] at hr
    have := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1 l m ⟨hl, hls, hr⟩
    exact absurd hml (Nat.not_le_of_lt this)
  have hd := good_decided_at wf pcall0 cparams crypto codec st l _ q m E hqv
    ⟨hl, hls⟩ hinv hge
    (fun h hh hv => Nat.lt_irrefl _ (hvoted h E ⟨hh.1, hh.2, hv⟩))
      ⟨hLH, hnr⟩ hmem
  rcases hd with ⟨hs, -⟩ | ⟨-, hall⟩
  · exact absurd hs (hnosent m)
  · exact ⟨hms, hall _ ⟨hck, hms, h3.2⟩⟩

theorem good_adopt_missing {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : AdoptCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    match tr.base, qy with
    | .local_ dest _ _, some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let a := stepAdopting codec (EnumeratedNetwork.transitionEvent crypto tr.base) q
      GBase st' src at_ ∧ gLeader st' = dest ∧
      (edgeMerge q a.get!.1 a.get!.2).isSome = true
    | _, _ => True := by
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨l, ctx, lt⟩
  · cases qy <;> trivial
  rcases qy with _ | q
  · trivial
  have hshape :=
      good_adopt_shape wf pcall0 cparams crypto codec st _ _ src at_ cnt h1
  have hpre := p2_pre wf pcall0 cparams crypto codec st _ _ src cnt at_ h1.1
  obtain ⟨hl, hls, -, -, -, hstatic, hlead, -, -, -, hmax⟩ := h1.2
  obtain ⟨-, hsrc, hsrcs, -⟩ := h1.1.1.2.2
  simp only at hshape hpre hlead hstatic hmax ⊢
  obtain ⟨-, -, -, -, -, -, -, -, hms, -⟩ := hshape
  obtain ⟨hlen, hsome, -, -, hdelay, -, -, hpar, -, -, -⟩ := hpre
  set st' := nextState wf pcall0 cparams crypto codec st
      ⟨.local_ l ctx lt, abs⟩ (some q)
  have hsame := good_same st st' (maxEpoch st') ⟨hlen, hsome⟩ ⟨hpar, hdelay⟩
  have hsrc' : at_ < st'.nodes.length ∧ st'.nodes[at_]!.isSome = true :=
    ⟨hlen ▸ hsrc, (hsome at_ hsrc) ▸ hsrcs⟩
  have hgl : gLeader st' = l := by
    unfold gLeader; rw [hpar, hlen, hmax]; exact hlead.symm
  exact ⟨⟨hsrc'.1, hsrc'.2, by rw [hsame.1, hmax]; exact hstatic⟩, hgl, hms⟩

theorem adopt_log_w9 {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : AdoptCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    match tr.base, qy with
    | .local_ l _ _, some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let a := stepAdopting codec (EnumeratedNetwork.transitionEvent crypto tr.base) q
      st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
      (edgeMerge q a.get!.1 a.get!.2).isSome = true ∧
      ∀ n, n ∈ st'.nodes[l]!.get!.first.second.first.ledger.log →
          n ≥ (edgeMerge q a.get!.1 a.get!.2).get!.low →
          n ∈ (edgeMerge q a.get!.1 a.get!.2).get!.m
    | _, _ => True := by
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨l, ctx, lt⟩
  · cases qy <;> trivial
  rcases qy with _ | q
  · trivial
  have hlowa := adopt_low wf pcall0 cparams crypto codec st _ _ src at_ cnt h1
  have hpre := p2_pre wf pcall0 cparams crypto codec st _ _ src cnt at_ h1.1
  obtain ⟨hl, hls, -⟩ := h1.2
  have hinv := h1.1.1.1
  have hqv := (query_at_local wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) h1.1.1.2.1 ⟨hl, hls⟩).2
  simp only at hlowa hpre ⊢
  obtain ⟨hlen, hsome, hms, hll, -⟩ := hlowa
  obtain ⟨-, -, -, -, -, hinv', -⟩ := hpre
  refine ⟨hlen, hsome, hms, fun n hn hnm => ?_⟩
  have hnok' := (hinv'.2.2.2.1 l ⟨hlen ▸ hl, hsome⟩).1
  have hnl :
      n ≥ (nextState wf pcall0 cparams crypto codec st ⟨.local_ l ctx lt, abs⟩
      (some q)).nodes[l]!.get!.first.second.first.ledger.low := hnok'.2.2.1 n hn
  have hrec : RecordedSomewhere (nextState wf pcall0 cparams crypto codec st
      ⟨.local_ l ctx lt, abs⟩ (some q)) n := ⟨l, hlen ▸ hl, hsome, Or.inl hn⟩
  have hlog := good_rec_log wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) n ⟨hl, hls⟩ rfl hqv hinv hrec
  exact (good_adopt_merged wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) src at_
    cnt n h1 ⟨hlog, Nat.le_trans hll hnl⟩ ⟨hms, hnm⟩).2

theorem cgWinFacts_adopt_pure {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st' : State P1 P2 P4) (src at_ : NodeID) (om : SummaryCodec.Merged)
    (h1 : GBase st' src at_ ∧ ¬ GS5 st' src ∧ maxEpoch st' > 0)
    (h2 : lMerge pcall0 codec st' = some om)
    (h3 : let ml' := st'.nodes[gLeader st']!.get!.first.second
      om.low ≤ ml'.ledger.low ∧ (∀ n, n ∈ om.m → n < om.hi) ∧
      (∀ n : SeqNum,
        Dafny.IMap.Mem st'.extra.first.first.sent (n, maxEpoch st') →
          n < win st') ∧
      (∀ n, n ∈ ml'.proposed → n ≥ ml'.ledger.low ∧ n ∈ om.m) ∧
      ml'.inflight = Dafny.Map.empty ∧
      (∀ n, n ∈ ml'.ledger.log → n ∈ om.m) ∧
      mhOf pcall0 codec st' ≤ rLo st' + st'.extra.first.second.second.params.window) :
    CGWinFacts wf pcall0 codec st' src at_ := by
  obtain ⟨-, -, he⟩ := h1
  obtain ⟨hlo, hhi, hwin, hprop, hinf, hlog, hmax⟩ := h3
  have hmg : maxEpoch st' > 0 ∧ (lMerge pcall0 codec st').isSome = true :=
      ⟨he, by rw [h2]; rfl⟩
  unfold CGWinFacts
  simp only [h2, Option.get!_some] at hmg ⊢
  refine ⟨fun _ => ⟨hlo, hhi⟩, hwin, fun n hn => (hprop n hn).1, ?_,
    fun n hn => Or.inr ⟨hmg, (hprop n hn).2⟩, fun n hn =>
      Or.inr ⟨hmg, hlog n hn⟩,
    hmax⟩
  intro k hk
  rw [hinf] at hk
  exact absurd hk (Dafny.Map.not_mem_empty k)

theorem adopt_wm {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : AdoptCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    match tr.base, qy with
    | .local_ l _ _, some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let a := stepAdopting codec (EnumeratedNetwork.transitionEvent crypto tr.base) q
      (edgeMerge q a.get!.1 a.get!.2).get!.low ≤
        st'.nodes[l]!.get!.first.second.second.wm
    | _, _ => True := by
  have hcore := coreStepOk_adopt wf pcall0 cparams crypto codec st tr qy src cnt at_ h1
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨l, ctx, lt⟩
  · cases qy <;> trivial
  rcases qy with _ | q
  · trivial
  have hshape :=
      good_adopt_shape wf pcall0 cparams crypto codec st _ _ src at_ cnt h1
  obtain ⟨hl, hls, hto, -⟩ := h1.2
  have hinv := h1.1.1.1
  have hqv := (query_at_local wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) h1.1.1.2.1 ⟨hl, hls⟩).2
  have hWL := wm_local (hcore := hcore) wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) ⟨hl, hls⟩ rfl
  simp only at hshape hWL hqv ⊢
  obtain ⟨-, -, -, -, -, -, -, -, hms, -, -, -, hom, -⟩ := hshape
  have hWI : WinInvar st := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqlow := (query_low_win wf pcall0 crypto codec st l _ q hqv ⟨hl, hls⟩).1
  have hnt : ¬ (match EnumeratedNetwork.transitionEvent crypto (.local_ l ctx lt) with
      | .timeout _ => True | _ => False) := by
    cases lt <;> simp [EnumeratedNetwork.transitionEvent] at hto ⊢
  have hk := klead_le_raise codec
    (EnumeratedNetwork.transitionEvent crypto (.local_ l ctx lt)) q ctx.checkRequest
    (CoreView.mergeNode st.nodes[l]!.get!.first.second)
    (by rw [hqlow]; exact (hWI l ⟨hl, hls⟩).2.2)
    (query_ck_wm wf pcall0 cparams crypto codec st l _ q hqv ⟨hl, hls⟩).2.1
  rw [(hWL l ⟨hl, hls⟩).1, if_pos ⟨rfl, hnt⟩]
  refine le_trans ?_ hk
  rw [← hom] at hms ⊢
  unfold stepKlead
  by_cases hkr : stepKraise codec
      (EnumeratedNetwork.transitionEvent crypto (.local_ l ctx lt)) q = true
  · simp only [hkr, ↓reduceIte, le_refl]
  · simp only [hkr, Bool.false_eq_true, ↓reduceIte]
    unfold stepKraise at hkr
    simp only [hms, Bool.true_and, decide_eq_true_eq, not_lt] at hkr
    exact hkr

theorem adopt_stage_facts {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : AdoptCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧ ¬ GS5 st' src ∧
    (match tr.base with | .local_ dest _ _ => gLeader st' =
                         dest | .global _ => True) ∧
    CGSent wf st' src ∧ CGFlight pcall0 codec st' src at_ ∧
    (¬ GSC pcall0 codec st' src → CGWinFacts wf pcall0 codec st' src at_) ∧
    (GSC pcall0 codec st' src → CGFactsC wf pcall0 codec st' src at_) := by
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨l, ctx, lt⟩
  · exact h1.2.elim
  rcases qy with _ | q
  · exact h1.2.elim
  have hshape :=
      good_adopt_shape wf pcall0 cparams crypto codec st _ _ src at_ cnt h1
  have hsent := good_adopt_sent wf pcall0 cparams crypto codec st _ _ src at_ cnt h1
  have hmiss :=
      good_adopt_missing wf pcall0 cparams crypto codec st _ _ src at_ cnt h1
  have hlowa := adopt_low wf pcall0 cparams crypto codec st _ _ src at_ cnt h1
  have hw9 := adopt_log_w9 wf pcall0 cparams crypto codec st _ _ src at_ cnt h1
  have hwm := adopt_wm wf pcall0 cparams crypto codec st _ _ src at_ cnt h1
  have hpre := p2_pre wf pcall0 cparams crypto codec st _ _ src cnt at_ h1.1
  obtain ⟨hl, hls, -, -, -, -, -, -, -, -, hmax⟩ := h1.2
  have hinv := h1.1.1.1
  have hqv := (query_at_local wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) h1.1.1.2.1 ⟨hl, hls⟩).2
  have hscs := state_checks_step wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) ⟨hl, hls⟩ rfl hqv hinv
  have hmls := maxLow_step (hcore := by core_step_ok) wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) ⟨⟨hl, hls⟩, rfl⟩
  simp only at hshape hsent hmiss hlowa hw9 hwm hpre hmax hscs hmls ⊢
  set evt := EnumeratedNetwork.transitionEvent crypto (.local_ l ctx lt) with hevt
  set E := (stepAdopting codec evt q).get!.1 with hE
  set C := (stepAdopting codec evt q).get!.2 with hC
  set st' := nextState wf pcall0 cparams crypto codec st ⟨.local_ l ctx lt, abs⟩
      (some q) with hst'
  set mn := st.nodes[l]!.get!.first.second with hmn
  set ml' := st'.nodes[l]!.get!.first.second with hml'
  set marks :=
      (cCtx wf crypto codec ⟨.local_ l ctx lt, abs⟩ q).first.second.proposed
       with hmarks
  obtain ⟨hlen, hsome, hep, hec, hprop, hinf, hE0, hck, hms, -, -, -, -, hmk,
      hlim⟩ := hshape
  obtain ⟨-, -, hsent⟩ := hsent
  obtain ⟨hgb, hgl, -⟩ := hmiss
  obtain ⟨-, -, -, hll, -⟩ := hlowa
  obtain ⟨-, -, -, hw9⟩ := hw9
  obtain ⟨-, -, -, -, -, hinv', -, hpar, -⟩ := hpre
  obtain ⟨-, hsm, -, -, -⟩ := hscs
  obtain ⟨-, -, -, hmls⟩ := hmls
  set om := edgeMerge q E C with hom
  obtain ⟨-, -, hce', hmq, -, -, hsec, -⟩ :=
    ep_qv_aux wf pcall0 cparams crypto codec st l evt q hqv ⟨hl, hls⟩
  have hchk := (hce' _ _ _).mp hck
  have hMO : (AbstractEpochs.mergeOf (pcall0.second (epochCodec codec))
      st.extra.second.priv E C).isSome = true := by rw [← hmq]; exact hms
  obtain ⟨hpw1, hpw2, -⟩ :=
    step_checks_pointwise wf pcall0 cparams crypto codec st l evt q hqv
    ⟨hl, hls⟩
  have hlm' : lMerge pcall0 codec st' = om := by
    unfold lMerge
    leaf_norm at hec hgl hmax hml'
    rw [hgl, ← hml', hec, hmax]
    have h0 : stateMerge (pcall0.second (epochCodec codec)) st.extra.second.priv
        E C = om := (hpw2 E C).symm
    rw [hsm E C (by rw [h0]; exact hms), h0]
  obtain ⟨omv, homv⟩ := Option.isSome_iff_exists.mp hms
  have hnok := (hinv.2.2.2.1 l ⟨hl, hls⟩).1
  have hlowx : mn.ledger.low ≤ mn.ledger.exec := hnok.2.2.2.1
  have hgs5 : ¬ GS5 st' src := by
    unfold GS5; leaf_norm at hep hgl hmax hml'; rw [hgl, ← hml', hep, hmax]; exact Nat.lt_irrefl _
  have hkept : ∀ n, n ≥ ml'.ledger.low →
      (n ∈ ml'.proposed ↔ n ∈ markSlots marks) := by
    intro n hn
    rw [hprop]
    unfold keptAbove
    split
    · simp only [Finset.mem_filter]; exact ⟨fun h => h.1, fun h => ⟨h, hn⟩⟩
    · exact Iff.rfl
  have hpropm : ∀ n, n ∈ ml'.proposed → n ≥ ml'.ledger.low ∧ n ∈ om.get!.m := by
    intro n hn
    rw [hprop] at hn
    unfold keptAbove at hn
    split at hn
    · simp only [Finset.mem_filter] at hn
      exact ⟨hn.2, (hmk n hn.1).1⟩
    next hng =>
      have h1 := (hmk n hn).2.1
      exact ⟨by unfold SeqNum at *; omega, (hmk n hn).1⟩
  have hrl : rLo st' = ml'.ledger.low := by unfold rLo; rw [hgl, ← hml']
  refine ⟨hgb, hgs5, hgl, ?_, ?_, ?_, ?_⟩
  ·
    unfold CGSent
    dsimp only
    rw [hgl, ← hml', hmax]
    intro n hn
    rw [hsent n, hkept n hn]
  ·
    unfold CGFlight
    dsimp only
    rw [hgl, ← hml', hinf]
    refine ⟨fun k hk => absurd hk (Dafny.Map.not_mem_empty k),
      fun k hk => absurd hk (Dafny.Map.not_mem_empty k),
      fun hk => absurd hk (Dafny.Map.not_mem_empty _)⟩
  ·
    intro hCs
    have hlm : om.get!.low ≤ ml'.ledger.low := by
      have := low_of_not_gsc hgs5 hCs
        ⟨by rw [hmax]; exact hE0, by rw [hlm']; exact hms⟩
      rw [hlm', hrl] at this
      exact this
    have hnok' := (hinv'.2.2.2.1 l ⟨hlen ▸ hl, hsome⟩).1
    apply cgWinFacts_adopt_pure wf pcall0 codec st' src at_ omv
      ⟨hgb, hgs5, by rw [hmax]; exact hE0⟩ (by rw [hlm', homv])
    rw [hgl, ← hml']
    have hwin :
        win st' = ml'.ledger.low + st.extra.first.second.second.params.window := by
      unfold win rLo; rw [hgl, ← hml', hpar]
    have hmbel := merged_within wf pcall0 cparams crypto codec st l evt q E C
      hqv ⟨hl, hls⟩ hinv ⟨hck, hms⟩
    simp only [← hom, homv, Option.get!_some] at hmbel
    simp only [homv, Option.get!_some] at hpropm hw9 hlm
    refine ⟨hlm, ?_, ?_, hpropm, hinf,
      fun n hn => hw9 n hn (le_trans hlm (hnok'.2.2.1 n hn)), ?_⟩
    · intro n hn
      have hmo : AbstractEpochs.mergeOf (pcall0.second (epochCodec codec))
          (eSt st).extra.priv E C = some omv := (hmq E C).symm.trans homv
      have := (merged_entriesCheck (pcall0.second (epochCodec codec)) (eSt st)
        q.first.first (mqy q) E C
        hsec hchk hMO n (by rw [hmo]; exact hn)).1
      rw [hmo] at this
      exact this
    · intro n hn
      rw [hmax, hsent n] at hn
      rw [hwin]
      have := (hmk n hn).2.2
      rw [hlim] at this
      simp only [← hom, homv, Option.get!_some] at this
      split_ifs at this <;> (unfold SeqNum at *; (leaf_norm at *; omega))
    · have hmh : mhOf pcall0 codec st' = omv.hi := by
        unfold mhOf; rw [hlm', homv, hmax]; simp [hE0]
      rw [hmh, hrl, hpar]
      unfold SeqNum at *
      (leaf_norm at *; omega)
  ·
    intro hCs
    have hgt : ml'.ledger.low < om.get!.low := by
      have := hCs.2.2.2
      rw [hlm', hrl] at this
      exact this
    have hmbel := merged_within wf pcall0 cparams crypto codec st l evt q E C
      hqv ⟨hl, hls⟩ hinv ⟨hck, hms⟩
    unfold CGFactsC
    dsimp only
    rw [hgl, ← hml', hlm', hmax]
    have hpw : st'.extra.first.second.second.params.window =
        st.extra.first.second.second.params.window := congrArg (·.window) hpar
    rw [hpw]
    simp only [← hom, homv, Option.get!_some] at hmbel hpropm hw9 hgt hwm ⊢
    refine ⟨?_, ?_, hpropm, hinf, hw9, hmbel, hwm⟩
    · intro n hn
      have hmo : AbstractEpochs.mergeOf (pcall0.second (epochCodec codec))
          (eSt st).extra.priv E C = some omv := (hmq E C).symm.trans homv
      have := (merged_entriesCheck (pcall0.second (epochCodec codec)) (eSt st)
        q.first.first (mqy q) E C
        hsec hchk hMO n (by rw [hmo]; exact hn)).1
      rw [hmo] at this
      exact this
    · intro n hn
      rw [hsent n] at hn
      have hm := hmk n hn
      rw [hlim] at hm
      simp only [homv, Option.get!_some] at hm
      refine ⟨hm.1, ?_⟩
      have h2 := hm.2.2
      split_ifs at h2 <;> (unfold SeqNum at *; (leaf_norm at *; omega))

theorem adopt_d {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st' : State P1 P2 P4) (src at_ : NodeID) (h1 : InvarHelper wf pcall0 codec st')
    (h2 : st'.extra.first.second.second.params.allotment * issuers st' <
        st'.extra.first.second.second.params.capacity)
    (h3 : GoodPre wf pcall0 codec st' src at_ ∧ period st' > 0 ∧ ¬ GS5 st' src) :
    gdTotal wf pcall0 codec st' src at_ ≤
      st'.time + bLate st' := by
  obtain ⟨hgp, hper, hg5⟩ := h3
  exact good_bounds_late_c wf pcall0 codec st' src at_ h1 h2 ⟨hgp, hper⟩ hg5

theorem good_adopt_at_l {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : AdoptCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      CGVote st' ∧ CGStable st' ∧ CGWin st' ∧ st'.stable = true ∧
           ClocksFresh st' ∧
      InvarHelper wf pcall0 codec st') :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧ ¬ GS5 st' src ∧
    CGStages wf pcall0 codec st' src at_ ∧ GoodPre wf pcall0 codec st' src at_ ∧
    gdTotal wf pcall0 codec st' src at_ ≤
      st.time + bLate st := by
  have hsf :=
      adopt_stage_facts wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
  have hpre := p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ h1.1
  have hfr := step_frame wf pcall0 cparams crypto codec st tr qy
  obtain ⟨hlen, -, -, -, hdelay, -, -, hpar, -⟩ := hpre
  obtain ⟨hvote, hstab, hwin, hst, hcf, hinv'⟩ := h2
  obtain ⟨hgb, hg5, -, hcs, hcfl, hcwf, hcfc⟩ := hsf
  have hstg : CGStages wf pcall0 codec
      (nextState wf pcall0 cparams crypto codec st tr qy) src at_ := by
    by_cases hCs : GSC pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) src
    · simp only [CGStages, hg5, hCs, ↓reduceIte]; exact ⟨hcs, hcfl, hcfc hCs⟩
    · simp only [CGStages, hg5, hCs, ↓reduceIte]; exact ⟨hcs, hcfl, hcwf hCs⟩
  have hvs := cgVotes_of wf pcall0 codec _ ⟨hinv', gBase_lOk _ src at_ hgb⟩
  have hgp : GoodPre wf pcall0 codec
      (nextState wf pcall0 cparams crypto codec st tr qy) src at_ :=
    ⟨hgb, hst, hcf, hvote, hstab, hwin, hstg, hvs⟩
  have htime :
      (nextState wf pcall0 cparams crypto codec st tr qy).time = st.time := by
    obtain ⟨-, -, -, -, ht⟩ := hfr
    obtain ⟨base, abs⟩ := tr
    rcases base with g | ⟨l, ctx, lt⟩
    · exact h1.2.elim
    · simpa using ht
  obtain ⟨-, -, -, ⟨-, -, -, -, hper⟩⟩ :=
    params_same st _ ⟨hpar, hdelay⟩
  have hbl := (params_same_c st _ ⟨hpar, hdelay⟩).2.2
  obtain ⟨-, -, -, -, -, -, -, -, hcap, hp0, -⟩ := h1.1.1
  have hd :=
    adopt_d wf pcall0 codec _ src at_ hinv' (by rw [hpar, issuers_step]; exact hcap)
    ⟨hgp, by rw [hper]; exact hp0, hg5⟩
  rw [htime, hbl] at hd
  exact ⟨hgb, hg5, hstg, hgp, hd⟩

theorem good_votes_below {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (h1 : IXInvar st ∧ EpInvar pcall0 codec st) :
    ∀ (h : NodeID) (v : Nat),
      h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        v ∈ st.nodes[h]!.get!.second.voted → v ≤ maxEpoch st := by
  intro h v ⟨hlt, hs, hv⟩
  exact h1.2.2.2.1 v h ⟨(h1.1.2.2.1 h v ⟨hlt, hs⟩).mpr hv, hlt, hs⟩

theorem good_at_l5_ctx {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      GS5 st src)
    (h3 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      st'.nodes.length = st.nodes.length ∧
           st'.nodes[gLeader st]!.isSome = true ∧
      st'.nodes[gLeader st]!.get!.first.second.second.epoch ≥ maxEpoch st) :
    AdoptCtx wf pcall0 cparams crypto codec st tr qy src cnt at_ ∧
    CGWin (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hgc := good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt h1.1
      h1.2.1 h1.2.2.1
  obtain ⟨-, -, -, -, -, -, -, hmax', -, -, -, -, -, hwin', -⟩ := hgc
  refine ⟨⟨h1.1, ?_⟩, hwin'⟩
  have hinv := h1.1.1.1
  have hgb := h1.2.1.1
  have hcs5 : CGS5 pcall0 codec st := by
    have := h1.2.1.2.2.2.2.2.2.1
    unfold CGStages at this; simp only [h2.2, ↓reduceIte] at this; exact this
  have hvote := h1.2.1.2.2.2.1
  have hvb := good_votes_below pcall0 codec st ⟨hinv.2.2.2.2.1,
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨l, ctx, lt⟩
  · exact h1.2.2.1.elim
  have hb : l < st.nodes.length ∧ st.nodes[l]!.isSome = true := h1.2.2.1
  have hqa :=
    query_at_local wf pcall0 cparams crypto codec st ⟨.local_ l ctx lt, abs⟩ qy
    h1.1.1.2.1 hb
  rcases qy with _ | q
  · exact absurd hqa.1 (by simp)
  have hqv := hqa.2
  have hns :=
    good_no_stop wf pcall0 cparams crypto codec st ⟨.local_ l ctx lt, abs⟩
    (some q) hb rfl hqv hinv hvote
  have hls :=
    mc_lead_shape wf pcall0 cparams crypto codec st ⟨.local_ l ctx lt, abs⟩
    (some q) hb rfl hqv hinv
  have hl : l = gLeader st := h2.1
  have hg5 : st.nodes[l]!.get!.first.second.second.epoch <
      maxEpoch st := by rw [hl]; exact h2.2
  simp only at hls hns h3 hmax' ⊢
  rw [← hl] at h3
  obtain ⟨hlen, hsome, hto, hnone, hsomea⟩ := hls
  have hle' := (maxEpoch_is _ l ⟨hlen ▸ hb.1, hsome⟩).1 l ⟨hlen ▸ hb.1, hsome⟩
  rw [hmax'] at hle'
  have hlE : l = ProtocolDefinitions.leader st.extra.first.second.second.params.leader0
      st.nodes.length (maxEpoch st) := hl
  have hnosent : ∀ n : SeqNum, ¬ Dafny.IMap.Mem st.extra.first.first.sent
      (n, maxEpoch st) := hcs5.2
  have hvlt : ∀ (h : NodeID) (v : Nat),
      h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        v ∈ st.nodes[h]!.get!.second.voted →
      v < maxEpoch st := by
    intro h v ⟨hh1, hh2, hv⟩
    rcases Nat.lt_or_eq_of_le (hvb h v ⟨hh1, hh2, hv⟩) with hlt | heq
    · exact hlt
    · exact absurd (heq ▸ hv) (hvote h ⟨hh1, hh2⟩).2
  have hstatic : GoodStatic st (maxEpoch st) := hgb.2.2
  rcases lt with _ | t | ⟨a1, a2, a3, a4⟩
  all_goals try
    (exfalso; have := (hto trivial).1; leaf_norm at *; omega)
  all_goals
    cases ha : stepAdopting codec (EnumeratedNetwork.transitionEvent crypto _) q with
    | none =>
      exfalso
      have := (hnone ⟨fun h => h.elim, by rw [ha]; rfl⟩).1
      (leaf_norm at *; omega)
    | some a =>
      have hep := (hsomea ⟨fun h => h.elim, by rw [ha]; rfl⟩).1
      rw [ha] at hep
      simp only [Option.get!_some] at hep ⊢
      have hae : a.1 = maxEpoch st := by leaf_norm at *; omega
      refine ⟨hb.1, hb.2, fun h => h.elim, rfl, by omega,
                                                    hae ▸ hstatic, hae ▸ hlE,
        hae ▸ hnosent, hae ▸ hvlt, hae ▸ hns, hmax'.trans hae.symm⟩

private theorem good_at_l5_stay_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest =
                             gLeader st | .global _ => False) ∧ GS5 st src)
    (h3 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      st'.nodes.length = st.nodes.length ∧
           st'.nodes[gLeader st]!.isSome = true ∧
      st'.nodes[gLeader st]!.get!.first.second.second.epoch < maxEpoch st) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧
    CGStages wf pcall0 codec st' src at_ ∧
    gdTotal wf pcall0 codec st' src at_ ≤ gdTotal wf pcall0 codec st src at_ := by
  have hpre := p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ h1.1
  obtain ⟨-, -, -, -, hdelay, -, -, hpar, -⟩ := hpre
  obtain ⟨hgb, hg5, hcs5, hdl⟩ :=
      good_l5_stay wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  obtain ⟨⟨-, hgk, -⟩, ⟨hu, hbp, -⟩, -⟩ :=
      params_same st _ ⟨hpar, hdelay⟩
  have hbl := (params_same_c st _ ⟨hpar, hdelay⟩).2.2
  refine ⟨hgb, ?_, ?_⟩
  · unfold CGStages; simp only [hg5, ↓reduceIte]; exact hcs5
  · rw [gdTotal_5 wf pcall0 codec _ src at_ hg5, gdTotal_5 wf pcall0 codec st src at_ h2.2,
      hgk, hbl]
    omega

private theorem good_at_l5_adopt_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest =
                             gLeader st | .global _ => False) ∧ GS5 st src)
    (h3 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      st'.nodes.length = st.nodes.length ∧
           st'.nodes[gLeader st]!.isSome = true ∧
      st'.nodes[gLeader st]!.get!.first.second.second.epoch ≥ maxEpoch st) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧
    CGStages wf pcall0 codec st' src at_ ∧
    gdTotal wf pcall0 codec st' src at_ ≤ gdTotal wf pcall0 codec st src at_ := by
  have hgc := good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt h1.1
      h1.2.1 h1.2.2.1
  obtain ⟨-, -, -, -, hst', hcf', hinv', -, -, -, hgb', hvote', hstab', -⟩ :=
      hgc
  have hinv := h1.1.1.1
  have hgi : GoodInvar st := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcs5 : CGS5 pcall0 codec st := by
    have := h1.2.1.2.2.2.2.2.2.1
    unfold CGStages at this; simp only [h2.2, ↓reduceIte] at this; exact this
  have hb5 := good_bounds5 pcall0 codec st hgi hcs5
  obtain ⟨hctx, hwin'⟩ :=
      good_at_l5_ctx wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  obtain ⟨hgb, -, hstg, -, hd⟩ :=
    good_adopt_at_l wf pcall0 cparams crypto codec st tr qy
    src at_ cnt hctx ⟨hvote', hstab', hwin', hst', hcf', hinv'⟩
  refine ⟨hgb, hstg, ?_⟩
  have hgd : gdTotal wf pcall0 codec st src at_ = gDl5 pcall0 codec st + gk st +
      bLate st := gdTotal_5 wf pcall0 codec st src at_ h2.2
  rw [hgd]
  have hb : @LE.le Nat _ st.time (gDl5 pcall0 codec st + 1) := hb5.1
  have hd' : @LE.le Nat _ (gdTotal wf pcall0 codec
      (nextState wf pcall0 cparams crypto codec st tr qy)
      src at_) (st.time + bLate st) := hd
  unfold gk
  omega

theorem good_at_l5 {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      GS5 st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧
    CGStages wf pcall0 codec st' src at_ ∧
    gdTotal wf pcall0 codec st' src at_ ≤ gdTotal wf pcall0 codec st src at_ := by
  have hgc := good_common_a wf pcall0 cparams crypto codec st tr qy src at_ cnt h1.1
      h1.2.1 h1.2.2.1
  obtain ⟨hlen, hsome, -⟩ := hgc
  have hgb := h1.2.1.1
  have hl : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := gBase_lOk st src at_ hgb
  have h3 : (nextState wf pcall0 cparams crypto codec st tr qy).nodes.length =
      st.nodes.length ∧
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
          st]!.isSome = true :=
    ⟨hlen, (hsome _ hl.1).trans hl.2⟩
  by_cases hlt :
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
      st]!.get!.first.second.second.epoch < maxEpoch st
  · exact good_at_l5_stay_aux wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
        h2 ⟨h3.1, h3.2, hlt⟩
  · exact good_at_l5_adopt_aux wf pcall0 cparams crypto codec st tr
      qy src at_ cnt h1 h2 ⟨h3.1, h3.2, Nat.le_of_not_lt hlt⟩

theorem good_at_le {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (hC : ¬ GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧
    CGStages wf pcall0 codec st' src at_ ∧
    gdTotal wf pcall0 codec st' src at_ ≤ gdTotal wf pcall0 codec st src at_ := by
  have hgc := good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt h1.1
      h1.2.1 h1.2.2.1
  obtain ⟨-, -, -, -, hst', hcf', hinv', -, -, -, -, hvote', hstab',
      hwin', -⟩ := hgc
  obtain ⟨hgb, hg5, -, hcs, -⟩ :=
      good_l_sent wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  obtain ⟨-, -, hcf⟩ :=
      good_l_flight (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  have hil :=
      l_inflight_low (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  obtain ⟨-, hwf⟩ :=
      cgWinFacts_l (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 hil
  have hstg : CGStages wf pcall0 codec
      (nextState wf pcall0 cparams crypto codec st tr qy) src at_ := by
    have hC' := not_gsc_l wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 hC
    simp only [CGStages, hg5, hC', ↓reduceIte]; exact ⟨hcs, hcf, hwf⟩
  have hvs := cgVotes_of wf pcall0 codec _ ⟨hinv', gBase_lOk _ src at_ hgb⟩
  have hgp : GoodPre wf pcall0 codec
      (nextState wf pcall0 cparams crypto codec st tr qy) src at_ :=
    ⟨hgb, hst', hcf', hvote', hstab', hwin', hstg, hvs⟩
  refine ⟨hgb, hstg, ?_⟩
  obtain ⟨hm', h32⟩ := dead_stages_of_p1Ctx h1.1.1 (gBase_lOk st src at_ h1.2.1.1)
  by_cases h1s : GS1 st src at_
  · exact (good_ld1 (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
      ⟨h2.1, h2.2, hm', h32, h1s⟩ hgp).2
  · exact (good_ld0 (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
      ⟨h2.1, h2.2, hm'⟩ ⟨h32, h1s⟩).2

end ReplicatedLogServiceRestriction
