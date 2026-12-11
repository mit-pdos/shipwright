import Lib4.ReplicationService.Invar
import Lib4.Replica.Keyed

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum ViewValue Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ReplicationServiceRestriction

theorem fe_honest {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) (h : NodeID)
    (hh : h < st.nodes.length ∧ st.nodes[h]!.isSome = true) :
    ∃ node, HonestNode (fSt st).nodes h node := by
  rw [honestNode_iff_guard, (nodes_honest_fe st).1,
    (nodes_honest_fe st).2.1 h hh.1]
  exact hh

theorem child_step_global_replied {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h : match tr.base with | .global _ => True | .local_ .. => False) :
    (nextState A pcall0 cparams crypto codec st tr qy).extra.first.replied =
      st.extra.first.replied := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · rw [(child_step_global A pcall0 cparams crypto codec st ⟨.global g, abs⟩ qy
      trivial).2.2.2.2.1]
  · exact h.elim

theorem repliedIsLog_step {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App)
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
    (h4 : Codec.Invertible A.opcodec)
    (h6 : RepliedIsLog A st) (hva : VouchedAuthentic st)
    (hI : ∀ {i : Nat}, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      SizesFit st) (hz : ZShape crypto st) :
    RepliedIsLog A (nextState A pcall0 cparams crypto codec st tr qy) := by
  have hmono : DoneExtends st.nodes.length
      (AbstractReplica.LogState.logged (T := A.toServiceType) st.extra.second.a.first)
      (AbstractReplica.LogState.logged (T := A.toServiceType)
        (nextState A pcall0 cparams crypto codec st tr qy).extra.second.a.first) := by
    by_cases hh : (match tr.base with
        | .local_ dest _ _ => dest < st.nodes.length ∧
                               st.nodes[dest]!.isSome = true
        | .global _ => False)
    · exact (invar_local A pcall0 cparams crypto codec st tr qy hh h2 h3 h4 hva
          (by rcases tr with ⟨⟨g⟩ | ⟨d, c, l⟩, a⟩ <;> [exact hh.elim; exact hI hh])
          hz).2.2.1
    · exact (invar_byzantine A pcall0 cparams crypto codec st tr qy hh h3 hva hz.1).2.2.1
  obtain ⟨hp1, hp2, hlen, -⟩ :=
    nextState_params A pcall0 cparams crypto codec st tr qy
  have hdl : st.extra.second.a.first.done.length = st.nodes.length := h3.2.1.1
  generalize hst' : nextState A pcall0 cparams crypto codec st tr qy = st'
    at hmono hp1 hp2 hlen
  unfold RepliedIsLog
  have hold : ∀ x ∈ st.extra.first.replied,
      ∃ v, (st'.extra.second.a.first.done[x.2.1]!)[x.2.2.1]? = some v ∧
        x.2.2.2 = A.rcodec.enc v := by
    intro x hx
    obtain ⟨v, hv, he⟩ := h6 x hx
    have hi := lt_of_done_some (T := A.toServiceType)
      (AbstractReplica.LogState.logged (T := A.toServiceType) st.extra.second.a.first)
      _ _ _ hv
    have hi' : x.2.1 < st.nodes.length := by rw [← hdl]; exact hi
    exact ⟨v, done_some_extends _ _ _ _ _ _ hmono hi' hv, he⟩
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · have e := child_step_global_replied A pcall0 cparams crypto codec st
      ⟨.global g, abs⟩ qy trivial
    rw [hst'] at e
    rw [e]
    exact hold
  have hrep : st'.extra.first.replied =
      (AbstractFrontend.nextBase (fepCall pcall0 codec) crypto (fSt st)
        (fTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy)).replied
      := by
    rw [← hst']
    obtain ⟨hfe, -⟩ := child_step_local_fe A pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy trivial
    rw [hfe]
  intro x hx
  rw [hrep] at hx
  by_cases hh : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
  · obtain ⟨-, -, -, -, -, -, hsome, -, -, -, hstep⟩ :=
      ls_local A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy hh h2
        hva hz
    have hs' : (nextState A pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy).nodes[dest]!.isSome = true :=
      (hsome dest hh.1).trans hh.2
    obtain ⟨-, hzero, hmem⟩ := hstep hh hs'
    have key : ∀ kr ∈ (match (fTr A pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ qy).base with
        | .local_ _ fctx _ => fctx.results ()
        | .global _ => []), kr.1.1 < st.nodes.length →
        ∃ v, (st'.extra.second.a.first.done[kr.1.1]!)[kr.1.2]? = some v ∧
          kr.2 = A.rcodec.enc v := by
      rcases hv : toM st dest with _ | i
      · have hfb := (hzero hv).2.2
        generalize fTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
          qy = ftr at hfb ⊢
        rcases ftr with ⟨⟨fg0⟩ | ⟨dst', fctx, fl⟩, fabs⟩
        · exact hfb.elim
        obtain ⟨-, -, hres⟩ := hfb
        simp only
        rw [hres]
        intro kr hkr
        cases hkr
      obtain ⟨s, -, hsi, -, -, hfb, -⟩ := hmem i hv
      simp only [(hI hh).1] at hfb
      generalize fTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy = ftr at hfb ⊢
      rcases ftr with ⟨⟨fg0⟩ | ⟨dst', fctx, fl⟩, fabs⟩
      · exact hfb.elim
      obtain ⟨-, -, hRf⟩ := hfb
      simp only
      intro kr hkr hi'
      generalize AbstractReplica.advancedAt _ _ _ _ _ _ _ = a at hRf
      rcases a with _ | adv
      · rw [hRf] at hkr; cases hkr
      · obtain ⟨-, v, hv, he⟩ := (hRf.1 kr hkr hi')
        exact ⟨v, done_some_extends _ _ _ _ _ _ hmono hi' hv, he⟩
    obtain ⟨c3, l3, hb3⟩ :=
      child_dest A pcall0 cparams crypto codec st dest ctx l abs qy
    have hfh : ∃ node, HonestNode (fSt st).nodes dest node := fe_honest st dest hh
    generalize fTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy = ftr at hb3 key hx
    rcases ftr with ⟨fbase, fabs⟩
    simp only at hb3
    subst hb3
    have e : (AbstractFrontend.nextBase (fepCall pcall0 codec) crypto (fSt st)
        ⟨.local_ dest c3 l3, fabs⟩).replied =
        AbstractFrontend.nextReplied (fSt st) ⟨.local_ dest c3 l3, fabs⟩ := by
      simp only [AbstractFrontend.nextBase, hfh, not_true_eq_false, ↓reduceIte]
    rw [e] at hx
    simp only [AbstractFrontend.nextReplied] at hx
    split_ifs at hx with hc
    · rcases hx with hx | hx
      · exact hold x hx
      · obtain ⟨-, hi, hm⟩ := hx
        have hi' : x.2.1 < st.nodes.length := by
          rw [(nodes_honest_fe st).1] at hi; exact hi
        exact key _ hm hi'
    · exact hold x hx
  · obtain ⟨c3, l3, hb3⟩ :=
      child_dest A pcall0 cparams crypto codec st dest ctx l abs qy
    have hnf : ¬ ∃ node, HonestNode (fSt st).nodes dest node := by
      rw [honestNode_iff_guard, (nodes_honest_fe st).1]
      intro h0
      exact hh ⟨h0.1, by rw [← (nodes_honest_fe st).2.1 dest h0.1]; exact h0.2⟩
    simp only [AbstractFrontend.nextBase, hb3, hnf, not_false_eq_true,
      ↓reduceIte] at hx
    exact hold x hx

theorem range_countP_meet (n : Nat) (p q : Nat → Bool)
    (h : n < (List.range n).countP p + (List.range n).countP q) :
    ∃ i, i < n ∧ p i = true ∧ q i = true := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    rw [List.range_succ, List.countP_append, List.countP_append] at h
    by_cases hp : p n = true <;> by_cases hq : q n = true
    · exact ⟨n, by omega, hp, hq⟩
    all_goals
      simp only [List.countP_singleton, hp, hq, Bool.false_eq_true,
        ↓reduceIte] at h
      obtain ⟨i, hi, h1, h2⟩ := ih (by omega)
      exact ⟨i, by omega, h1, h2⟩

theorem countP_range_getElem! {α : Type} [Inhabited α] (l : List α)
    (f : α → Bool) :
    l.countP f = (List.range l.length).countP (fun i => f l[i]!) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [List.countP_cons, List.countP_map, ih, Function.comp_def,
      List.getElem!_cons_succ, List.getElem!_cons_zero]

theorem super_honest {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result)
    (hs : HonestSuper st) (hsub : ZeroExtensionRanks.Sub (rDir st) (nDir st))
    (m : Dafny.Map NodeID Runtime.Message)
    (r : Runtime.Message)
    (h : Quorum.superminority (repsOf st).length
      (FrontendAPI.countFor (repsOf st) m r) = true) :
    ∃ (i : NodeID) (s : StackNode Machine Result), HonestNode (sSt st).nodes i s ∧
      m.get? (toF st i) = some r ∧ toF st i < st.nodes.length ∧
      st.nodes[toF st i]!.isSome = true := by
  obtain ⟨hs, hR⟩ := hs
  have hnd : (repsOf st).Nodup := by rw [hR]; exact List.nodup_range.filter _
  have hA : FrontendAPI.countFor (repsOf st) m r =
      ((repsOf st).toFinset.filter (fun j => (m.get? j == some r) = true)).card := by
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
  have hguard : ∀ i, i < (rDir st).size → ((sSt st).nodes[i]!).isSome = true →
      ∃ s, HonestNode (sSt st).nodes i s ∧ toF st i < st.nodes.length ∧
        st.nodes[toF st i]!.isSome = true := by
    intro i hi hsm
    have hg : i < (sSt st).nodes.length ∧ ((sSt st).nodes[i]!).isSome = true :=
      ⟨by rw [sSt_nodes_length]; exact hi, hsm⟩
    obtain ⟨s, hsi⟩ := honestNode_iff_guard.2 hg
    obtain ⟨-, f, hf⟩ := (honest_sSt st i s).1 hsi
    exact ⟨s, hsi, hf.lt, hf.isSome⟩
  have himg : ((Finset.range (rDir st).size).filter
      (fun i => ((sSt st).nodes[i]!).isSome = true)).image (toF st) ⊆
      (repsOf st).toFinset := by
    intro j hj
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨i, ⟨hi, hsm⟩, rfl⟩ := hj
    obtain ⟨-, -, hlt, -⟩ := hguard i hi hsm
    rw [List.mem_toFinset, hR, List.mem_filter, List.mem_range]
    exact ⟨hlt, by rw [toM_toF hsub hi]; rfl⟩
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
  have hlt : (repsOf st).toFinset.card <
      ((repsOf st).toFinset.filter (fun j => (m.get? j == some r) = true)).card +
      (((Finset.range (rDir st).size).filter
        (fun i => ((sSt st).nodes[i]!).isSome = true)).image (toF st)).card := by
    unfold Quorum.supermajority at hs
    unfold Quorum.superminority at h
    rw [hH] at hs
    rw [hA] at h
    rw [hcard_img]
    simp only [decide_eq_true_eq] at hs h
    omega
  obtain ⟨j, hj⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (Finset.filter_subset _ _) himg hlt
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_image] at hj
  obtain ⟨⟨-, hm⟩, i, hi, rfl⟩ := hj
  rw [Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨s, hsi, hlt, hsm⟩ := hguard i hi.1 hi.2
  exact ⟨i, s, hsi, by simpa using hm, hlt, hsm⟩

theorem accepted_is_log {P1 P3 P5 : Type} (A : ReplicationServiceAPI.App)
    (st : State P1 P3 P5 A.Machine A.Result) (id : NodeID)
    (fn : AbstractFrontend.Node)
    (rd : Option FrontendAPI.ReplyReading)
    (h1 : RepliedIsLog A st) (hs : HonestSuper st)
    (hsub : ZeroExtensionRanks.Sub (rDir st) (nDir st))
    (hsound : AbstractFrontend.RepliesSound (fSt st) id fn)
    (hauth : ∀ (h i : NodeID) (c : Counter) (r : Runtime.Message),
      rd = some (h, i, c, r) → (∃ n, HonestNode (fSt st).nodes h n) →
        (h, i, c, r) ∈ st.extra.first.replied)
    (c : Counter) (r : Runtime.Message)
    (h3 : (c, r) ∈ (FrontendAPI.collect (repsOf st) id
      fn.notified fn.submitted fn.replies rd).2.2) :
    ∃ v, (st.extra.second.a.first.done[id]!)[c]? = some v ∧
      r = A.rcodec.enc v := by
  obtain ⟨h, -, hR⟩ := AbstractFrontend.collect_accepted_replied _ _ _ _ _ rd
    (fun h => h < st.nodes.length ∧ st.nodes[h]!.isSome = true)
    st.extra.first.replied
    (fun m r hsm => by
      obtain ⟨i, -, -, hi, h1, h2⟩ := super_honest st hs hsub m r hsm
      exact ⟨toF st i, hi, h1, h2⟩)
    (fun c h r hg hPh => hsound c h r hg (fe_honest st h hPh))
    (fun h i c r hrd hPh => hauth h i c r hrd (fe_honest st h hPh)) c r h3
  exact h1 (h, id, c, r) hR

theorem keyed_slice {α β : Type} (enc : α → β) (D : List α) :
    ∀ (acc : List (Nat × β)) (n : Nat),
    (∀ p ∈ acc, ∃ v, D[p.1]? = some v ∧ p.2 = enc v) →
    acc.map (·.1) = List.range' n acc.length →
    (0 < acc.length → n + acc.length ≤ D.length) ∧
      acc.map (·.2) = (Dafny.Seq.slice D n (n + acc.length)).map enc := by
  intro acc
  induction acc with
  | nil =>
    intro n _ _
    exact ⟨fun h => absurd h (Nat.lt_irrefl 0), by simp [Dafny.Seq.slice]⟩
  | cons p acc ih =>
    intro n h1 h2
    simp only [List.map_cons, List.length_cons, List.range'_succ,
      List.cons.injEq] at h2
    obtain ⟨hp, h2⟩ := h2
    obtain ⟨v, hv, hpv⟩ := h1 p List.mem_cons_self
    rw [hp] at hv
    have hn : n < D.length := (List.getElem?_eq_some_iff.mp hv).1
    have hvn : D[n] = v := (List.getElem?_eq_some_iff.mp hv).2
    obtain ⟨i1, i2⟩ := ih (n + 1) (fun q hq => h1 q (List.mem_cons_of_mem _ hq))
      h2
    rw [List.length_cons]
    refine ⟨fun _ => ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos acc.length with h0 | h0
      · omega
      · have := i1 h0; omega
    · simp only [List.map_cons, Dafny.Seq.slice] at i2 ⊢
      rw [show n + (acc.length + 1) - n = acc.length + 1 by omega,
        List.drop_eq_getElem_cons hn, List.take_succ_cons, List.map_cons, hvn,
        ← hpv, i2, show n + 1 + acc.length - (n + 1) = acc.length by omega]

theorem accepted_slice {P1 P3 P5 : Type} (A : ReplicationServiceAPI.App)
    (st : State P1 P3 P5 A.Machine A.Result) (id : NodeID)
    (fn : AbstractFrontend.Node)
    (rd : Option FrontendAPI.ReplyReading)
    (h1 : RepliedIsLog A st) (hs : HonestSuper st)
    (hsub : ZeroExtensionRanks.Sub (rDir st) (nDir st))
    (hsound : AbstractFrontend.RepliesSound (fSt st) id fn)
    (hauth : ∀ (h i : NodeID) (c : Counter) (r : Runtime.Message),
      rd = some (h, i, c, r) → (∃ n, HonestNode (fSt st).nodes h n) →
        (h, i, c, r) ∈ st.extra.first.replied) :
    let acc := (FrontendAPI.collect (repsOf st) id
      fn.notified fn.submitted fn.replies rd).2.2
    let D := st.extra.second.a.first.done[id]!
    (0 < acc.length → fn.notified + acc.length ≤ D.length) ∧
      acc.map (·.2) =
        (Dafny.Seq.slice D fn.notified (fn.notified + acc.length)).map
          A.rcodec.enc :=
  keyed_slice A.rcodec.enc _ _ fn.notified
    (fun p hp => accepted_is_log A st id fn rd h1 hs hsub hsound hauth p.1 p.2 hp)
    (AbstractFrontend.collect_keys _ _ _ _ _ _)

theorem notifiedLe_step {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App)
    [DecidableEq A.Operation] [DecidableEq A.Machine] [DecidableEq A.Result]
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : InvarHelper A st)
    (h4 : Codec.Invertible A.opcodec)
    (h6 : RepliedIsLog A st) (h7 : NotifiedLe A st)
    (hva : VouchedAuthentic st) (hs : HonestSuper st)
    (hI : ∀ {i : Nat}, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      SizesFit st) (hz : ZShape crypto st) :
    NotifiedLe A (nextState A pcall0 cparams crypto codec st tr qy) := by
  have hmono : DoneExtends st.nodes.length
      (AbstractReplica.LogState.logged (T := A.toServiceType) st.extra.second.a.first)
      (AbstractReplica.LogState.logged (T := A.toServiceType)
        (nextState A pcall0 cparams crypto codec st tr qy).extra.second.a.first) := by
    by_cases hh : (match tr.base with
        | .local_ dest _ _ => dest < st.nodes.length ∧
                               st.nodes[dest]!.isSome = true
        | .global _ => False)
    · exact (invar_local A pcall0 cparams crypto codec st tr qy hh h2 h3 h4 hva
          (by rcases tr with ⟨⟨g⟩ | ⟨d, c, l⟩, a⟩ <;> [exact hh.elim; exact hI hh])
          hz).2.2.1
    · exact (invar_byzantine A pcall0 cparams crypto codec st tr qy hh h3 hva hz.1).2.2.1
  obtain ⟨-, -, hlen, hsome⟩ :=
    nextState_params A pcall0 cparams crypto codec st tr qy
  intro id hid'
  have hid1 : id < st.nodes.length := by rw [← hlen]; exact hid'.1
  have hid : id < st.nodes.length ∧ st.nodes[id]!.isSome = true :=
    ⟨hid1, by rw [← hsome id hid1]; exact hid'.2⟩
  suffices hpre : ((nextState A pcall0 cparams crypto codec st tr qy).nodes[id]!.get
      hid'.2).first.notified ≤ (st.extra.second.a.first.done[id]!).length by
    exact hpre.trans (hmono id hid1).1
  by_cases hh : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
                             st.nodes[dest]!.isSome = true
      | .global _ => False)
  swap
  · have e := (invar_byzantine A pcall0 cparams crypto codec st tr qy hh h3
      hva hz.1).2.2.2.2.1
    have e1 : (nextState A pcall0 cparams crypto codec st tr qy).nodes[id]! =
        st.nodes[id]! := by rw [e]
    rw [option_get_congr e1 hid'.2 hid.2]
    exact h7 id hid
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact hh.elim
  have hq : qy.isSome = true := h2.1.mp hh
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
  have hqv := h2.2 q rfl
  obtain ⟨-, hnodef⟩ := child_step_local_fe A pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial
  have e0 := hnodef id hid hid'.2
  rw [congrArg AbstractFrontend.Node.notified e0,
    AbstractFrontend.nextNode_notified]
  have hpre := h7 id hid
  obtain ⟨c3, l3, hb3⟩ :=
    child_dest A pcall0 cparams crypto codec st dest ctx l abs (some q)
  rw [hb3]
  dsimp only
  split_ifs with hc
  · obtain ⟨rfl, -⟩ := hc
    have hqf := query_parts_fe A pcall0 crypto codec st id
      (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q hqv hh
    obtain ⟨-, -, -, -, -, -, -, hRA, hRS⟩ := hqf
    have hk := accepted_slice A st id (st.nodes[id]!.get hid.2).first
      (AbstractFrontend.readingOf (fepCall pcall0 codec) (fSt st).extra.priv
        (EnumeratedNetwork.transitionEvent crypto (.local_ id c3 l3)))
      h6 hs hz.1 hRS (fun h i c r hrd hh' => by
        unfold AbstractFrontend.readingOf at hrd
        split at hrd
        · exact hRA _ _ h i c r hrd hh'
        · cases hrd)
    dsimp only at hk
    rw [show (fSt st).extra.params.replicas = repsOf st from rfl]
    rcases Nat.eq_zero_or_pos (FrontendAPI.collect (repsOf st) id
        (st.nodes[id]!.get hid.2).first.notified
        (st.nodes[id]!.get hid.2).first.submitted
        (st.nodes[id]!.get hid.2).first.replies
        (AbstractFrontend.readingOf (fepCall pcall0 codec) (fSt st).extra.priv
          (EnumeratedNetwork.transitionEvent crypto (.local_ id c3 l3)))).2.2.length
        with h0 | h0
    · rw [h0, Nat.add_zero]; exact hpre
    · exact hk.1 h0
  · exact hpre

end ReplicationServiceRestriction
