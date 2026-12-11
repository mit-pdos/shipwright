import Lib4.ReplicationService.Replied
import Lib4.Replica.Covers

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum ViewValue Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ReplicationServiceRestriction

def IsTimeoutE (e : Runtime.Event) : Prop :=
  match e with
  | .timeout _ => True
  | _ => False

theorem accepted_executed {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) (id : NodeID)
    (fn : AbstractFrontend.Node)
    (rd : Option FrontendAPI.ReplyReading)
    (h8 : ResultsOk st) (hs : HonestSuper st)
    (hsub : ZeroExtensionRanks.Sub (rDir st) (nDir st))
    (hsound : AbstractFrontend.RepliesSound (fSt st) id fn)
    (hauth : ∀ (h i : NodeID) (c : Counter) (r : Runtime.Message),
      rd = some (h, i, c, r) → (∃ n, HonestNode (fSt st).nodes h n) →
        (h, i, c, r) ∈ st.extra.first.replied)
    (h0 : 0 < (FrontendAPI.collect (repsOf st) id
      fn.notified fn.submitted fn.replies rd).2.2.length) :
    ∃ (i : NodeID) (s : StackNode Machine Result), HonestNode (sSt st).nodes i s ∧
      fn.notified + (FrontendAPI.collect (repsOf st) id
        fn.notified fn.submitted fn.replies rd).2.2.length ≤
      s.frontier id := by
  have hkeys := AbstractFrontend.collect_keys (repsOf st) id fn.notified
    fn.submitted fn.replies rd
  have hmem : ∀ c r, (c, r) ∈ (FrontendAPI.collect (repsOf st) id
      fn.notified fn.submitted fn.replies rd).2.2 →
      ∃ h, (h < st.nodes.length ∧ st.nodes[h]!.isSome = true) ∧
        (h, id, c, r) ∈ st.extra.first.replied := fun c r hx =>
    AbstractFrontend.collect_accepted_replied _ _ _ _ _ rd
      (fun h => h < st.nodes.length ∧ st.nodes[h]!.isSome = true)
      st.extra.first.replied
      (fun m r hsm => by
        obtain ⟨i, -, -, hi, h1, h2⟩ := super_honest st hs hsub m r hsm
        exact ⟨toF st i, hi, h1, h2⟩)
      (fun c h r hg hPh => hsound c h r hg (fe_honest st h hPh))
      (fun h i c r hrd hPh => hauth h i c r hrd (fe_honest st h hPh)) c r hx
  generalize hacl : (FrontendAPI.collect (repsOf st) id
      fn.notified fn.submitted fn.replies rd).2.2 = acl at h0 hkeys hmem
  obtain ⟨pr, hpr, hkey⟩ : ∃ pr ∈ acl,
      pr.1 = fn.notified + (acl.length - 1) := by
    refine ⟨acl[acl.length - 1]'(by omega), List.getElem_mem _, ?_⟩
    have e := congrArg (fun l => l[acl.length - 1]?) hkeys
    simp only [List.getElem?_map] at e
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_range' (by omega)] at e
    simp only [Option.map_some, Nat.one_mul] at e
    exact Option.some.inj e
  obtain ⟨h, hh, hR⟩ := hmem pr.1 pr.2 hpr
  obtain ⟨i, s, -, hsi, -, hk⟩ := h8.1 h hh id _ _ hR
  rw [hkey] at hk
  have hk' : (fn.notified : Nat) + (acl.length - 1 : Nat) <
      s.frontier id := hk
  have e1 : acl.length = (acl.length - 1) + 1 := (Nat.sub_add_cancel h0).symm
  refine ⟨i, s, hsi, ?_⟩
  calc fn.notified + acl.length = fn.notified + (acl.length - 1) + 1 := by
        rw [Nat.add_assoc, ← e1]
    _ ≤ _ := hk'

theorem fe_runs {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) (dest : NodeID)
    (ctx : ReplicationServiceAPI.Context A.Operation)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P1 P3 P5)
    (q : Query A.Result)
    (hh : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
    (hseat : Seated st)
    (hnt : ¬ IsTimeoutE (EnumeratedNetwork.transitionEvent crypto
      (.local_ dest ctx l))) (n : AbstractFrontend.Node) :
    AbstractFrontend.Runs (fSt st)
      (fTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ (some q)) n := by
  have hfl := (child_labels A pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial hh rfl hseat).2.2
  rw [hfl]
  cases l with
  | timeout t => exact absurd trivial hnt
  | message cr s m p => unfold relabel; split_ifs <;> trivial
  | interrupt => unfold relabel; split_ifs <;> trivial

theorem fe_replied_local {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) (dest : NodeID)
    (ctx : ReplicationServiceAPI.Context A.Operation)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P1 P3 P5)
    (qy : Option (Query A.Result))
    (hh : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :
    (nextState A pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy).extra.first.replied =
      AbstractFrontend.nextReplied (fSt st)
        (fTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy) := by
  obtain ⟨hfe, -⟩ := child_step_local_fe A pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ qy trivial
  rw [hfe]
  obtain ⟨c3, l3, hb3⟩ :=
    child_dest A pcall0 cparams crypto codec st dest ctx l abs qy
  have hfh : ∃ node, HonestNode (fSt st).nodes dest node := fe_honest st dest hh
  simp only [AbstractFrontend.nextBase, hb3, hfh, not_true_eq_false,
    ↓reduceIte]

theorem honest_iff_of_isSome {T U : Type} {l : List (Option T)}
    {l' : List (Option U)} (h : l'.map Option.isSome = l.map Option.isSome)
    (j : Nat) : (∃ a, HonestNode l' j a) ↔ ∃ b, HonestNode l j b := by
  have key : ∀ {V : Type} (m : List (Option V)),
      (∃ a, HonestNode m j a) ↔ (m.map Option.isSome)[j]? = some true := by
    intro V m
    unfold HonestNode
    rw [List.getElem?_map]
    rcases m[j]? with _ | _ | a <;> simp
  rw [key, key, h]

theorem resultsOk_step {LM P1 P3 P5 Nonce : Type}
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
    (h8 : ResultsOk st) (hva : VouchedAuthentic st) (hs : HonestSuper st)
    (hI : ∀ {i : Nat}, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      SizesFit st) (hz : ZShape crypto st) :
    ResultsOk (nextState A pcall0 cparams crypto codec st tr qy) := by
  have h8' := h8
  obtain ⟨hR, hC, hN⟩ := h8
  obtain ⟨hp1, hp2, hlen, hsome⟩ :=
    nextState_params A pcall0 cparams crypto codec st tr qy
  obtain ⟨-, -, -, -, -, hF⟩ := nextState_zdirs A pcall0 cparams crypto codec st tr qy
  have hEx := honest_iff_of_isSome
    (sSt_isSome_next A pcall0 cparams crypto codec st tr qy)
  by_cases hh : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
                             st.nodes[dest]!.isSome = true
      | .global _ => False)
  swap
  ·
    have e1 := (invar_byzantine A pcall0 cparams crypto codec st tr qy hh h3
      hva hz.1).2.2.2.2.1
    have e2 : (nextState A pcall0 cparams crypto codec st tr qy).extra.first.replied =
        st.extra.first.replied := by
      rcases tr with ⟨base, abs⟩
      rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
      · exact child_step_global_replied A pcall0 cparams crypto codec st
          ⟨.global g, abs⟩ qy trivial
      · obtain ⟨hfe, -⟩ := child_step_local_fe A pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ qy trivial
        rw [hfe]
        obtain ⟨c3, l3, hb3⟩ :=
          child_dest A pcall0 cparams crypto codec st dest ctx l abs qy
        have hnf : ¬ ∃ node, HonestNode (fSt st).nodes dest node := by
          rw [honestNode_iff_guard, (nodes_honest_fe st).1]
          intro h0
          exact hh ⟨h0.1, by rw [← (nodes_honest_fe st).2.1 dest h0.1]; exact h0.2⟩
        simp only [AbstractFrontend.nextBase, hb3, hnf, not_false_eq_true,
          ↓reduceIte]
        rfl
    have hsn : (sSt (nextState A pcall0 cparams crypto codec st tr qy)).nodes =
        (sSt st).nodes := by
      obtain ⟨-, -, hnd, hrd, -, -⟩ :=
        nextState_zdirs A pcall0 cparams crypto codec st tr qy
      rw [sSt_nodes, sSt_nodes, hnd, hrd, e1]
    have hH : ∀ i, i < (nextState A pcall0 cparams crypto codec st tr qy).nodes.length ∧
        (nextState A pcall0 cparams crypto codec st tr qy).nodes[i]!.isSome = true →
        i < st.nodes.length ∧ st.nodes[i]!.isSome = true := by
      intro i hi; rw [← e1]; exact hi
    refine ⟨fun h hh' src k r hm => ?_, fun i s hsi src c hsrc hj hc1 => ?_,
      fun src hs' => ?_⟩
    · rw [e2] at hm
      obtain ⟨i, s, hi, hsi, a, b⟩ := hR h (hH h hh') src k r hm
      exact ⟨i, s, by rw [hF]; exact hi, by rw [hsn]; exact hsi,
        by rw [e1]; exact a, b⟩
    · rw [e2, hF]
      rw [hsn] at hsi
      rw [hp1] at hc1
      exact hC i s hsi src c (by rw [← e1]; exact hsrc) hj hc1
    · obtain ⟨i, s, hsi, hle⟩ := hN src (hH src hs')
      refine ⟨i, s, by rw [hsn]; exact hsi, ?_⟩
      rw [option_get_congr (by rw [e1]) hs'.2 (hH src hs').2]
      exact hle
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact hh.elim
  have hq : qy.isSome = true := h2.1.mp hh
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
  have hqv := h2.2 q rfl
  obtain ⟨-, -, -, -, -, -, -, -, hsother, -, hstep⟩ :=
    ls_local A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ (some q)
      hh h2 hva hz
  obtain ⟨-, hnodef⟩ := child_step_local_fe A pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial
  have hrep := fe_replied_local A pcall0 cparams crypto codec st dest ctx l abs
    (some q) hh
  have hfr : ∀ n, ¬ IsTimeoutE (EnumeratedNetwork.transitionEvent crypto
      (.local_ dest ctx l)) → AbstractFrontend.Runs (fSt st)
        (fTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
          (some q)) n := fun n hnt =>
    fe_runs A pcall0 cparams crypto codec st dest ctx l abs q hh hz.2.2 hnt n
  obtain ⟨-, -, -, -, -, -, -, hRA, hRS⟩ := query_parts_fe A pcall0 crypto codec st
    dest (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q hqv hh
  have hs' : (nextState A pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ (some q)).nodes[dest]!.isSome = true := by
    rw [hsome dest hh.1]; exact hh.2
  obtain ⟨-, hzero, hmem⟩ := hstep hh hs'
  obtain ⟨c3, l3, hb3⟩ :=
    child_dest A pcall0 cparams crypto codec st dest ctx l abs (some q)
  generalize hst' : nextState A pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) = st'
    at hp1 hp2 hlen hsome hsother hrep hs' hzero hmem hnodef hF hEx
  generalize hftr : fTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
    (some q) = ftr at hb3 hzero hmem hrep hnodef hfr
  rcases ftr with ⟨fb, fabs⟩
  simp only at hb3
  subst hb3
  have hH : ∀ i, i < st'.nodes.length ∧ st'.nodes[i]!.isSome = true →
      i < st.nodes.length ∧ st.nodes[i]!.isSome = true := fun i hi =>
    ⟨by rw [← hlen]; exact hi.1, by rw [← hsome i (by rw [← hlen]; exact hi.1)]; exact hi.2⟩
  have hsubR : ∀ x ∈ st.extra.first.replied, x ∈ st'.extra.first.replied := by
    intro x hx
    rw [hrep]
    simp only [AbstractFrontend.nextReplied]
    split_ifs
    · exact Or.inl hx
    · exact hx
  have hpart3 : (∀ j s0 s', HonestNode (sSt st).nodes j s0 →
      HonestNode (sSt st').nodes j s' → ∀ src, src < st.nodes.length →
      s0.frontier src ≤
        s'.frontier src) →
      ∀ (src : NodeID) (hs : src < st'.nodes.length ∧ st'.nodes[src]!.isSome = true),
      ∃ (j : NodeID) (s' : StackNode A.Machine A.Result),
        HonestNode (sSt st').nodes j s' ∧
        (st'.nodes[src]!.get hs.2).first.notified ≤
          s'.frontier src := by
    intro hmono src hsrc'
    have hs0 := hH src hsrc'
    have hpast : ∀ n, (∃ (j : NodeID) (s : StackNode A.Machine A.Result),
        HonestNode (sSt st).nodes j s ∧
        n ≤ s.frontier src) →
        ∃ (j : NodeID) (s' : StackNode A.Machine A.Result),
          HonestNode (sSt st').nodes j s' ∧
          n ≤ s'.frontier src := by
      rintro n ⟨j, s, hsj, hle⟩
      obtain ⟨s', hs'j⟩ := (hEx j).2 ⟨s, hsj⟩
      exact ⟨j, s', hs'j, le_trans hle (hmono j s s' hsj hs'j src hs0.1)⟩
    rw [congrArg AbstractFrontend.Node.notified (hnodef src hs0 hsrc'.2),
      AbstractFrontend.nextNode_notified]
    dsimp only
    split_ifs with hc
    · obtain ⟨rfl, -⟩ := hc
      rw [show (fSt st).extra.params.replicas = repsOf st from rfl]
      rcases Nat.eq_zero_or_pos (FrontendAPI.collect (repsOf st) src
          (st.nodes[src]!.get hs0.2).first.notified
          (st.nodes[src]!.get hs0.2).first.submitted
          (st.nodes[src]!.get hs0.2).first.replies
          (AbstractFrontend.readingOf (fepCall pcall0 codec) (fSt st).extra.priv
            (EnumeratedNetwork.transitionEvent crypto (.local_ src c3 l3)))).2.2.length
          with h0 | h0
      · rw [h0, Nat.add_zero]
        exact hpast _ (hN src hs0)
      · exact hpast _ (accepted_executed st src _ _ h8' hs hz.1 hRS
          (fun h i c r hrd hh' => by
            unfold AbstractFrontend.readingOf at hrd
            split at hrd
            · exact hRA _ _ h i c r hrd hh'
            · cases hrd) h0)
    · exact hpast _ (hN src hs0)
  rcases hv : toM st dest with _ | i
  ·
    obtain ⟨-, hsn, hfb⟩ := hzero hv
    obtain ⟨-, -, hres⟩ := hfb
    have hrep0 : ∀ x ∈ st'.extra.first.replied, x ∈ st.extra.first.replied := by
      intro x hx
      rw [hrep] at hx
      simp only [AbstractFrontend.nextReplied] at hx
      split_ifs at hx
      · rcases hx with hx | ⟨-, -, hm⟩
        · exact hx
        · rw [hres] at hm; cases hm
      · exact hx
    refine ⟨fun h hh' src k r hm => ?_, fun j s hsj src c hsrc hj hc1 => ?_,
      hpart3 ?_⟩
    · obtain ⟨j, s, hj, hsj, a, b⟩ := hR h (hH h hh') src k r (hrep0 _ hm)
      exact ⟨j, s, by rw [hF]; exact hj, by rw [hsn]; exact hsj,
        by rw [hlen]; exact a, b⟩
    · rw [hsn] at hsj
      rw [hp1] at hc1
      rw [hF]
      obtain ⟨r, hr⟩ := hC j s hsj src c (by rw [← hlen]; exact hsrc) hj hc1
      exact ⟨r, hsubR _ hr⟩
    · intro j s0 s' h0 h1 src _
      rw [hsn] at h1
      obtain rfl := HonestNode.unique h0 h1
      exact le_refl _
  obtain ⟨s, -, hsi, hlb, hnone, hfb, hex', hfirst⟩ := hmem i hv
  simp only [(hI hh).1] at hlb hfb
  obtain ⟨hal, -⟩ := h3.2.2.2 i s hsi
  have hI' : (sSt st).extra.first.params.issuers = st.nodes.length := (hI hh).1
  have htoF : toF st i = dest := (ZeroExtensionRanks.toMember_some hv).2.2
  obtain ⟨-, -, hRf⟩ := hfb
  generalize hltr : lTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
    (some q) = ltr at hlb hfirst hnone hRf
  rcases ltr with ⟨⟨lg0⟩ | ⟨dst, lctx, ll⟩, labs⟩
  · exact hlb.elim
  obtain ⟨hdi, -, hrun, htime, -⟩ := hlb
  subst dst
  generalize hev : EnumeratedNetwork.transitionEvent crypto
    (EnumeratedNetwork.Transition.local_ dest ctx l) = evt
    at hrun htime hRf hfirst hfr hnone
  generalize hrn : RSMImplementation.logMessage codec evt = run
    at hrun hRf hnone
  simp only at hRf hfirst hnone
  generalize ha : AbstractReplica.advancedAt (AbstractProtocol2OptionalBroadcast.codec2 codec)
    (rpCall pcall0 codec (rDir st)) (sSt st) i evt lctx.checkRequest s = a
    at hRf hfirst hnone
  have hfront : ∀ s', HonestNode (sSt st').nodes i s' →
      s'.frontier = AbstractReplica.reachOf a s := by
    intro s' h1
    rw [hfirst s' h1]
    cases ll with
    | timeout t =>
      have hr : run = false := hrun.symm
      rw [hnone hr]; rfl
    | interrupt => rfl
    | message cr sm m p => rfl
  have hsome_run : ∀ adv, a = some adv → ¬ IsTimeoutE evt := by
    intro adv hadv ht
    have hr : run = false := by
      rw [← hrun]
      cases ll with
      | timeout t => rfl
      | _ => exact (htime.2 ht).elim
    rw [hnone hr] at hadv; cases hadv
  have hsame : ∀ j s0 s', HonestNode (sSt st).nodes j s0 →
      HonestNode (sSt st').nodes j s' → ¬ j = i → s' = s0 := by
    intro j s0 s' h0 h1 hji
    have h1' := hsother j s' h1 (by
      show ¬ toM st dest = some j
      rw [hv]
      intro he
      exact hji (Option.some.inj he).symm)
    rw [HonestNode.unique h0 h1']
  have hmonoAll : ∀ j s0 s', HonestNode (sSt st).nodes j s0 →
      HonestNode (sSt st').nodes j s' → ∀ src, src < st.nodes.length →
      s0.frontier src ≤ s'.frontier src := by
    intro j s0 s' h0 h1 src hsrc
    by_cases hji : j = i
    · have hij := hji.symm
      subst hij
      rw [HonestNode.unique h0 hsi, hfront s' h1, ← ha]
      exact (AbstractReplica.frontier_le_reachOf
        (AbstractProtocol2OptionalBroadcast.codec2 codec) (rpCall pcall0 codec (rDir st))
        (sSt st) i evt lctx.checkRequest s src (by rw [hI']; exact hsrc)).1
    · rw [hsame j s0 s' h0 h1 hji]
  have hnew : ¬ IsTimeoutE evt →
      ∀ (src c : Nat) (r : Runtime.Message), src < st.nodes.length →
      ((src, c), r) ∈ c3.results () → (dest, src, c, r) ∈ st'.extra.first.replied := by
    intro hnt src c r hs hm
    rw [hrep]
    simp only [AbstractFrontend.nextReplied]
    rw [ite_of_pos (hfr _ hnt)]
    exact Or.inr ⟨rfl, by rw [(nodes_honest_fe st).1]; exact hs, hm⟩
  refine ⟨fun h hh' src k r hm => ?_, fun j s' h1 src c hsrc hj hc1 => ?_,
    hpart3 hmonoAll⟩
  ·
    have hh0 := hH h hh'
    rw [hrep] at hm
    simp only [AbstractFrontend.nextReplied] at hm
    split_ifs at hm with hcnd
    · rcases hm with hm | hm
      · obtain ⟨j, s0, hj, h0, hs, hk⟩ := hR h hh0 src k r hm
        obtain ⟨s', h1⟩ := (hEx j).2 ⟨s0, h0⟩
        exact ⟨j, s', by rw [hF]; exact hj, h1, by rw [hlen]; exact hs,
          lt_of_lt_of_le hk (hmonoAll j s0 s' h0 h1 src hs)⟩
      · obtain ⟨hd, hsl, hmem⟩ := hm
        simp only at hd hsl hmem
        obtain ⟨s', h1⟩ := hex'
        have hsl' : src < st.nodes.length := by
          rw [(nodes_honest_fe st).1] at hsl; exact hsl
        refine ⟨i, s', by rw [hF, htoF, hd], h1, by rw [hlen]; exact hsl', ?_⟩
        rw [hfront s' h1]
        rcases a with _ | adv
        · rw [hRf] at hmem; exact absurd hmem List.not_mem_nil
        · exact (hRf.1 _ hmem hsl').1
    · obtain ⟨j, s0, hj, h0, hs, hk⟩ := hR h hh0 src k r hm
      obtain ⟨s', h1⟩ := (hEx j).2 ⟨s0, h0⟩
      exact ⟨j, s', by rw [hF]; exact hj, h1, by rw [hlen]; exact hs,
        lt_of_lt_of_le hk (hmonoAll j s0 s' h0 h1 src hs)⟩
  ·
    rw [hlen] at hsrc
    rw [hp1] at hc1
    rw [hF]
    by_cases hji : j = i
    swap
    · obtain ⟨s0, h0⟩ := (hEx j).1 ⟨s', h1⟩
      rw [hsame j s0 s' h0 h1 hji] at hj hc1
      obtain ⟨r, hr⟩ := hC j s0 h0 src c hsrc hj hc1
      exact ⟨r, hsubR _ hr⟩
    have hij := hji.symm
    subst hij
    rw [htoF]
    rw [hfront s' h1] at hj hc1
    have hmo := AbstractReplica.frontier_le_reachOf
      (AbstractProtocol2OptionalBroadcast.codec2 codec) (rpCall pcall0 codec (rDir st))
      (sSt st) i evt lctx.checkRequest s src (by rw [hI']; exact hsrc)
    rw [ha] at hmo
    by_cases hlo : s.frontier src ≤ c
    · rcases a with _ | adv
      · exact absurd hj (Nat.not_lt_of_le hlo)
      · obtain ⟨r, hr'⟩ := hRf.2 src hsrc c hlo
          (by rw [← hal]; exact hc1) hj
        exact ⟨r, hnew (hsome_run adv rfl) src c r hsrc hr'⟩
    · obtain ⟨r, hr'⟩ := hC i s hsi src c hsrc (Nat.lt_of_not_le hlo)
        (le_trans hmo.1 hc1)
      rw [htoF] at hr'
      exact ⟨r, hsubR _ hr'⟩

theorem notified_step {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) (dest : NodeID)
    (ctx : ReplicationServiceAPI.Context A.Operation)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P1 P3 P5)
    (qy : Option (Query A.Result))
    (hh : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A).Qyp crypto
        codec pcall0) st (.local_ dest ctx l) qy)
    (hva : VouchedAuthentic st) (hz : ZShape crypto st)
    (h' : (nextState A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy).nodes[dest]!.isSome = true) :
    (((nextState A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy).nodes[dest]!.get h').first.notified =
      (st.nodes[dest]!.get hh.2).first.notified +
      (match EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) with
       | .message msg sigs =>
         if IsFEMsg codec msg then
           (FrontendAPI.collect (repsOf st) dest
             (st.nodes[dest]!.get hh.2).first.notified
             (st.nodes[dest]!.get hh.2).first.submitted
             (st.nodes[dest]!.get hh.2).first.replies
             ((fepCall pcall0 codec).reply st.extra.first.priv msg sigs)).2.2.length
         else 0
       | _ => 0)) ∧
    (RSMImplementation.logMessage codec
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) = false →
      ∀ (i : NodeID) (s s' : StackNode A.Machine A.Result), toM st dest = some i →
      HonestNode (sSt st).nodes i s →
      HonestNode (sSt (nextState A pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy)).nodes i s' →
      s'.frontier = s.frontier) := by
  have hq : qy.isSome = true := h2.1.mp hh
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
  refine ⟨?_, fun hrf => ?_⟩
  · obtain ⟨-, hnodef⟩ := child_step_local_fe A pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ (some q) trivial
    have hfl := (child_labels A pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ (some q) trivial hh rfl hz.2.2).2.2
    rw [congrArg AbstractFrontend.Node.notified (hnodef dest hh h'),
      AbstractFrontend.nextNode_notified, hfl,
      show (fSt st).extra.params.replicas = repsOf st from rfl]
    cases l with
    | timeout t =>
      rw [relabel_not_msg _ _ (fun h => h)]
      dsimp only
      split_ifs with hc
      · exact absurd hc (fun h => by exact h.2)
      · rfl
    | interrupt =>
      rw [relabel_not_msg _ _ (fun h => h)]
      dsimp only
      split_ifs with hc
      · rfl
      · exact absurd (by exact ⟨rfl, trivial⟩) hc
    | message cr s m p =>
      by_cases hm : IsFEMsg codec m
      · rw [relabel_keep _ _ (by simpa using hm)]
        dsimp only
        split_ifs with hc
        · show _ = _ + (if IsFEMsg codec m then _ else 0)
          rw [ite_of_pos hm]
          rfl
        · exact absurd (by exact ⟨rfl, trivial⟩) hc
      · rw [relabel_drop _ _ _ _ _ (by simpa using hm)]
        dsimp only
        split_ifs with hc
        · show _ = _ + (if IsFEMsg codec m then _ else 0)
          rw [ite_of_neg hm]
          rfl
        · exact absurd (by exact ⟨rfl, trivial⟩) hc
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, hstep⟩ :=
      ls_local A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ (some q)
        hh h2 hva hz
    intro i s s' hv hsi hs'i
    obtain ⟨-, -, hmem⟩ := hstep hh h'
    obtain ⟨s0, -, hs0, hlb, hnone, -, -, hfirst⟩ := hmem i hv
    have hf := hfirst s' hs'i
    rw [HonestNode.unique hs0 hsi] at hf hnone
    generalize hltr : lTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      (some q) = ltr at hlb hf hnone
    rcases ltr with ⟨⟨lg0⟩ | ⟨dst, lctx, ll⟩, labs⟩
    · exact hlb.elim
    obtain ⟨hdi, -, hrun, -⟩ := hlb
    subst dst
    simp only at hf hnone
    rw [hf]
    have ha := hnone hrf
    cases ll with
    | timeout t => rfl
    | interrupt => simp only [ha]; rfl
    | message cr sm m p => simp only [ha]; rfl

theorem replied_sub_step {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result)) :
    ∀ x ∈ st.extra.first.replied,
      x ∈ (nextState A pcall0 cparams crypto codec st tr qy).extra.first.replied := by
  intro x hx
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · rw [child_step_global_replied A pcall0 cparams crypto codec st
      ⟨.global g, abs⟩ qy trivial]
    exact hx
  · obtain ⟨hfe, -⟩ := child_step_local_fe A pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy trivial
    rw [hfe]
    obtain ⟨c3, l3, hb3⟩ :=
      child_dest A pcall0 cparams crypto codec st dest ctx l abs qy
    simp only [AbstractFrontend.nextBase, hb3]
    split_ifs with hc
    all_goals first
      | exact hx
      | (show x ∈ AbstractFrontend.nextReplied _ _
         simp only [AbstractFrontend.nextReplied, hb3]
         split_ifs
         · exact Or.inl hx
         · exact hx)

end ReplicationServiceRestriction
