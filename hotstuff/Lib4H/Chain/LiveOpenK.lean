import Lib4H.Chain.LiveTask
import Lib4H.Chain.LiveOpenA
import Lib4H.Chain.LiveOpenB
import Lib4H.Chain.LiveOpenC
import Lib4H.Chain.LiveOpenD
import Lib4H.Chain.LiveOpenE
import Lib4H.Chain.LiveOpenF
import Lib4H.Chain.LiveOpenG
import Lib4H.Chain.LiveOpenH
import Lib4H.Chain.LiveOpenI
import Lib4H.Chain.StaticLaws

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveOpenK

variable {M P Nonce : Type}

theorem proxy_msent (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (st : State P) (hI : ChainEdgeInvar pcall0 codec st) (w : View)
    (e : AbstractHotStuffView.ExtraState P) (he : st.extra w = some e)
    (hd : e.vdeadline.isSome = true) (node : AbstractHotStuffView.Node) :
    (AbstractHotStuffView.proxy (stAt st w e) node).xz.msent = true := by
  have hm := hI.2.2.2.2.deadlineMsent w e he hd
  rw [viewNodes_eq_nodesOverNat st.nodes w (hI.2.2.2.1 w).2] at hm
  simp only [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize, stAt]
  exact decide_eq_true hm

theorem nextViewDeadline_le {Nonce' : Type}
    (sp : AbstractHotStuffView.StateProxy P) (xz' : AbstractHotStuffView.Summary)
    (tr : AbstractHotStuffView.Transition P Nonce') (p : Bool)
    (hnv : xz'.nvdelivered = false) (hs : sp.stable = true) (hp : p = true)
    (hm : sp.xz.msent = true) (T : Runtime.Time) (hT : sp.extra.vdeadline = some T)
    (ht : sp.time ≤ T) :
    ∃ T', AbstractHotStuffView.nextViewDeadline sp xz' tr p = some T' ∧
      sp.time ≤ T' ∧ T' ≤ T := by
  unfold AbstractHotStuffView.nextViewDeadline
  simp only [hnv, hs, hp, hm, hT, Option.isSome_some, and_self, ite_true,
    Bool.false_eq_true, ite_false, Option.get!_some]
  split_ifs with h
  · exact ⟨_, rfl, h.2.1, h.2.2⟩
  · exact ⟨_, rfl, ht, le_rfl⟩

open LiveRegion LivePending LiveOpenA LiveOpenD LiveOpenE

theorem honest_to_viewNodes {nodes : List (Option Node)} {d : NodeID} {n : Node}
    (h : HonestNode nodes d n) (w : View) : HonestNode (viewNodes nodes w) d (viewNode n w) := by
  unfold HonestNode viewNodes
  rw [List.getElem?_map, show nodes[d]? = some (some n) from h]
  rfl

def PendNoPropose (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st tr qy w, PendNF pcall0 params crypto codec st tr qy w →
    ∀ exc, st.extra (frontier st) = some exc → ∀ node : AbstractHotStuffView.Node,
      ¬ AbstractHotStuffView.HonestSendTransitionOk
        (pcallAt pcall0 codec (frontier st)) crypto (AbstractHotStuffView.proxy (stAt st (frontier st) exc) node)
        (vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
          (rTr crypto codec tr qy).abs (frontier st))

theorem frontier_kept (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (hNP : PendNoPropose pcall0 params crypto codec)
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View) (h : PendNF pcall0 params crypto codec st tr qy w) :
    ∃ exc, (nextState pcall0 crypto codec st tr qy).extra (frontier st) = some exc ∧
      exc.send = none ∧ exc.cstable = true := by
  have h0 := h
  obtain ⟨⟨⟨hinv, hq, -⟩, hap⟩, hs, -, hF, hPend, -, -, -⟩ := h
  obtain ⟨-, ⟨exc, exp, id, lnode, hexc, hexp, hlead, hhon, -, hsend, hcs, -, -⟩, -, hSB,
    htime, hquiet⟩ := hPend
  cases hb : tr.base with
  | global g =>
    rw [KeptExtra.nextState_extra_global pcall0 crypto codec st qy hb]
    exact ⟨exc, hexc, hsend, hcs⟩
  | local_ d ctx l =>
    rw [Bridge.nextState_extra_local pcall0 crypto codec st qy hb]
    obtain ⟨e', he', hcase⟩ :=
      joinExtra_at pcall0 crypto codec st (rTr crypto codec tr qy) (frontier st) exc hexc
    refine ⟨e', he', ?_⟩
    rcases hcase with rfl | ⟨d', c, l', node, xz, hvb, hn, rfl⟩
    · exact ⟨hsend, hcs⟩
    have hT := viewTimelyStep_vtrAt pcall0 crypto codec st tr qy (ctx0 M P Nonce) hinv hF
      hq hap.liveStep hap.timely hexc hvb hn
    replace hT : AbstractHotStuffView.TimelyStep _ (vtrAt crypto codec (ctx0 M P Nonce) st
        (rTr crypto codec tr qy).base (rTr crypto codec tr qy).abs (frontier st)) := hT
    have hnp := hNP st tr qy w h0 exc hexc node
    have hlen : (viewNodes st.nodes (frontier st)).length = st.nodes.length := by
      simp [viewNodes]
    have hlok : (AbstractHotStuffView.proxy (stAt st (frontier st) exc) node).leaderok =
        true := by
      simp only [leaderAt, hexc, Option.map_some, Option.some.injEq] at hlead
      simp only [AbstractHotStuffView.proxy, decide_eq_true_eq, stAt,
        nodesOverNat_eq hinv.2.2.2.1]
      rw [hlen, hlead]
      exact ⟨_, honest_to_viewNodes hhon _⟩
    have hact : (AbstractHotStuffView.proxy (stAt st (frontier st) exc) node).xz.active =
        true := by
      simp only [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize,
        decide_eq_true_eq, stAt, nodesOverNat_eq hinv.2.2.2.1]
      rintro i ⟨x, hx, hep, hlt⟩
      obtain ⟨n, hn', rfl⟩ := LiveOpenG.honest_viewNodes hx
      have hb' := hSB i n hn'
      rw [if_pos hep] at hb'
      simp only [AbstractHotStuffView.committingTimer, AbstractHotStuffView.delayLowerBound,
        slack] at hb' hlt
      have h3 : ¬ ((viewNode n (frontier st)).start + (st.delay + 3 * (3 * st.delay + 4) +
          AbstractHotStuffView.synchronizationTolerance st.delay + 1) < st.time) :=
        Nat.not_lt.mpr (le_trans htime (le_trans hb' (by omega)))
      exact h3 hlt
    generalize vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
      (rTr crypto codec tr qy).abs (frontier st) = vtr at hvb hT hnp ⊢
    have hmv : AbstractHotStuffView.MayVoteSend exc node c := by
      intro hh; simp [hsend] at hh
    have hns : AbstractHotStuffView.NotStoppedOk node c := by
      have hT' := hT
      unfold AbstractHotStuffView.TimelyStep at hT'
      rw [hvb] at hT'
      rcases hT' with ⟨hcc, -⟩ | ⟨-, hleft, -⟩
      · exact Or.inr hcc
      · refine Or.inl ⟨fun hv => hquiet ?_, hleft⟩
        have hn' := hn
        simp only [stAt, nodesOverNat_eq hinv.2.2.2.1] at hn'
        exact existsSent_of hn' hv
    have hms : ¬ AbstractHotStuffView.MaliciousSendTransitionOk
        (AbstractHotStuffView.proxy (stAt st (frontier st) exc) node) vtr := by
      intro hm
      unfold AbstractHotStuffView.MaliciousSendTransitionOk at hm
      rw [hvb] at hm
      cases l' <;> simp only at hm
      exact hm.1 hlok
    have hsn : (AbstractHotStuffView.proxy (stAt st (frontier st) exc) node).extra.send =
        none := hsend
    have hns' : AbstractHotStuffView.nextSend  (pcallAt pcall0 codec (frontier st)) crypto
        (AbstractHotStuffView.proxy (stAt st (frontier st) exc) node) vtr = none := by
      unfold AbstractHotStuffView.nextSend
      rw [if_neg (by simp [hsn]), if_neg hnp, if_neg hms, hsn]
    have hact' : ((AbstractHotStuffView.proxy (stAt st (frontier st) exc) node).xz.active ||
        (!(AbstractHotStuffView.proxy (stAt st (frontier st) exc) node).xz.committed &&
          exc.committing)) = true := by
      rw [hact]; rfl
    refine ⟨?_, ?_⟩
    · simp only [AbstractHotStuffView.nextExtra, hvb]
      split_ifs
      · exact hns'
      · exact hsn
    · simp only [AbstractHotStuffView.nextExtra, hvb, decide_eq_true_eq]
      unfold AbstractHotStuffView.NextCommitProtocolStable
      rw [hvb]
      dsimp only
      rw [ite_cond_eq_true _ _ (eq_true ⟨hcs, hact', fun _ => ⟨hns, hmv⟩⟩)]
      exact Or.inl hs

theorem pred_kept (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View) (h : PendNF pcall0 params crypto codec st tr qy w) :
    ∃ exp', (nextState pcall0 crypto codec st tr qy).extra (frontier st - 1) = some exp' ∧
      exp'.vstable = true ∧ exp'.vdeadline.isSome = true ∧
      vdeadlineAt (nextState pcall0 crypto codec st tr qy) (frontier st - 1) ≤
        vdeadlineAt st (frontier st - 1) ∧
      (nextState pcall0 crypto codec st tr qy).time ≤
        vdeadlineAt (nextState pcall0 crypto codec st tr qy) (frontier st - 1) := by
  obtain ⟨⟨⟨hinv, -, -⟩, -⟩, hs, -, -, hPend, -, hnh, hnt⟩ := h
  obtain ⟨-, ⟨exc, exp, id, lnode, hexc, hexp, -, -, -, -, -, hvs, hvd⟩, -, -, htime, -⟩ :=
    hPend
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hvd
  have hTd : vdeadlineAt st (frontier st - 1) = T := by simp [vdeadlineAt, hexp, hT]
  rw [hTd] at htime hnt ⊢
  have htm := time_nextState pcall0 crypto codec st tr qy
  cases hb : tr.base with
  | global g =>
    have hx := KeptExtra.nextState_extra_global pcall0 crypto codec st qy hb
    have hTd' : vdeadlineAt (nextState pcall0 crypto codec st tr qy) (frontier st - 1) = T := by
      simp [vdeadlineAt, hx, hexp, hT]
    refine ⟨exp, by rw [hx]; exact hexp, hvs, hvd, by rw [hTd'], ?_⟩
    rw [hTd']
    by_cases hv : ValidTick (M := M) (Nonce := Nonce) st (rTr crypto codec tr qy)
    · rw [htm.1 hv]
      have hne : st.time ≠ T := fun he => hnt ⟨hv, he⟩
      exact Nat.lt_of_le_of_ne htime hne
    · rw [htm.2 hv]; exact htime
  | local_ d ctx l =>
    have hvt : ¬ ValidTick (M := M) (Nonce := Nonce) st (rTr crypto codec tr qy) := by
      unfold ValidTick ProofBuilder.Fair
      cases qy with
      | none => rw [Bridge.rTr_base_local_none crypto codec hb]; simp
      | some q => rw [Bridge.rTr_base_local crypto codec q hb]; simp
    rw [htm.2 hvt]
    have hx := Bridge.nextState_extra_local pcall0 crypto codec st qy hb
    have hnd := Bridge.nextState_nodes_local pcall0 crypto codec st qy hb
    obtain ⟨e', he', hcase⟩ := KeptInvar.joinExtra_at' pcall0 crypto codec st
      (rTr crypto codec tr qy) (frontier st - 1) exp hexp
    have hpost : (nextState pcall0 crypto codec st tr qy).extra (frontier st - 1) = some e' := by
      rw [hx]; exact he'
    have hvd' : ∀ T', e'.vdeadline = some T' →
        vdeadlineAt (nextState pcall0 crypto codec st tr qy) (frontier st - 1) = T' := by
      intro T' h'; simp [vdeadlineAt, hpost, h']
    rcases hcase with rfl | ⟨d', c, l', node, hvb, hn, rfl⟩
    · exact ⟨_, hpost, hvs, hvd, by rw [hvd' T hT], by rw [hvd' T hT]; exact htime⟩
    have hvs' : AbstractHotStuffView.NextViewProtocolStable
        (AbstractHotStuffView.proxy (stAt st (frontier st - 1) exp) node)
        (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) (frontier st - 1)) :=
      Or.inl ⟨hvs, Or.inl hs⟩
    obtain ⟨id2, n2, -, hh2, hnv2⟩ := leader_of_not_heard _ _ hnh
    rw [hnd] at hh2
    have hnvd : (AbstractHotStuffView.summarize st.time st.delay
        (AbstractHotStuffView.nextNodes (pcallAt pcall0 codec (frontier st - 1)) crypto
          (JoinProgram.codecAt codec (frontier st - 1))
          (AbstractHotStuffView.proxy (stAt st (frontier st - 1) exp) node)
          (stAt st (frontier st - 1) exp).nodes
          (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) (frontier st - 1)))).nvdelivered
          = false := by
      rw [KeptInvar.nextNodes_join pcall0 crypto codec st hinv.2.2.2.1 _ _ exp hexp d' c l' node
        hvb hn]
      simp only [AbstractHotStuffView.summarize]
      apply decide_eq_false
      intro hall
      have := hall id2 _ (honest_to_viewNodes hh2 _)
      simp [hnv2] at this
    obtain ⟨T', hT'e, h1, h2⟩ := nextViewDeadline_le
      (AbstractHotStuffView.proxy (stAt st (frontier st - 1) exp) node) _
      (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) (frontier st - 1))
      _ hnvd hs (decide_eq_true hvs')
      (proxy_msent pcall0 codec st hinv _ exp hexp hvd node) T hT htime
    refine ⟨_, hpost, ?_, ?_, ?_, ?_⟩
    · simp only [AbstractHotStuffView.nextExtra, hvb]; exact decide_eq_true hvs'
    · simp only [AbstractHotStuffView.nextExtra, hvb]; rw [hT'e]; rfl
    · rw [hvd' T' (by simp only [AbstractHotStuffView.nextExtra, hvb]; exact hT'e)]; exact h2
    · rw [hvd' T' (by simp only [AbstractHotStuffView.nextExtra, hvb]; exact hT'e)]; exact h1

theorem pendExtraKept_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (hNP : PendNoPropose pcall0 params crypto codec) :
    LiveOpenE.PendExtraKept pcall0 params crypto codec := by
  intro st tr qy w h
  obtain ⟨exc, hc1, hc2, hc3⟩ := frontier_kept pcall0 params crypto codec hNP st tr qy w h
  obtain ⟨exp, hp1, hp2, hp3, hp4, hp5⟩ := pred_kept pcall0 params crypto codec st tr qy w h
  exact ⟨⟨exc, exp, hc1, hp1, hc2, hc3, hp2, hp3⟩, hp4, hp5⟩

end LiveOpenK

end ChainRestriction
