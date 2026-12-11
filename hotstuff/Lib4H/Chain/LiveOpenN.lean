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
import Lib4H.Chain.LiveOpenJ
import Lib4H.Chain.LiveOpenK
import Lib4H.Chain.LiveOpenL
import Lib4H.Chain.LiveOpenM

open Runtime (NodeID Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction
namespace LiveOpenN
variable {M P Nonce : Type}

open LiveRegion LivePending LiveOpenA LiveOpenL

theorem heard_core (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hI : ChainEdgeInvar pcall0 codec st)
    (hQ : ProofBuilder.QueryValidity crypto codec ((cVx M P Nonce).Qyp crypto codec pcall0)
      st tr.base qy)
    (L : View) (exc exp : AbstractHotStuffView.ExtraState P)
    (hexc : st.extra L = some exc) (hexp : st.extra (L - 1) = some exp)
    (id : NodeID) (node : Node) (hlead : leaderAt st L = some id)
    (hn : HonestNode st.nodes id node) (hnv0 : (viewNode node (L - 1)).nvrecv = false)
    (hH : LeaderHeard (nextState pcall0 crypto codec st tr qy) L) :
    ∃ d c cr src msg ps n,
      tr.base = .local_ d c (.message cr src msg ps) ∧ st.nodes[d]? = some (some n) ∧
      d = AbstractChain.leader (interpretExtra st).params st.nodes.length L ∧
      (interpretPrivateCall pcall0 codec).msgView msg = some (L - 1) ∧
      AbstractChain.ViewChangeStep (interpretPrivateCall pcall0 codec) (interpretExtra st).priv
        c.toReads d (EnumeratedNetwork.transitionEvent crypto tr.base) (L - 1) := by
  have hlive : LiveViews st := hI.2.2.2.1
  have hpv : ViewParams st := hI.2.2.2.2.params
  have hL : ∀ u, leaderAt (nextState pcall0 crypto codec st tr qy) u = leaderAt st u := by
    intro u
    have h1 := extra_params_next pcall0 crypto codec st tr qy hlive u
    have h2 := LiveStepInvar.nodes_length pcall0 crypto codec st tr qy
    unfold leaderAt
    rw [h2]
    cases h3 : (nextState pcall0 crypto codec st tr qy).extra u <;>
      cases h4 : st.extra u <;> simp_all
  have hH' := fun n' hn' => hH id n' (by rw [hL]; exact hlead) hn'
  obtain ⟨hlt0, hget⟩ := List.getElem?_eq_some_iff.mp hn
  cases hxw : node (L - 1) with
  | none =>
    have := (hlive (L - 1)).2 _ hlt0 node (by simpa using hget)
    simp [hxw] at this
  | some x =>
  have hxv := InvarCtx.viewNode_of_some hxw
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · have := hH' node (by rw [Bridge.nextState_nodes_global pcall0 crypto codec st qy hb]; exact hn)
    rw [hnv0] at this; cases this
  obtain ⟨n', hn'⟩ := joinNodes_honest_post pcall0 crypto codec st (rTr crypto codec tr qy) id node hn
  have hnext := hH' n' (by rw [Bridge.nextState_nodes_local pcall0 crypto codec st qy hb]; exact hn')
  obtain ⟨n0, hn0, rfl⟩ := joinNodes_honest_pre pcall0 crypto codec st _ _ n' hn'
  obtain rfl := honest_unique hn hn0
  rw [viewNode_joinNode pcall0 crypto codec st _ _ node (L - 1) x exp hxw hexp] at hnext
  rw [hxv] at hnv0
  generalize hvt : vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
    (rTr crypto codec tr qy).abs (L - 1) = vtr at hnext
  unfold AbstractHotStuffView.nextNode at hnext
  split at hnext
  case h_2 => rw [hnv0] at hnext; cases hnext
  rename_i dest kc lw hvb
  split_ifs at hnext with hid
  swap
  · rw [hnv0] at hnext; cases hnext
  obtain ⟨⟨cr, src, msg, ps, rfl⟩, hNV⟩ := nvrecv_rise _ crypto _ _ vtr hvb
    (by simpa [AbstractHotStuffView.proxy] using hnv0) hnext
  obtain ⟨rfl, -⟩ := hid
  have hvb' := hvb
  rw [← hvt] at hvb'
  simp only [vtrAt] at hvb'
  obtain ⟨jctx, m, hw, hdec, hkc⟩ := baseTransitionAt_message codec _ _ _ _ _ _ _ _ hvb'
  have hr := wrapTransition_eq_local crypto codec (ctx0 M P Nonce) st _ _ jctx _ node hn hw
  have hdl : d = id ∧ l = .message cr src msg ps := by
    cases qy with
    | none =>
      rw [Bridge.rTr_base_local_none crypto codec hb] at hr
      simp only [EnumeratedNetwork.Transition.local_.injEq] at hr
      exact ⟨hr.1, hr.2.2⟩
    | some q =>
      rw [Bridge.rTr_base_local crypto codec q hb] at hr
      simp only [EnumeratedNetwork.Transition.local_.injEq] at hr
      exact ⟨hr.1, hr.2.2⟩
  obtain ⟨hdi, rfl⟩ := hdl
  subst hdi
  obtain ⟨q, rfl⟩ : ∃ q, qy = some q := by
    have := hQ.1
    rw [hb] at this
    have hs : (st.nodes[d]'hlt0).isSome = true := by rw [hget]; rfl
    simp only [hlt0, hs, getElem!_pos st.nodes d hlt0, and_self, true_iff] at this
    exact Option.isSome_iff_exists.mp this
  have hqv : ChildQueryValid pcall0 crypto codec st d
      (EnumeratedNetwork.transitionEvent crypto tr.base) q := by
    have := hQ.2 q rfl
    rw [hb] at this ⊢
    exact this
  rw [Bridge.rTr_base_local crypto codec q hb] at hr
  simp only [EnumeratedNetwork.Transition.local_.injEq] at hr
  obtain ⟨-, rfl, -⟩ := hr
  subst hkc
  rw [hvb, ChainRestriction.context_kctx] at hNV
  have hmv : (interpretPrivateCall pcall0 codec).msgView msg = some (L - 1) := by
    simp [interpretPrivateCall, hdec]
  refine ⟨d, c, cr, src, msg, ps, node, rfl, hn, ?_, hmv, ?_⟩
  · simp only [leaderAt, hexc, Option.map_some, Option.some.injEq] at hlead
    rw [← hlead]
    simp only [AbstractChain.leader, AbstractHotStuffView.leader,
      hpv L exc hexc, (hI.2.2.2.2.leaders L exc hexc).symm]
  · exact viewChangeStep_of_nvr pcall0 crypto codec st q c.toReads hqv hlive hpv hn hexp msg _
      hmv (by rw [hxv]; exact hNV)

theorem arriveViewChange_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : LiveOpenM.ArriveViewChange pcall0 params crypto codec := by
  intro atask st tr qy hN hH
  obtain ⟨hpre, hnf, -, -, hF, -, -, -, -, hPr⟩ := hN
  have hap := hnf.1
  have hgap : AbstractChain.NoGapFrom (st.nodes.map fun o => o.map interpretNode) (frontier st) := by
    have := hap.2.2.2.1.mono (LiveRegion.w_le_frontier codec st hF hap.2.2.1); rwa [istate_nodes] at this
  obtain ⟨id, hlead, node0, hn0⟩ := hPr.1
  obtain ⟨exc, hexc⟩ : ∃ exc, st.extra (frontier st + 1) = some exc := by
    cases h : st.extra (frontier st + 1) with
    | none => simp [leaderAt, h] at hlead
    | some e => exact ⟨e, rfl⟩
  obtain ⟨exp, hexp⟩ := Option.isSome_iff_exists.1 ((hpre.1.2.2.2.1 : LiveViews st) (frontier st)).1
  obtain ⟨node, hn, hnv0, -⟩ := LiveInvar.lacks_frontier st hF hgap id node0 hn0
  have e1 : frontier st + 1 - 1 = frontier st := Nat.add_sub_cancel _ _
  have hres := heard_core pcall0 crypto codec st tr qy hpre.1 hpre.2.1 (frontier st + 1) exc exp
    hexc (by rw [e1]; exact hexp) id node hlead hn (by rw [e1]; exact hnv0) hH
  rw [e1] at hres
  exact hres

theorem nvd_le {Nonce' : Type}
    (sp : AbstractHotStuffView.StateProxy P) (xz' : AbstractHotStuffView.Summary)
    (tr : AbstractHotStuffView.Transition P Nonce') (p : Bool)
    (hs : sp.stable = true) (hp : p = true)
    (hm : sp.xz.msent = true) (T : Runtime.Time) (hT : sp.extra.vdeadline = some T) :
    (AbstractHotStuffView.nextViewDeadline sp xz' tr p).getD 0 ≤ T := by
  unfold AbstractHotStuffView.nextViewDeadline
  by_cases hnv : xz'.nvdelivered = true
  · simp [hnv]
  · simp only [hnv, hs, hp, hm, hT, Option.isSome_some, and_self, ite_true,
      Bool.false_eq_true, ite_false, Option.get!_some]
    split_ifs with h
    · exact h.2.2
    · exact le_rfl

theorem arriveDeadlineLe_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : LiveOpenH.ArriveDeadlineLe pcall0 params crypto codec := by
  intro atask st tr qy hN hPr _hH T hT
  obtain ⟨hpre, -, hs, -, -, -, -, -, -, -⟩ := hN
  have hinv : ChainEdgeInvar pcall0 codec st := hpre.1
  obtain ⟨exp, hexp, hvs⟩ := hPr.2.1
  have hTe : exp.vdeadline = some T := by simpa [hexp] using hT
  cases hb : tr.base with
  | global g =>
    have hx := KeptExtra.nextState_extra_global pcall0 crypto codec st qy hb
    simp [vdeadlineAt, hx, hexp, hTe]
  | local_ d ctx l =>
    have hx := Bridge.nextState_extra_local pcall0 crypto codec st qy hb
    obtain ⟨e', he', hcase⟩ := KeptInvar.joinExtra_at' pcall0 crypto codec st
      (rTr crypto codec tr qy) (frontier st) exp hexp
    have hpost : (nextState pcall0 crypto codec st tr qy).extra (frontier st) = some e' := by
      rw [hx]; exact he'
    simp only [vdeadlineAt, hpost, Option.bind_some]
    rcases hcase with rfl | ⟨d', c, l', node, hvb, hn, rfl⟩
    · simp [hTe]
    have hvs' : AbstractHotStuffView.NextViewProtocolStable
        (AbstractHotStuffView.proxy (stAt st (frontier st) exp) node)
        (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) (frontier st)) :=
      Or.inl ⟨hvs, Or.inl hs⟩
    simp only [AbstractHotStuffView.nextExtra, hvb]
    exact nvd_le (AbstractHotStuffView.proxy (stAt st (frontier st) exp) node) _
      (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) (frontier st)) _ hs
      (decide_eq_true hvs')
      (LiveOpenK.proxy_msent pcall0 codec st hinv _ exp hexp (by rw [hTe]; rfl) node) T hTe

end LiveOpenN
end ChainRestriction
