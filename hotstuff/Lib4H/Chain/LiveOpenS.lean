import Lib4H.Chain.LiveOpenR
import Lib4H.Chain.LiveOpenQ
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
import Lib4H.Chain.LiveOpenN
import Lib4H.Chain.LiveOpenO
import Lib4H.Chain.LiveOpenP

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveOpenS

variable {M P Nonce : Type}

theorem propose_decodes (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hS : RefAssemble.StepPremise pcall0 params crypto codec st tr qy)
    (u : View) (e : AbstractHotStuffView.ExtraState P) (d : NodeID) c l
    (node : AbstractHotStuffView.Node)
    (hb' : (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) u).base = .local_ d c l)
    (hn : HonestNode (stAt st u e).nodes d node)
    (val : ViewValue) (pay : ViewProof) (oc : Option ValueCertificate)
    (h : c.interrupt () = .propose val pay oc) :
    (HotStuffBlock.decodeProposal pay).isSome = true := by
  have hpres := RefContext.present_of_honest_overNat st u d node hn
  simp only [KeptInvar.vtrK, rTr] at hb'
  obtain ⟨c0, l0, hw⟩ := ProofStep.baseTransitionAt_dest codec _ u d c l hb'
  obtain ⟨c1, l1, hr⟩ := ProofStep.wrap_dest crypto codec _ st _ d c0 l0 hw
  rcases hb : tr.base with g | ⟨d2, c2, l2⟩
  · rw [hb] at hr; simp [ProofBuilder.restrictTransition] at hr
  rw [hb] at hr hb'
  have hdd : d2 = d := by
    simp only [ProofBuilder.restrictTransition] at hr
    exact (EnumeratedNetwork.Transition.local_.injEq _ _ _ _ _ _ ▸ hr).1
  subst hdd
  have hqv := hS.2.1
  rw [hb] at hqv
  obtain ⟨q, rfl⟩ : ∃ q, qy = some q :=
    Option.isSome_iff_exists.mp (hqv.1.mp hpres)
  have hres : ProofBuilder.restrictTransition ChainImplementation.context crypto
      codec (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.ctx0 (some q) (.local_ d2 c2 l2) =
      .local_ d2 (ChainImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ d2 c2 l2)) q c2) l2 := rfl
  rw [hres] at hb'
  have hs : (st.nodes[d2]'hpres.1).isSome = true := by
    rw [← getElem!_pos st.nodes d2 hpres.1]; exact hpres.2
  rw [ProofStep.wrap_local crypto codec _ st d2 _ l2 hpres.1 hs] at hb'
  have hc := ProofStep.baseTransitionAt_ctx codec d2 _ l2 u d2 c l hb'
  rw [ProofStep.context_kctx] at hc
  subst hc
  exact RefContext.viewInterrupt_decodes c2 u val pay oc h

theorem tr_local_of (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (u : View) (d : NodeID) c l
    (hb' : (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) u).base = .local_ d c l) :
    ∃ c2 l2, tr.base = .local_ d c2 l2 := by
  simp only [KeptInvar.vtrK, rTr] at hb'
  obtain ⟨c0, l0, hw⟩ := ProofStep.baseTransitionAt_dest codec _ u d c l hb'
  obtain ⟨c1, l1, hr⟩ := ProofStep.wrap_dest crypto codec _ st _ d c0 l0 hw
  rcases hb : tr.base with g | ⟨d2, c2, l2⟩
  · rw [hb] at hr; simp [ProofBuilder.restrictTransition] at hr
  rw [hb] at hr
  have hdd : d2 = d := by
    simp only [ProofBuilder.restrictTransition] at hr
    exact (EnumeratedNetwork.Transition.local_.injEq _ _ _ _ _ _ ▸ hr).1
  subst hdd
  exact ⟨c2, l2, rfl⟩

theorem unentered_pre (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (u : View)
    (h : LiveOpenR.Unentered (nextState pcall0 crypto codec st tr qy) u) :
    LiveOpenR.Unentered st u := by
  intro id n hn
  cases hc : (viewNode n u).eproof with
  | none => rfl
  | some p =>
    exfalso
    obtain ⟨id', n', hn', he'⟩ := LiveInvar.entriesKept_nextState pcall0 crypto codec st tr qy
      hlive id n u hn (by simp [hc])
    have := h id' n' hn'
    rw [Option.isNone_iff_eq_none] at this
    rw [this] at he'
    cases he'

theorem entry_none_of_post (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (u : View)
    (e : AbstractHotStuffView.ExtraState P) (he : st.extra u = some e)
    (h : LiveOpenR.Unentered (nextState pcall0 crypto codec st tr qy) u)
    (d : NodeID) c l (node : AbstractHotStuffView.Node)
    (hb' : (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) u).base = .local_ d c l)
    (hn : HonestNode (stAt st u e).nodes d node) :
    (AbstractHotStuffView.nextNodeEntryProof (pcallAt pcall0 codec u) crypto
        (AbstractHotStuffView.proxy (stAt st u e) node)
        (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) u)).isSome = false := by
  obtain ⟨c2, l2, hb⟩ := tr_local_of crypto codec st tr qy u d c l hb'
  have hj := KeptInvar.nextNodes_join pcall0 crypto codec st hlive (rTr crypto codec tr qy)
    u e he d c l node hb' hn
  rw [← Bridge.nextState_nodes_local pcall0 crypto codec st qy hb] at hj
  have hd : (stAt st u e).nodes[d]? = some (some node) := hn
  simp only [AbstractHotStuffView.nextNodes, hb', ifHonest, hd] at hj
  have hlt : d < (stAt st u e).nodes.length := (List.getElem?_eq_some_iff.mp hd).1
  have hh : HonestNode (viewNodes (nextState pcall0 crypto codec st tr qy).nodes u) d
      (AbstractHotStuffView.nextNodeLocal (pcallAt pcall0 codec u) crypto
        (JoinProgram.codecAt codec u) (AbstractHotStuffView.proxy (stAt st u e) node)
        (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) u)) := by
    rw [← hj]
    show (List.set _ _ _)[d]? = _
    rw [List.getElem?_set_self hlt]
  obtain ⟨n', hn', hx⟩ := LiveOpenG.honest_viewNodes hh
  have h1 := h d n' hn'
  rw [← hx, VoterEntered.nextNodeLocal_eproof_local _ _ _ _ _ hb'] at h1
  cases hq : AbstractHotStuffView.nextNodeEntryProof (pcallAt pcall0 codec u) crypto
      (AbstractHotStuffView.proxy (stAt st u e) node)
      (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) u) with
  | none => rfl
  | some _ => rw [hq] at h1; cases h1

theorem send_kept_unentered {Pr : Type} (pcall : AbstractHotStuffView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (st : AbstractHotStuffView.StateProxy Pr)
    (tr : AbstractHotStuffView.Transition Pr Nonce) (xz' : AbstractHotStuffView.Summary)
    (d : NodeID) (ctx : HotStuffViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hnp : ¬ ((match l with | .interrupt => True | _ => False) ∧
        (match ctx.interrupt () with | .propose .. => True | _ => False)))
    (hb : tr.base = .local_ d ctx l)
    (hsn : st.extra.send = none) (hlok : st.leaderok = true)
    (hnv : ¬ AbstractHotStuffView.VoteEntersOnStep pcall crypto st tr) :
    (AbstractHotStuffView.nextExtra pcall crypto st tr xz').send = none := by
  have hs : AbstractHotStuffView.nextSend pcall crypto st tr = none := by
    unfold AbstractHotStuffView.nextSend
    rw [if_neg (by simp [hsn])]
    rw [if_neg ?_]
    · rw [if_neg ?_]
      · exact hsn
      unfold AbstractHotStuffView.MaliciousSendTransitionOk
      rw [hb]
      cases l with
      | message _ _ _ _ => rintro ⟨h, -⟩; exact h hlok
      | interrupt => simp
      | timeout _ => simp
    unfold AbstractHotStuffView.HonestSendTransitionOk
    rw [hb]
    cases l with
    | interrupt => rintro ⟨-, -, -, h⟩; exact hnp ⟨trivial, h⟩
    | message _ _ _ _ => rintro ⟨-, -, -, h, -⟩; exact hnv h
    | timeout _ => simp
  simp only [AbstractHotStuffView.nextExtra, hb]
  split
  · exact hs
  · exact hsn

def UnenteredClean (st : State P) : Prop :=
  ∀ u, honestLeader st u → LiveOpenR.Unentered st u →
    ∀ ex, st.extra u = some ex → ex.cstable = true ∧ ex.send = none

theorem honest_stAt (st : State P) (hlive : LiveViews st) (u : View)
    (e : AbstractHotStuffView.ExtraState P) (d : NodeID) (x : AbstractHotStuffView.Node)
    (hx : HonestNode (stAt st u e).nodes d x) :
    ∃ n, HonestNode st.nodes d n ∧ x = viewNode n u := by
  have hx' : HonestNode (viewNodes st.nodes u) d x := by
    rw [← nodesOverNat_eq hlive u]; exact hx
  exact LiveOpenG.honest_viewNodes hx'

theorem stepUnentered_of (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hS : RefAssemble.StepPremise pcall0 params crypto codec st tr qy)
    (u : View) (e : AbstractHotStuffView.ExtraState P) (he : st.extra u = some e)
    (hl : honestLeader st u) (hun0 : LiveOpenR.Unentered st u)
    (hun : LiveOpenR.Unentered (nextState pcall0 crypto codec st tr qy) u)
    (hsn : e.send = none) :
    LiveOpenR.StepUnentered pcall0 crypto codec st tr qy u e := by
  have hlive : LiveViews st := hS.1.2.2.2.1
  intro d c l node hb' hn
  have hne := entry_none_of_post pcall0 crypto codec st tr qy hlive u e he hun d c l node hb' hn
  have hall : ∀ d x, HonestNode (stAt st u e).nodes d x → x.eproof.isNone = true := by
    intro d x hx
    obtain ⟨n, hn, rfl⟩ := honest_stAt st hlive u e d x hx
    exact hun0 d n hn
  refine ⟨hne, ?_, hsn, ?_, ?_⟩
  · simp only [AbstractHotStuffView.proxy]
    rw [LiveOpenR.active_of_unentered _ hall]
    rfl
  · obtain ⟨id, hid, n, hn⟩ := hl
    have hx : HonestNode (stAt st u e).nodes id (viewNode n u) := by
      show (ProofBuilder.nodesOverNat st.nodes u)[id]? = _
      rw [nodesOverNat_eq hlive u]
      have hn' : st.nodes[id]? = some (some n) := hn
      simp only [viewNodes, List.getElem?_map, hn', Option.map_some, viewNode]
    have hlen : (stAt st u e).nodes.length = st.nodes.length := by
      show (ProofBuilder.nodesOverNat st.nodes u).length = _
      rw [nodesOverNat_eq hlive u]; simp [viewNodes]
    simp only [leaderAt, he, Option.map_some, Option.some.injEq] at hid
    simp only [AbstractHotStuffView.proxy, decide_eq_true_eq]
    rw [hlen]
    show ∃ node, HonestNode (stAt st u e).nodes
      (AbstractHotStuffView.leader e.params st.nodes.length) node
    rw [hid]
    exact ⟨_, hx⟩
  · rintro ⟨hli, hpr⟩
    have hnone : node.eproof = none := Option.isNone_iff_eq_none.mp (hall d node hn)
    cases l with
    | message _ _ _ _ => exact hli
    | timeout _ => exact hli
    | interrupt =>
      cases hc : c.interrupt () with
      | noop => rw [hc] at hpr; exact hpr
      | wake p => rw [hc] at hpr; exact hpr
      | propose val pay oc =>
        have hdec := propose_decodes pcall0 params crypto codec st tr qy hS u e d c _ node
          hb' hn val pay oc hc
        have hq : (AbstractHotStuffView.nextNodeEntryProof (pcallAt pcall0 codec u) crypto
            (AbstractHotStuffView.proxy (stAt st u e) node)
            (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) u)).isSome = true := by
          unfold AbstractHotStuffView.nextNodeEntryProof
          simp only [AbstractHotStuffView.proxy, hnone, Option.isSome_none, hb', hc]
          simpa [AbstractHotStuffView.proposalEntry] using hdec
        rw [hne] at hq
        cases hq

theorem unenteredClean_next (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hS : RefAssemble.StepPremise pcall0 params crypto codec st tr qy)
    (hU : UnenteredClean st) :
    UnenteredClean (nextState pcall0 crypto codec st tr qy) := by
  have hlive : LiveViews st := hS.1.2.2.2.1
  intro u hl hun ex hex
  have hl0 := LiveOpenR.honestLeader_pre pcall0 crypto codec st tr qy hlive u hl
  have hp := LiveOpenA.extra_params_next pcall0 crypto codec st tr qy hlive u
  cases he : st.extra u with
  | none => rw [hex, he] at hp; cases hp
  | some e =>
    have hun0 := unentered_pre pcall0 crypto codec st tr qy hlive u hun
    obtain ⟨hc0, hs0⟩ := hU u hl0 hun0 e he
    have hstep := KeptInvar.stepUnentered_ofK pcall0 params crypto codec st tr qy hS u e he hl0 hun0
      hun hs0
    cases hb : tr.base with
    | global g =>
      rw [KeptExtra.nextState_extra_global pcall0 crypto codec st qy hb, he] at hex
      cases hex
      exact ⟨hc0, hs0⟩
    | local_ d0 ctx0 l0 =>
      rw [Bridge.nextState_extra_local pcall0 crypto codec st qy hb] at hex
      obtain ⟨e', he', hcase⟩ :=
        KeptInvar.joinExtra_at' pcall0 crypto codec st (rTr crypto codec tr qy) u e he
      rw [hex] at he'
      cases he'
      rcases hcase with h0 | ⟨d, c, l, node, hb', hn, h0⟩
      · rw [h0]; exact ⟨hc0, hs0⟩
      · rw [h0]
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hstep d c l node hb' hn
        exact ⟨LiveOpenR.cstable_kept_unentered _ crypto _ _ _ d c l h5 hb'
            (by simpa [AbstractHotStuffView.proxy, stAt] using hc0) h2 h1 h3 h4,
          send_kept_unentered _ crypto _ _ _ d c l h5 hb' h3 h4 h6⟩

theorem unenteredClean_init (pcall0 : PrePrivateCall M P)
    (cparams : List (Option ChainAPI.Parameters)) (st : State P)
    (h : ProofBuilder.TreeOverNatInit ChainImplementation.pp
      (AbstractHotStuffView.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0 cparams st) :
    UnenteredClean st := by
  intro u _ _ ex hex
  obtain ⟨hm, _, _, hinit⟩ := h u
  have hge : Dafny.IMap.get st.extra u hm = ex := by
    have := Dafny.IMap.get_eq st.extra u hm
    rw [hex] at this
    exact (Option.some.inj this).symm
  rw [← hge]
  exact ⟨hinit.2.2.2.2.1, Option.isNone_iff_eq_none.mp hinit.2.2.1⟩

theorem unenteredCStable_of (st : State P) (h : UnenteredClean st) :
    LiveOpenR.UnenteredCStable st :=
  fun u hl hun ex hex => (h u hl hun ex hex).1

def UnenteredVStable (st : State P) : Prop :=
  ∀ u, LiveOpenR.Unentered st u → ∀ ex, st.extra u = some ex → ex.vstable = true

theorem unenteredVStable_next (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hinv : ChainEdgeInvar pcall0 codec st)
    (hV : UnenteredVStable st) :
    UnenteredVStable (nextState pcall0 crypto codec st tr qy) := by
  have hlive : LiveViews st := hinv.2.2.2.1
  intro u hun ex hex
  have hp := LiveOpenA.extra_params_next pcall0 crypto codec st tr qy hlive u
  cases he : st.extra u with
  | none => rw [hex, he] at hp; cases hp
  | some e =>
    have hun0 := unentered_pre pcall0 crypto codec st tr qy hlive u hun
    obtain ⟨e', he', hv'⟩ := LiveOpenP.vstable_next_unentered' pcall0 crypto codec st tr qy u e
      hlive he (hV u hun0 e he) (by
        intro id n hn
        refine ⟨hun0 id n hn, ?_⟩
        have hve' := (hinv.2.2.2.2.clauses id n hn).2.2.2.2.2 u
        cases hc : (viewNode n u).vcsent with
        | false => rfl
        | true =>
          have h1 := hve'.2.2 hc
          have h2 := hun0 id n hn
          rw [Option.isNone_iff_eq_none] at h2
          rw [h2] at h1
          cases h1)
    rw [hex] at he'
    cases he'
    exact hv'

theorem unenteredVStable_init (pcall0 : PrePrivateCall M P)
    (cparams : List (Option ChainAPI.Parameters)) (st : State P)
    (h : ProofBuilder.TreeOverNatInit ChainImplementation.pp
      (AbstractHotStuffView.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0 cparams st) :
    UnenteredVStable st := by
  intro u _ ex hex
  obtain ⟨hm, _, _, hinit⟩ := h u
  have hge : Dafny.IMap.get st.extra u hm = ex := by
    have := Dafny.IMap.get_eq st.extra u hm
    rw [hex] at this
    exact (Option.some.inj this).symm
  rw [← hge]
  exact hinit.2.2.2.2.2.1

def UnenteredCleanInvar (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M)) :
    Prop :=
  ∀ st, ChainEdgeInvar pcall0 codec st → UnenteredClean st

def UnenteredVStableInvar (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M)) :
    Prop :=
  ∀ st, ChainEdgeInvar pcall0 codec st → UnenteredVStable st

theorem unentered_beyond (st : State P) (hF : FrontierBounded st) (u : View)
    (hu : frontier st < u) : LiveOpenR.Unentered st u := by
  intro id n hn
  rw [LiveInvar.nobody_beyond_frontier st hF id n hn u hu]
  rfl

theorem beyondClean2_of (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (hC : UnenteredCleanInvar pcall0 codec) (hV : UnenteredVStableInvar pcall0 codec) :
    LiveOpenR.BeyondClean2 pcall0 codec := by
  intro st hinv hF u hu
  have hun := unentered_beyond st hF u hu
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hinv.2.2.2.1 u).1
  exact ⟨⟨e, he, hV st hinv u hun e he⟩, fun hl ex hex => (hC st hinv u hl hun ex hex).2⟩

theorem beyondCleanInvar' (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (hC : UnenteredCleanInvar pcall0 codec) (hV : UnenteredVStableInvar pcall0 codec) :
    LiveOpenI.BeyondCleanInvar pcall0 codec :=
  LiveOpenR.beyondCleanInvar_of pcall0 codec (beyondClean2_of pcall0 codec hC hV)
    (LiveOpenR.dormantCStable_of pcall0 codec
      (fun st hinv _ => unenteredCStable_of st (hC st hinv)))

theorem unenteredVStableInvar_holds (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) : UnenteredVStableInvar pcall0 codec :=
  fun _ hinv => hinv.2.2.2.2.unenteredVStable

theorem unenteredCleanInvar_holds (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) : UnenteredCleanInvar pcall0 codec :=
  fun _ hinv => hinv.2.2.2.2.unenteredClean

theorem beyondCleanInvar_holds (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) : LiveOpenI.BeyondCleanInvar pcall0 codec :=
  beyondCleanInvar' pcall0 codec (unenteredCleanInvar_holds pcall0 codec)
    (unenteredVStableInvar_holds pcall0 codec)

end LiveOpenS

end ChainRestriction
