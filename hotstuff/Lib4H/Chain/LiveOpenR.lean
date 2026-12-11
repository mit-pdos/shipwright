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

namespace LiveOpenR

variable {M P Nonce : Type}

theorem cstable_kept_unentered {Pr : Type} (pcall : AbstractHotStuffView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (st : AbstractHotStuffView.StateProxy Pr)
    (tr : AbstractHotStuffView.Transition Pr Nonce) (xz' : AbstractHotStuffView.Summary)
    (d : NodeID) (ctx : HotStuffViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hnp : ¬ ((match l with | .interrupt => True | _ => False) ∧
        (match ctx.interrupt () with | .propose .. => True | _ => False)))
    (hb : tr.base = .local_ d ctx l)
    (hcs : st.extra.cstable = true)
    (hact : (st.xz.active || (!st.xz.committed && st.extra.committing)) = true)
    (hne : (AbstractHotStuffView.nextNodeEntryProof pcall crypto st tr).isSome = false)
    (hsn : st.extra.send = none) (hlok : st.leaderok = true) :
    (AbstractHotStuffView.nextExtra pcall crypto st tr xz').cstable = true := by
  simp only [AbstractHotStuffView.nextExtra, hb]
  apply decide_eq_true
  unfold AbstractHotStuffView.NextCommitProtocolStable
  simp only [hb]
  rw [if_pos ⟨hcs, hact, fun h => by rw [hne] at h; cases h⟩]
  refine Or.inr (Or.inl ?_)
  unfold AbstractHotStuffView.PerturbCommitProtocolStable
  simp only [hb]
  rintro (h | ⟨-, h⟩ | h | ⟨-, -, h⟩)
  · exact h hlok
  · simp [hsn] at h
  · obtain ⟨h1, h2⟩ := h
    refine hnp ⟨?_, h2⟩
    cases l <;> first | trivial | exact False.elim h1
  · rw [hne] at h; cases h

def BeyondSendClean (st : State P) : Prop :=
  ∀ u, frontier st < u → VStable st u ∧
    (honestLeader st u → ∀ ex, st.extra u = some ex → ex.send = none)

def BeyondClean2 (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M)) :
    Prop :=
  ∀ st, ChainEdgeInvar pcall0 codec st → FrontierBounded st → BeyondSendClean st

def DormantCStable (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M)) :
    Prop :=
  ∀ st, ChainEdgeInvar pcall0 codec st → FrontierBounded st →
    ∀ u, frontier st < u → honestLeader st u →
      ∀ ex, st.extra u = some ex → ex.cstable = true

def BeyondCKept (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st tr qy w, LivePending.PendStep pcall0 params crypto codec st tr qy w →
    FrontierBounded st → FrontierBounded (nextState pcall0 crypto codec st tr qy) →
    ∀ u, frontier (nextState pcall0 crypto codec st tr qy) < u → honestLeader st u →
    (∀ ex, st.extra u = some ex → ex.cstable = true) →
    ∀ ex, (nextState pcall0 crypto codec st tr qy).extra u = some ex → ex.cstable = true

def BeyondSendKept (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st tr qy, ChainEdgeInvar pcall0 codec st → FrontierBounded st →
    FrontierBounded (nextState pcall0 crypto codec st tr qy) →
    ∀ u, frontier (nextState pcall0 crypto codec st tr qy) < u → honestLeader st u →
    (∀ ex, st.extra u = some ex → ex.send = none) →
    ∀ ex, (nextState pcall0 crypto codec st tr qy).extra u = some ex → ex.send = none

theorem beyondCleanInvar_of (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (h2 : BeyondClean2 pcall0 codec) (hc : DormantCStable pcall0 codec) :
    LiveOpenI.BeyondCleanInvar pcall0 codec := by
  intro st hinv hF u hu
  refine ⟨(h2 st hinv hF u hu).1, fun hl ex he => ⟨hc st hinv hF u hu hl ex he, ?_⟩⟩
  exact (h2 st hinv hF u hu).2 hl ex he

theorem honestLeader_pre (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (u : View)
    (h : honestLeader (nextState pcall0 crypto codec st tr qy) u) : honestLeader st u := by
  have hL : leaderAt (nextState pcall0 crypto codec st tr qy) u = leaderAt st u := by
    have h1 := LiveOpenA.extra_params_next pcall0 crypto codec st tr qy hlive u
    have h2 := LiveStepInvar.nodes_length pcall0 crypto codec st tr qy
    unfold leaderAt
    rw [h2]
    cases h3 : (nextState pcall0 crypto codec st tr qy).extra u <;>
      cases h4 : st.extra u <;> simp_all
  obtain ⟨id, hid, n', hn'⟩ := h
  exact ⟨id, hL ▸ hid, LiveStepInvar.honest_pre pcall0 crypto codec st tr qy id n' hn'⟩

theorem vstable_beyond_next (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hinv : ChainEdgeInvar pcall0 codec st) (hF : FrontierBounded st)
    (u : View) (hu : frontier st < u) (hv : VStable st u) :
    VStable (nextState pcall0 crypto codec st tr qy) u := by
  obtain ⟨e, he, hve⟩ := hv
  refine LiveOpenP.vstable_next_unentered' pcall0 crypto codec st tr qy u e
    hinv.2.2.2.1 he hve ?_
  intro id n hn
  have hne := LiveInvar.nobody_beyond_frontier st hF id n hn u hu
  refine ⟨by rw [hne]; rfl, ?_⟩
  have hve' := (hinv.2.2.2.2.clauses id n hn).2.2.2.2.2 u
  cases hc : (viewNode n u).vcsent with
  | false => rfl
  | true =>
    have := hve'.2.2 hc
    rw [hne] at this
    cases this

theorem beyondSendClean_next (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (hSK : BeyondSendKept pcall0 crypto codec)
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hinv : ChainEdgeInvar pcall0 codec st) (hF : FrontierBounded st)
    (hb' : EntriesBounded (nextState pcall0 crypto codec st tr qy))
    (hB : BeyondSendClean st) :
    BeyondSendClean (nextState pcall0 crypto codec st tr qy) := by
  obtain ⟨hF', hle⟩ := LiveInvar.frontier_mono_nextState pcall0 crypto codec st tr qy
    hinv.2.2.2.1 hF hb'
  intro u hu
  have hu0 : frontier st < u := Nat.lt_of_le_of_lt hle hu
  refine ⟨vstable_beyond_next pcall0 crypto codec st tr qy hinv hF u hu0 (hB u hu0).1, ?_⟩
  intro hl
  have hl0 := honestLeader_pre pcall0 crypto codec st tr qy hinv.2.2.2.1 u hl
  exact hSK st tr qy hinv hF hF' u hu hl0 ((hB u hu0).2 hl0)

def PrimedKeptL (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st tr q w, LivePending.PendStep pcall0 params crypto codec st tr q w →
    st.stable = true → SyncOk st → FrontierBounded st →
    AbstractChain.NoGapFrom (istate codec st).nodes (frontier st) →
    FrontierBounded (nextState pcall0 crypto codec st tr q) →
    frontier (nextState pcall0 crypto codec st tr q) = frontier st →
    Primed st (frontier st) →
    Primed (nextState pcall0 crypto codec st tr q) (frontier st)

theorem primedKeptL_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (hIK : RefAssemble.InvarKept pcall0 params crypto codec)
    (hB2 : BeyondClean2 pcall0 codec)
    (hCK : BeyondCKept pcall0 params crypto codec)
    (hDS : LiveOpenI.DeadlineStep pcall0 params crypto codec) :
    PrimedKeptL pcall0 params crypto codec := by
  intro st tr q w hPS hs hsy hF hng hF' e hpr
  have hP := hPS.1
  obtain ⟨hg, hvs, hcs, -, hdl⟩ := hpr
  have hinv' := hIK st tr q hP
  have hg' := (LiveOpenA.good_iff_next pcall0 crypto codec st tr q hP.1.2.2.2.1 _).2 hg
  have hlt : frontier (nextState pcall0 crypto codec st tr q) < frontier st + 1 := by
    rw [e]; exact Nat.lt_succ_self _
  refine ⟨hg', LiveOpenI.vstable_next pcall0 crypto codec st tr q hs _ hvs, ?_, ?_, ?_⟩
  · intro ex hex
    refine ⟨hCK st tr q w hPS hF hF' _ hlt hg.2.2 (fun ex0 h0 => (hcs ex0 h0).1) ex hex, ?_⟩
    exact (hB2 _ hinv' hF' _ hlt).2 hg'.2.2 ex hex
  · exact LiveOpenI.quiet_beyond_frontier pcall0 codec _ hinv' hF' _ hlt
  · exact hDS st tr q hP hs hsy hF hng hF' (frontier st) (Nat.le_refl _) e hvs
      (Or.inr (LiveInvar.deadline_of_guarded codec st hF hng hP.1.2.2.2.2.consecutive _
        (Nat.le_refl _) hdl))

def Unentered (st : State P) (u : View) : Prop :=
  ∀ id n, HonestNode st.nodes id n → (viewNode n u).eproof.isNone = true

def UnenteredCStable (st : State P) : Prop :=
  ∀ u, honestLeader st u → Unentered st u → ∀ ex, st.extra u = some ex → ex.cstable = true

def StepUnentered (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (u : View) (e : AbstractHotStuffView.ExtraState P) : Prop :=
  ∀ d c l node,
    (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) u).base = .local_ d c l →
    HonestNode (stAt st u e).nodes d node →
    let sp := AbstractHotStuffView.proxy (stAt st u e) node
    (AbstractHotStuffView.nextNodeEntryProof (pcallAt pcall0 codec u) crypto sp
        (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) u)).isSome = false ∧
      (sp.xz.active || (!sp.xz.committed && sp.extra.committing)) = true ∧
      sp.extra.send = none ∧ sp.leaderok = true ∧
      ¬ ((match l with | .interrupt => True | _ => False) ∧
        (match c.interrupt () with | .propose .. => True | _ => False))

theorem cstable_next_unentered (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (u : View) (e : AbstractHotStuffView.ExtraState P)
    (he : st.extra u = some e) (hc : e.cstable = true)
    (hstep : StepUnentered pcall0 crypto codec st tr qy u e) :
    ∃ e', (nextState pcall0 crypto codec st tr qy).extra u = some e' ∧ e'.cstable = true := by
  cases hb : tr.base with
  | global g =>
    rw [KeptExtra.nextState_extra_global pcall0 crypto codec st qy hb]
    exact ⟨e, he, hc⟩
  | local_ d ctx l =>
    rw [Bridge.nextState_extra_local pcall0 crypto codec st qy hb]
    obtain ⟨e', he', hcase⟩ :=
      KeptInvar.joinExtra_at' pcall0 crypto codec st (rTr crypto codec tr qy) u e he
    refine ⟨e', he', ?_⟩
    rcases hcase with rfl | ⟨d, c, l, node, hb', hn, rfl⟩
    · exact hc
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hstep d c l node hb' hn
      exact cstable_kept_unentered _ crypto _ _ _ d c l h5 hb'
        (by simpa [AbstractHotStuffView.proxy, stAt] using hc) h2 h1 h3 h4

def UnenteredStepOk (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st tr qy u e, ChainEdgeInvar pcall0 codec st → st.extra u = some e →
    honestLeader st u → Unentered (nextState pcall0 crypto codec st tr qy) u →
    Unentered st u ∧ StepUnentered pcall0 crypto codec st tr qy u e

theorem unenteredCStable_next (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (hok : UnenteredStepOk pcall0 crypto codec)
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hinv : ChainEdgeInvar pcall0 codec st) (hlive : LiveViews st)
    (hU : UnenteredCStable st) :
    UnenteredCStable (nextState pcall0 crypto codec st tr qy) := by
  intro u hl hun ex hex
  have hl0 := honestLeader_pre pcall0 crypto codec st tr qy hlive u hl
  have hp := LiveOpenA.extra_params_next pcall0 crypto codec st tr qy hlive u
  cases he : st.extra u with
  | none => rw [hex, he] at hp; cases hp
  | some e =>
    obtain ⟨hun0, hstep⟩ := hok st tr qy u e hinv he hl0 hun
    obtain ⟨e', he', hc'⟩ := cstable_next_unentered pcall0 crypto codec st tr qy u e he
      (hU u hl0 hun0 e he) hstep
    rw [hex] at he'
    cases he'
    exact hc'

theorem dormantCStable_of (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (hU : ∀ st, ChainEdgeInvar pcall0 codec st → FrontierBounded st → UnenteredCStable st) :
    DormantCStable pcall0 codec := by
  intro st hinv hF u hu hl ex hex
  refine hU st hinv hF u hl ?_ ex hex
  intro id n hn
  rw [LiveInvar.nobody_beyond_frontier st hF id n hn u hu]
  rfl

theorem active_of_unentered (nodes : List (Option AbstractHotStuffView.Node))
    (hun : ∀ d x, HonestNode nodes d x → x.eproof.isNone = true) (t dl : Runtime.Time) :
    (AbstractHotStuffView.summarize t dl nodes).active = true := by
  simp only [AbstractHotStuffView.summarize, decide_eq_true_eq]
  rintro id ⟨x, hx, he, -⟩
  have := hun id x hx
  rw [Option.isNone_iff_eq_none] at this
  rw [this] at he
  cases he

end LiveOpenR

end ChainRestriction
