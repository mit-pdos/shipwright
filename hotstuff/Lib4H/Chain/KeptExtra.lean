import Lib4H.Chain.Bridge
import Lib4H.Chain.RefExtraFull
import Lib4H.Chain.PhaseAgree
import Lib4H.Chain.PcertSend
import Lib4H.Chain.KeptNode

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace KeptExtra

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))

theorem target_eq (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (q : Option Query) :
    (aVx M P Nonce).extra' crypto codec (interpretPrivateCall pcall0)
        (ProofBuilder.semiInterpretStateExtra codec
          (refinement pcall0 params crypto).refst
          (refinement pcall0 params crypto).refn st)
        { base := tr.base,
          abs := (refinement pcall0 params crypto).reftr crypto codec st tr q } =
      AbstractChain.nextBase (interpretPrivateCall pcall0 codec) crypto (RefStep.ast st)
        { base := tr.base,
          abs := RefStep.interpretTransition pcall0 crypto codec st
            (nextState pcall0 crypto codec st tr q) tr } := by
  have hs : ProofBuilder.semiInterpretStateExtra codec
      (refinement pcall0 params crypto).refst
      (refinement pcall0 params crypto).refn st = RefStep.ast st := by
    have hn := istate_nodes codec st
    unfold RefStep.ast
    rw [← hn]
    rfl
  rw [hs]
  rfl

theorem interpretExtra_congr (st st' : State P) (he : st'.extra = st.extra)
    (hn : st'.nodes = st.nodes) : interpretExtra st' = interpretExtra st := by
  cases st; cases st'
  simp only at he hn
  subst he hn
  rfl

theorem nextState_refusedTick (st : State P)
    {tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)}
    (q : Option Query) (hb : tr.base = .global .tick)
    (ht : ¬ (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Tickp st) :
    nextState pcall0 crypto codec st tr q = st := by
  have hc := Bridge.rTr_base_global (M := M) (P := P) crypto codec q hb
  unfold nextState
  simp only [ProofBuilder.next, hc]
  simp [ht]

theorem nextState_extra_global (st : State P)
    {tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)}
    (q : Option Query) {g : EnumeratedNetwork.GlobalTransition}
    (hb : tr.base = .global g) :
    (nextState pcall0 crypto codec st tr q).extra = st.extra := by
  by_cases hn : g = .noop
  · subst hn; rw [Bridge.nextState_noop pcall0 crypto codec st q hb]
  by_cases ht : g = .tick ∧ ¬ (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Tickp st
  · obtain ⟨rfl, ht⟩ := ht
    rw [nextState_refusedTick pcall0 crypto codec st q hb ht]
  rw [Bridge.nextState_extra_global pcall0 crypto codec st q hb hn
    (fun hg => Classical.byContradiction fun hc => ht ⟨hg, hc⟩)]
  exact RefExtraFull.joinExtra_idle pcall0 crypto codec st _
    (Or.inl ⟨g, Bridge.rTr_base_global crypto codec q hb⟩)

theorem extra_global (st : State P)
    {tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)}
    (q : Option Query) {g : EnumeratedNetwork.GlobalTransition}
    (hb : tr.base = .global g) :
    interpretExtra (nextState pcall0 crypto codec st tr q) =
      AbstractChain.nextBase (interpretPrivateCall pcall0 codec) crypto (RefStep.ast st)
        { base := tr.base,
          abs := RefStep.interpretTransition pcall0 crypto codec st
            (nextState pcall0 crypto codec st tr q) tr } := by
  rw [interpretExtra_congr _ _ (nextState_extra_global pcall0 crypto codec st q hb)
    (Bridge.nextState_nodes_global pcall0 crypto codec st q hb)]
  simp only [AbstractChain.nextBase, hb]
  rfl

theorem rTr_local (q : Option Query)
    {tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)}
    {d : NodeID} {ctx : ChainAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d ctx l) :
    ∃ c', (rTr (M := M) crypto codec tr q).base = .local_ d c' l := by
  cases q <;> simp [rTr, hb, ProofBuilder.restrictTransition]

theorem joinNodes_absent (st : State P) (ctr : RefStep.ChildTr M P Nonce)
    (hlive : LiveViews st) {d : NodeID} {c : Context}
    {l : EnumeratedNetwork.LocalTransition Nonce} (hcb : ctr.base = .local_ d c l)
    (hnd : ∀ n, st.nodes[d]? ≠ some (some n)) :
    joinNodes pcall0 crypto codec st ctr = st.nodes := by
  apply List.ext_getElem
  · exact joinNodes_length pcall0 crypto codec st ctr
  · intro i h1 h2
    rw [joinNodes_getElem pcall0 crypto codec st ctr i h2]
    cases hi : st.nodes[i] with
    | none => rfl
    | some n =>
      simp only [Option.map_some]
      have hn : HonestNode st.nodes i n := by
        show st.nodes[i]? = some (some n)
        rw [List.getElem?_eq_getElem h2, hi]
      congr 1
      refine EdgeStepAll.joinNode_stationary pcall0 crypto codec st ctr hlive i n hn
        (fun d' j l' h => ?_)
      rw [hcb] at h
      simp only [EnumeratedNetwork.Transition.local_.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      intro hid
      subst hid
      exact hnd n hn

theorem extra_absent (st : State P) (hlive : LiveViews st)
    {tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)}
    (q : Option Query) {d : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce} (hb : tr.base = .local_ d ctx l)
    (hnd : ∀ n, st.nodes[d]? ≠ some (some n)) :
    interpretExtra (nextState pcall0 crypto codec st tr q) =
      AbstractChain.nextBase (interpretPrivateCall pcall0 codec) crypto (RefStep.ast st)
        { base := tr.base,
          abs := RefStep.interpretTransition pcall0 crypto codec st
            (nextState pcall0 crypto codec st tr q) tr } := by
  obtain ⟨c', hc'⟩ := rTr_local crypto codec q hb
  have he : (nextState pcall0 crypto codec st tr q).extra = st.extra := by
    rw [Bridge.nextState_extra_local pcall0 crypto codec st q hb]
    exact RefExtraFull.joinExtra_idle pcall0 crypto codec st _
      (Or.inr ⟨d, c', l, hc', hnd⟩)
  have hn : (nextState pcall0 crypto codec st tr q).nodes = st.nodes := by
    rw [Bridge.nextState_nodes_local pcall0 crypto codec st q hb]
    exact joinNodes_absent pcall0 crypto codec st _ hlive hc' hnd
  rw [interpretExtra_congr _ _ he hn]
  simp only [AbstractChain.nextBase, hb]
  unfold ifHonest
  have hd : (RefStep.ast st).nodes[d]? = (st.nodes[d]?).map (Option.map interpretNode) := by
    simp [RefStep.ast]
  rw [hd]
  cases hsd : st.nodes[d]? with
  | none => rfl
  | some o =>
    cases o with
    | none => rfl
    | some n => exact absurd hsd (hnd n)

def NewCertifiedChecked : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (q : Option Query) (d : NodeID) (c : ChainAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (n : Node),
    RefAssemble.StepPremise pcall0 params crypto codec st tr q →
    tr.base = .local_ d c l → st.nodes[d]? = some (some n) →
    ∀ w b rq, interpretCertified st w = none →
      interpretCertified (nextState pcall0 crypto codec st tr q) w = some b →
      b.request = some rq → (c.toReads.checkRequest rq ()).isSome = true

def PayloadCheckedInvar : Prop :=
  ∀ st : State P, ChainEdgeInvar pcall0 codec st →
    RefExtraFull.VcertxPayloadChecked pcall0 codec st

def SendKept : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (q : Option Query) (d : NodeID) (c : ChainAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (n : Node),
    RefAssemble.StepPremise pcall0 params crypto codec st tr q →
    tr.base = .local_ d c l → st.nodes[d]? = some (some n) →
    ∀ w, (interpretExtra (nextState pcall0 crypto codec st tr q)).send w =
      AbstractChain.nextSend (interpretPrivateCall pcall0 codec) crypto (RefStep.ast st)
        (RefExtra.absTr pcall0 crypto codec st
          (nextState pcall0 crypto codec st tr q) tr) w

def PrecommitVotersKept : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (q : Option Query) (d : NodeID) (c : ChainAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (n : Node),
    RefAssemble.StepPremise pcall0 params crypto codec st tr q →
    tr.base = .local_ d c l → st.nodes[d]? = some (some n) →
    ∀ u, RefExtra.wm pcall0 crypto codec st (nextState pcall0 crypto codec st tr q) tr =
        some u →
      interpretPrecommitted (nextState pcall0 crypto codec st tr q) u = true →
      AbstractChain.PrecommitVotersOk (ProofBuilder.nextNodes
        (AbstractChain.nextNode (interpretPrivateCall pcall0 codec) crypto)
        (RefStep.ast st)
        (RefExtra.absTr pcall0 crypto codec st (nextState pcall0 crypto codec st tr q) tr)) u

theorem extra_honest
    (hkept : RefAssemble.InvarKept pcall0 params crypto codec)
    (hrefl : RefExtraFull.VcertxRefl pcall0 codec)
    (hreqI : NewCertifiedChecked pcall0 params crypto codec)
    (hpayI : PayloadCheckedInvar pcall0 codec)
    (hagree : PhaseAgree.PhasesAgree pcall0 codec)
    (hsendK : SendKept pcall0 params crypto codec)
    (hpvK : PrecommitVotersKept pcall0 params crypto codec)
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (q : Option Query) {d : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce} (hb : tr.base = .local_ d ctx l)
    {n : Node} (hsd : st.nodes[d]? = some (some n))
    (hP : RefAssemble.StepPremise pcall0 params crypto codec st tr q) :
    interpretExtra (nextState pcall0 crypto codec st tr q) =
      AbstractChain.nextBase (interpretPrivateCall pcall0 codec) crypto (RefStep.ast st)
        { base := tr.base,
          abs := RefStep.interpretTransition pcall0 crypto codec st
            (nextState pcall0 crypto codec st tr q) tr } := by
  obtain ⟨hI, hq, hA⟩ := hP
  have hlive : LiveViews st := hI.2.2.2.1
  obtain ⟨c', hc'⟩ := rTr_local crypto codec q hb
  have hI' := hkept st tr q ⟨hI, hq, hA⟩
  have hsendEq := hsendK st tr q d ctx l n ⟨hI, hq, hA⟩ hb hsd
  have hreq := hreqI st tr q d ctx l n ⟨hI, hq, hA⟩ hb hsd
  have hpv := hpvK st tr q d ctx l n ⟨hI, hq, hA⟩ hb hsd
  have hh : HonestNode (RefStep.ast st).nodes d (interpretNode n) := by
    show (st.nodes.map fun o => o.map interpretNode)[d]? = some (some (interpretNode n))
    simp [hsd]
  have hvoted : AbstractChain.CertifyVotedOk (interpretPrivateCall pcall0 codec) crypto
      (RefStep.ast st)
      (RefExtra.absTr pcall0 crypto codec st (nextState pcall0 crypto codec st tr q) tr)
      (interpretCertified (nextState pcall0 crypto codec st tr q)) := by
    intro u b _ hb'
    have hst := Bridge.nextState_local pcall0 crypto codec st q hb
    have hV := hI'.2.1
    rw [hst] at hb' hV
    obtain ⟨id, n', pay, hn', hvote, hblk⟩ := certVoted_of_votes pcall0 codec _ hV u b hb'
    have hvs : (viewNode n' u).pvote.isSome = true := by
      cases hq : (viewNode n' u).pvote with
      | none => rw [hq] at hvote; cases hvote
      | some _ => rfl
    obtain ⟨n, hn, rfl⟩ := joinNodes_honest_pre (pcall0 := pcall0) (crypto := crypto)
      (codec := codec) (st := st) (tr := rTr crypto codec tr q) id n' hn'
    have hc := KeptNode.nodeCorr pcall0 crypto codec st tr q hI hq hb id n hn
    refine ⟨id, interpretNode n, pay, ?_, ?_, ?_, hblk⟩
    · show (st.nodes.map fun o => o.map interpretNode)[id]? = some (some (interpretNode n))
      simp [hn]
    · show ((AbstractChain.nextNode _ crypto _
        { base := tr.base,
          abs := RefStep.interpretTransition pcall0 crypto codec st
            (nextState pcall0 crypto codec st tr q) tr } id (interpretNode n)).views u).voted =
        true
      rw [← hc]
      exact hvs
    · show ((AbstractChain.nextNode _ crypto _
        { base := tr.base,
          abs := RefStep.interpretTransition pcall0 crypto codec st
            (nextState pcall0 crypto codec st tr q) tr } id (interpretNode n)).views u).vote =
        some pay
      rw [← hc]
      exact hvote
  rw [Bridge.nextState_local pcall0 crypto codec st q hb] at hI' hsendEq hreq hvoted hpv ⊢
  exact PhaseAgree.extraStepOk_join' pcall0 crypto codec st (rTr crypto codec tr q) tr
    hb hc' hh hlive hI'.1 hrefl (hpayI st hI) hagree hreq hvoted hsendEq
    (sendCertified_of_invar pcall0 codec _ hI')
    (precommitted_of_committed pcall0 codec _ hI') hpv

theorem extraKept_of
    (hkept : RefAssemble.InvarKept pcall0 params crypto codec)
    (hrefl : RefExtraFull.VcertxRefl pcall0 codec)
    (hreqI : NewCertifiedChecked pcall0 params crypto codec)
    (hpayI : PayloadCheckedInvar pcall0 codec)
    (hagree : PhaseAgree.PhasesAgree pcall0 codec)
    (hsendK : SendKept pcall0 params crypto codec)
    (hpvK : PrecommitVotersKept pcall0 params crypto codec) :
    RefAssemble.ExtraKept pcall0 params crypto codec := by
  intro st tr q hP
  rw [target_eq pcall0 params crypto codec st tr q]
  have hcases : (∃ g, tr.base = .global g) ∨ ∃ d ctx l, tr.base = .local_ d ctx l := by
    cases tr.base <;> simp
  rcases hcases with ⟨g, hb⟩ | ⟨d, ctx, l, hb⟩
  · exact extra_global pcall0 crypto codec st q hb
  · by_cases hnd : ∀ n, st.nodes[d]? ≠ some (some n)
    · exact extra_absent pcall0 crypto codec st hP.1.2.2.2.1 q hb hnd
    · simp only [not_forall, not_not] at hnd
      obtain ⟨n, hsd⟩ := hnd
      exact extra_honest pcall0 params crypto codec hkept hrefl hreqI hpayI hagree hsendK
        hpvK st tr q hb hsd hP

end KeptExtra

end ChainRestriction
