import Lib4H.Chain.LiveLink
import Lib4H.Chain.LiveRotate
import Lib4H.Chain.LiveInvar
import Lib4H.Chain.RefProof
import Lib4H.Chain.Bridge
import Lib4H.Chain.CommitVoteStep

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveRegion

variable {M P Nonce : Type}

def RegionTier (st : State P) : Prop :=
  st.stable = true ∧ SyncOk st ∧ FrontierBounded st ∧ RegionAt st (frontier st)

noncomputable def regionTask (st : State P) : ProofBuilder.AbstractTask Task :=
  .extraF (frontier st, .commitF (uncommitted st (frontier st)))

theorem measure_region {Mg : Type} (codec : Codec.Bytes (View × Mg))
    (task : AbstractChain.Task) (st : State P) (h : RegionTier st) :
    measure codec task st = ((1, 0), regionTask st) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp [measure, h1, h2, h3, h4, regionTask]

def APremise {Pr : Type} (pcall : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (w : View) (st : AbstractChain.State Pr)
    (tr : AbstractChain.Transition Pr Nonce) : Prop :=
  (∀ id node, HonestNode st.nodes id node → ∀ u, w ≤ u →
    AbstractChain.HonestSend st.extra u → ((node.views u).commit).isNone = true) ∧
  (∀ id node, HonestNode st.nodes id node → ∀ u, w ≤ u →
    AbstractChain.HonestSend st.extra u → ∀ p, (node.views (u + 1)).entry = some p →
      ¬ AbstractChain.CommitEntry p u) ∧
  AbstractChain.SomeEntered st.nodes w ∧
  AbstractChain.NoGapFrom st.nodes w ∧
  st.stable = true ∧
  AbstractChain.LiveStep pcall crypto st tr ∧
  AbstractChain.TimelyFrom st tr

section Rework
variable {Pr : Type} {pcall : AbstractChain.PrivateCall Pr}
  {crypto : Cryptosystem Nonce} {st : AbstractChain.State Pr}
  {tr : AbstractChain.Transition Pr Nonce}

theorem liveContextAt_toP (p : NodeID) {node id evt ctx}
    (h : AbstractChain.LiveContextAt pcall st node id evt ctx) :
    AbstractChain.LiveContextAtP p pcall st node id evt ctx :=
  ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩,
    fun _ => h.2.2.2.2.1⟩

theorem liveContextAtP_toCore {p : NodeID} {node id evt ctx}
    (h : AbstractChain.LiveContextAtP p pcall st node id evt ctx) :
    AbstractChain.LiveContextCore pcall st node id evt ctx :=
  h.1

theorem liveStep_toP (p : NodeID)
    (h : AbstractChain.LiveStep pcall crypto st tr) :
    AbstractChain.LiveStepP p pcall crypto st tr := by
  unfold AbstractChain.LiveStep at h
  unfold AbstractChain.LiveStepP
  generalize tr.base = b at h ⊢
  cases b with
  | local_ dest ctx k => exact fun node hn => liveContextAt_toP p (h node hn)
  | global _ => trivial

theorem liveStepP_toCore {p : NodeID}
    (h : AbstractChain.LiveStepP p pcall crypto st tr) :
    AbstractChain.LiveStepCore pcall crypto st tr := by
  unfold AbstractChain.LiveStepP at h
  unfold AbstractChain.LiveStepCore
  generalize tr.base = b at h ⊢
  cases b with
  | local_ dest ctx k => exact fun node hn => (h node hn).1
  | global _ => trivial

theorem timelyFrom_toAt (w : View) (h : AbstractChain.TimelyFrom st tr) :
    AbstractChain.TimelyAt w st tr := by
  unfold AbstractChain.TimelyFrom at h
  unfold AbstractChain.TimelyAt
  generalize tr.base = b at h ⊢
  cases b with
  | local_ dest ctx k => exact fun node hn _ => h node hn
  | global _ => trivial

end Rework

def APremiseCore {Pr : Type} (pcall : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (w : View) (st : AbstractChain.State Pr)
    (tr : AbstractChain.Transition Pr Nonce) : Prop :=
  (∀ id node, HonestNode st.nodes id node → ∀ u, w ≤ u →
    AbstractChain.HonestSend st.extra u → ((node.views u).commit).isNone = true) ∧
  (∀ id node, HonestNode st.nodes id node → ∀ u, w ≤ u →
    AbstractChain.HonestSend st.extra u → ∀ p, (node.views (u + 1)).entry = some p →
      ¬ AbstractChain.CommitEntry p u) ∧
  AbstractChain.SomeEntered st.nodes w ∧
  AbstractChain.NoGapFrom st.nodes w ∧
  st.stable = true ∧
  AbstractChain.LiveStepCore pcall crypto st tr

def APremiseP {Pr : Type} (pcall : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (p : NodeID) (w : View) (st : AbstractChain.State Pr)
    (tr : AbstractChain.Transition Pr Nonce) : Prop :=
  (∀ id node, HonestNode st.nodes id node → ∀ u, w ≤ u →
    AbstractChain.HonestSend st.extra u → ((node.views u).commit).isNone = true) ∧
  (∀ id node, HonestNode st.nodes id node → ∀ u, w ≤ u →
    AbstractChain.HonestSend st.extra u → ∀ p, (node.views (u + 1)).entry = some p →
      ¬ AbstractChain.CommitEntry p u) ∧
  AbstractChain.SomeEntered st.nodes w ∧
  AbstractChain.NoGapFrom st.nodes w ∧
  st.stable = true ∧
  (∃ node, HonestNode st.nodes p node) ∧
  AbstractChain.LiveStepP p pcall crypto st tr ∧
  AbstractChain.TimelyAt w st tr

theorem APremise.toP {Pr : Type} {pcall : AbstractChain.PrivateCall Pr}
    {crypto : Cryptosystem Nonce} {w : View} {st : AbstractChain.State Pr}
    {tr : AbstractChain.Transition Pr Nonce} {p : NodeID}
    (hp : ∃ node, HonestNode st.nodes p node)
    (h : APremise pcall crypto w st tr) : APremiseP pcall crypto p w st tr :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hp,
    liveStep_toP p h.2.2.2.2.2.1, timelyFrom_toAt w h.2.2.2.2.2.2⟩

theorem APremiseP.toCore {Pr : Type} {pcall : AbstractChain.PrivateCall Pr}
    {crypto : Cryptosystem Nonce} {w : View} {st : AbstractChain.State Pr}
    {tr : AbstractChain.Transition Pr Nonce} {p : NodeID}
    (h : APremiseP pcall crypto p w st tr) : APremiseCore pcall crypto w st tr :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    liveStepP_toCore h.2.2.2.2.2.2.1⟩

theorem APremise.toCore {Pr : Type} {pcall : AbstractChain.PrivateCall Pr}
    {crypto : Cryptosystem Nonce} {w : View} {st : AbstractChain.State Pr}
    {tr : AbstractChain.Transition Pr Nonce}
    (h : APremise pcall crypto w st tr) : APremiseCore pcall crypto w st tr := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  have h6 := h.2.2.2.2.2.1
  unfold AbstractChain.LiveStep at h6
  unfold AbstractChain.LiveStepCore
  generalize tr.base = b at h6 ⊢
  cases b with
  | local_ dest ctx k => exact fun node hn => (liveContextAt_toP dest (h6 node hn)).1
  | global _ => trivial

def AConclusion {Pr : Type} (pcall : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (w : View) (st : AbstractChain.State Pr)
    (tr : AbstractChain.Transition Pr Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx (.message ..) =>
    ∃ node, HonestNode st.nodes dest node ∧
    ∃ u, w ≤ u ∧ AbstractChain.HonestSend st.extra u ∧
      (AbstractChain.CommitStep pcall st.extra ctx.toReads (node.views u) dest
        (EnumeratedNetwork.transitionEvent crypto tr.base) u ∨
       ((node.views (u + 1)).entry = none ∧
        ∃ p, ((AbstractChain.nextNodeLocal pcall crypto st node tr).views (u + 1)).entry
          = some p ∧ AbstractChain.CommitEntry p u))
  | _ => False

theorem aFair_iff {Pr : Type} (pcall : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (w : View) (st : AbstractChain.State Pr)
    (tr : AbstractChain.Transition Pr Nonce) :
    AbstractChain.Fair pcall crypto (.decideF w) st tr ↔
      (APremise pcall crypto w st tr → AConclusion pcall crypto w st tr) :=
  Iff.rfl

theorem w_le_frontier (codec : Codec.Bytes (View × M)) (st : State P)
    (hF : FrontierBounded st) {w : View}
    (h : AbstractChain.SomeEntered (istate codec st).nodes w) :
    w ≤ frontier st :=
  frontier_greatest st hF w (LiveLink.someEnteredAt_of_istate codec st h)

noncomputable def aTr (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) : AbstractChain.Transition (Private P) Nonce :=
  { base := tr.base,
    abs := (refinement pcall0 ([] : List (Option ChainAPI.Parameters)) crypto).reftr
      crypto codec st tr qy }

def taskView : AbstractChain.Task → View
  | .decideF w => w
  | .decideP w _ => w
  | .advanceF w => w

section Accessors
variable {Pr : Type} {pcall : AbstractChain.PrivateCall Pr}
  {crypto : Cryptosystem Nonce} {w : View} {st : AbstractChain.State Pr}
  {tr : AbstractChain.Transition Pr Nonce}

theorem APremise.noCommit (h : APremise pcall crypto w st tr) :
    ∀ id node, HonestNode st.nodes id node → ∀ u, w ≤ u →
      AbstractChain.HonestSend st.extra u → ((node.views u).commit).isNone = true :=
  h.1
theorem APremise.noCommitEntry (h : APremise pcall crypto w st tr) :
    ∀ id node, HonestNode st.nodes id node → ∀ u, w ≤ u →
      AbstractChain.HonestSend st.extra u → ∀ p, (node.views (u + 1)).entry = some p →
        ¬ AbstractChain.CommitEntry p u :=
  h.2.1
theorem APremise.someEntered (h : APremise pcall crypto w st tr) :
    AbstractChain.SomeEntered st.nodes w := h.2.2.1
theorem APremise.noGap (h : APremise pcall crypto w st tr) :
    AbstractChain.NoGapFrom st.nodes w := h.2.2.2.1
theorem APremise.stable (h : APremise pcall crypto w st tr) :
    st.stable = true := h.2.2.2.2.1
theorem APremise.liveStep (h : APremise pcall crypto w st tr) :
    AbstractChain.LiveStep pcall crypto st tr := h.2.2.2.2.2.1
theorem APremise.timely (h : APremise pcall crypto w st tr) :
    AbstractChain.TimelyFrom st tr := h.2.2.2.2.2.2

theorem fair_of_imp {atask : AbstractChain.Task}
    (h : APremise pcall crypto (taskView atask) st tr →
      AConclusion pcall crypto (taskView atask) st tr) :
    fairOldA pcall crypto atask st tr := by
  cases atask with
  | decideF w => exact h
  | decideP _ _ => trivial
  | advanceF _ => trivial

end Accessors

theorem nf_premise (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) {atask : AbstractChain.Task} {st : State P}
    {tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)}
    {qy : Option Query}
    (hnf : ¬ LiveRotate.Fair2 pcall0 params crypto codec atask st tr qy) :
    APremise (interpretPrivateCall pcall0 codec) crypto (taskView atask) (istate codec st)
      (aTr pcall0 crypto codec st tr qy) := by
  cases atask with
  | decideF w => exact Classical.byContradiction fun h => hnf (fun hp => absurd hp h)
  | decideP _ _ => exact absurd trivial hnf
  | advanceF _ => exact absurd trivial hnf

theorem nf_conclusion (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) {atask : AbstractChain.Task} {st : State P}
    {tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)}
    {qy : Option Query}
    (hnf : ¬ LiveRotate.Fair2 pcall0 params crypto codec atask st tr qy) :
    ¬ AConclusion (interpretPrivateCall pcall0 codec) crypto (taskView atask) (istate codec st)
      (aTr pcall0 crypto codec st tr qy) := by
  cases atask with
  | decideF w => exact fun hc => hnf (fun _ => hc)
  | decideP _ _ => exact absurd trivial hnf
  | advanceF _ => exact absurd trivial hnf

theorem nf_core (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) {atask : AbstractChain.Task} {st : State P}
    {tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)}
    {qy : Option Query}
    (hnf : ¬ LiveRotate.Fair2 pcall0 params crypto codec atask st tr qy) :
    APremiseCore (interpretPrivateCall pcall0 codec) crypto (taskView atask) (istate codec st)
      (aTr pcall0 crypto codec st tr qy) :=
  (nf_premise pcall0 params crypto codec hnf).toCore

theorem nf_liveStepP (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) {atask : AbstractChain.Task} {st : State P}
    {tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)}
    {qy : Option Query} (p : NodeID)
    (hnf : ¬ LiveRotate.Fair2 pcall0 params crypto codec atask st tr qy) :
    AbstractChain.LiveStepP p (interpretPrivateCall pcall0 codec) crypto (istate codec st)
      (aTr pcall0 crypto codec st tr qy) :=
  liveStep_toP p (nf_premise pcall0 params crypto codec hnf).liveStep

theorem nf_timelyAt (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) {atask : AbstractChain.Task} {st : State P}
    {tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)}
    {qy : Option Query} (w : View)
    (hnf : ¬ LiveRotate.Fair2 pcall0 params crypto codec atask st tr qy) :
    AbstractChain.TimelyAt w (istate codec st) (aTr pcall0 crypto codec st tr qy) :=
  timelyFrom_toAt w (nf_premise pcall0 params crypto codec hnf).timely

def StepOk (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) : Prop :=
  ChainEdgeInvar pcall0 codec st ∧
  ProofBuilder.QueryValidity crypto codec
    ((cVx M P Nonce).Qyp crypto codec pcall0) st tr.base qy ∧
  aCond crypto codec pcall0 (istate codec st) (aTr pcall0 crypto codec st tr qy)

def RegionFairDelivers (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P) tr qy w, RegionTier st → StepOk pcall0 crypto codec st tr qy →
    APremise (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
      (aTr pcall0 crypto codec st tr qy) →
    ProofBuilder.Fair (cVx M P Nonce).Tickp ((cVx M P Nonce).Fair crypto codec pcall0)
      (regionTask st) st (rTr crypto codec tr qy) →
    AConclusion (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
      (aTr pcall0 crypto codec st tr qy)

def RegionKept (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P) tr qy w (task : AbstractChain.Task), RegionTier st →
    StepOk pcall0 crypto codec st tr qy →
    APremise (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
      (aTr pcall0 crypto codec st tr qy) →
    ¬ AConclusion (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
      (aTr pcall0 crypto codec st tr qy) →
    measure codec task (nextState pcall0 crypto codec st tr qy) = ((1, 0), regionTask st)

noncomputable def vtrAt {C : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (c0 : JoinProgram.MapContext View C)
    (st : ProofBuilder.AbstractState (Nat → Option (AbstractHotStuffView.ExtraState P))
      (Nat → Option AbstractHotStuffView.Node))
    (b : EnumeratedNetwork.Transition (JoinProgram.MapContext View C) Nonce)
    (a : View → AbstractHotStuffView.ExtraTransition P) (w : View) :
    AbstractNetwork.Transition C Nonce (AbstractHotStuffView.ExtraTransition P) :=
  { base := JoinNetwork.baseTransitionAt codec
      (ProofBuilder.wrapTransition crypto codec c0 st b) w,
    abs := a w }

theorem childFair_unfold (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) {e : AbstractHotStuffView.ExtraState P}
    (he : st.extra (frontier st) = some e)
    (h : ProofBuilder.Fair (cVx M P Nonce).Tickp
      ((cVx M P Nonce).Fair crypto codec pcall0) (regionTask st) st
      (rTr crypto codec tr qy)) :
    ∃ c0, AbstractHotStuffView.Fair (pcallAt pcall0 codec (frontier st)) crypto
      (JoinProgram.codecAt codec (frontier st))
      (.commitF (uncommitted st (frontier st))) (stAt st (frontier st) e)
      (vtrAt crypto codec c0 st (rTr crypto codec tr qy).base tr.abs (frontier st)) := by
  have hm : Dafny.IMap.Mem st.extra (frontier st) := by
    simp [Dafny.IMap.Mem, he]
  have h' := h hm
  simp only [Dafny.IMap.get, he] at h'
  exact ⟨_, h'⟩

theorem viewLiveStep_vtrAtCore (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (c0 : JoinProgram.MapContext View HotStuffViewAPI.Context)
    {e : AbstractHotStuffView.ExtraState P}
    (hinv : ChainEdgeInvar pcall0 codec st) (hfb : FrontierBounded st)
    (hq : ProofBuilder.QueryValidity crypto codec
      ((cVx M P Nonce).Qyp crypto codec pcall0) st tr.base qy)
    (hls : AbstractChain.LiveStepCore (interpretPrivateCall pcall0 codec) crypto
      (istate codec st) (aTr pcall0 crypto codec st tr qy))
    (he : st.extra (frontier st) = some e) :
    AbstractHotStuffView.LiveStep (stAt st (frontier st) e)
      (vtrAt crypto codec c0 st (rTr crypto codec tr qy).base tr.abs (frontier st)) := by
  unfold AbstractHotStuffView.LiveStep
  split
  · rename_i d' c l' hb'
    intro x hx
    obtain ⟨n, hn, rfl⟩ := LiveLink.honest_view hinv.2.2.2.1 hx
    have hpres : st.nodes[d']? = some (some n) := hn
    obtain ⟨c1, l1, hw⟩ := ProofStep.baseTransitionAt_dest codec _ _ d' c l' hb'
    have hr := wrapTransition_eq_local crypto codec c0 st _ d' c1 l1 n hpres hw
    rcases hb : tr.base with g | ⟨d, ctx, l⟩
    · rw [Bridge.rTr_base_global crypto codec qy hb] at hr; cases hr
    · cases qy with
      | none =>
        rw [Bridge.rTr_base_local_none crypto codec hb] at hr
        simp only [EnumeratedNetwork.Transition.local_.injEq] at hr
        obtain ⟨rfl, -, -⟩ := hr
        have h1 := hq.1
        rw [hb] at h1
        obtain ⟨hlt, hs⟩ := ProofStep.honest_present st.nodes d n hn
        have : (none : Option Query).isSome = true :=
          h1.mp ⟨hlt, by simpa [List.getElem!_eq_getElem?_getD, hlt] using hs⟩
        cases this
      | some q =>
        have hr' := hr
        rw [Bridge.rTr_base_local crypto codec q hb] at hr'
        simp only [EnumeratedNetwork.Transition.local_.injEq] at hr'
        obtain ⟨rfl, -, -⟩ := hr'
        have hlive : ∀ node, HonestNode (istate codec st).nodes d node →
            AbstractChain.LiveContextCore (interpretPrivateCall pcall0 codec)
              (istate codec st) node d
              (EnumeratedNetwork.transitionEvent crypto tr.base) ctx := by
          unfold AbstractChain.LiveStepCore at hls
          simp only [aTr] at hls
          rw [hb] at hls
          rw [hb]
          exact hls
        have hwl := wrapTransition_local crypto codec c0 st d
          (ChainImplementation.context codec
            (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx) l n hpres
        have hvs := LiveLink.viewLiveStep_at_frontier pcall0 codec st hinv hfb q d ctx l
          hlive he (vtrAt crypto codec c0 st (rTr crypto codec tr (some q)).base tr.abs
            (frontier st)) (by
              simp only [vtrAt]
              rw [Bridge.rTr_base_local crypto codec q hb, hwl])
        unfold AbstractHotStuffView.LiveStep at hvs
        rw [hb'] at hvs
        exact hvs _ hx
  · trivial

theorem viewLiveStep_vtrAt (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (c0 : JoinProgram.MapContext View HotStuffViewAPI.Context)
    {e : AbstractHotStuffView.ExtraState P}
    (hinv : ChainEdgeInvar pcall0 codec st) (hfb : FrontierBounded st)
    (hq : ProofBuilder.QueryValidity crypto codec
      ((cVx M P Nonce).Qyp crypto codec pcall0) st tr.base qy)
    (hls : AbstractChain.LiveStep (interpretPrivateCall pcall0 codec) crypto
      (istate codec st) (aTr pcall0 crypto codec st tr qy))
    (he : st.extra (frontier st) = some e) :
    AbstractHotStuffView.LiveStep (stAt st (frontier st) e)
      (vtrAt crypto codec c0 st (rTr crypto codec tr qy).base tr.abs (frontier st)) :=
  viewLiveStep_vtrAtCore pcall0 crypto codec st tr qy c0 hinv hfb hq
    (liveStepP_toCore (liveStep_toP 0 hls)) he

theorem uncommitted_lacks (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View) (htier : RegionTier st)
    (hp : APremise (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
      (aTr pcall0 crypto codec st tr qy)) :
    LacksCommit st (frontier st) (uncommitted st (frontier st)) := by
  by_cases h : ∃ id, LacksCommit st (frontier st) id
  · simp only [uncommitted, h, dif_pos]; exact Nat.find_spec h
  · exfalso
    obtain ⟨-, -, hF, ⟨ex, hex, -, -, v, pf, hsend⟩, -, -⟩ := htier
    obtain ⟨id, n, hn, -⟩ := frontier_spec st hF
    have hw := w_le_frontier codec st hF hp.someEntered
    have hc := hp.1 id (interpretNode n) (LiveLink.honest_istate_of codec st hn)
      (frontier st) hw ⟨v, pf, by
        simp [istate, ProofBuilder.semiInterpretStateExtra, interpretExtra, hex, hsend]⟩
    apply h
    refine ⟨id, n, hn, ?_⟩
    simpa [interpretNode, interpretViewNode] using hc

theorem childPremise_of (st : State P) (hlive : LiveViews st) {x : NodeID}
    {W : View} (e : AbstractHotStuffView.ExtraState P) (hlk : LacksCommit st W x) :
    (∃ node, HonestNode (stAt st W e).nodes x node) ∧
    (∀ node, HonestNode (stAt st W e).nodes x node → node.ccert.isNone = true) := by
  obtain ⟨n, hn, hcn⟩ := hlk
  have hn' : st.nodes[x]? = some (some n) := hn
  constructor
  · refine ⟨viewNode n W, ?_⟩
    show (ProofBuilder.nodesOverNat st.nodes W)[x]? = some (some (viewNode n W))
    rw [nodesOverNat_eq hlive]
    simp [viewNodes, hn', viewNode]
  · intro node hx
    obtain ⟨n', hn2, rfl⟩ := LiveLink.honest_view hlive hx
    have h2 : st.nodes[x]? = some (some n') := hn2
    rw [hn'] at h2
    cases h2
    simp [hcn]

def ChildCommitDelivers (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P) tr qy w c0 (e : AbstractHotStuffView.ExtraState P) node,
    RegionTier st → StepOk pcall0 crypto codec st tr qy →
    APremise (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
      (aTr pcall0 crypto codec st tr qy) →
    st.extra (frontier st) = some e →
    HonestNode (stAt st (frontier st) e).nodes (uncommitted st (frontier st)) node →
    (let vtr := vtrAt crypto codec c0 st (rTr crypto codec tr qy).base tr.abs
        (frontier st)
     match vtr.base with
     | .local_ dest ctx (.message ..) =>
       dest = uncommitted st (frontier st) ∧
       AbstractHotStuffView.CommitReceiveTransitionOk
         (JoinProgram.codecAt codec (frontier st)) (pcallAt pcall0 codec (frontier st))
         (AbstractHotStuffView.proxy (stAt st (frontier st) e) node) dest
         (EnumeratedNetwork.transitionEvent crypto vtr.base) ctx.unseal_
     | _ => False) →
    AConclusion (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
      (aTr pcall0 crypto codec st tr qy)

theorem childCommitDelivers (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : ChildCommitDelivers pcall0 crypto codec := by
  intro st tr qy w c0 e node htier hok hp hex hx hmatch
  obtain ⟨-, -, hF, ⟨ex, hex', -, -, v, pf, hsend⟩, -, -⟩ := id htier
  rw [hex] at hex'; cases hex'
  have hinv := hok.1
  have hlive : LiveViews st := hinv.2.2.2.1
  have hmore : ChainMoreInvar pcall0 codec st := hinv.2.2.2.2
  simp only at hmatch
  split at hmatch
  case h_2 => exact hmatch.elim
  rename_i d' c cr src msg ps hb'
  obtain ⟨rfl, hcr⟩ := hmatch
  obtain ⟨n, hn, rfl⟩ := LiveLink.honest_view hlive hx
  have hpres : st.nodes[uncommitted st (frontier st)]? = some (some n) := hn
  simp only [vtrAt] at hb'
  obtain ⟨c1, l1, hw⟩ := ProofStep.baseTransitionAt_dest codec _ _ _ c _ hb'
  have hr := wrapTransition_eq_local crypto codec c0 st _ _ c1 l1 n hpres hw
  rcases hb : tr.base with g | ⟨d, ctx, l⟩
  · rw [Bridge.rTr_base_global crypto codec qy hb] at hr; cases hr
  cases qy with
  | none =>
    rw [Bridge.rTr_base_local_none crypto codec hb] at hr
    simp only [EnumeratedNetwork.Transition.local_.injEq] at hr
    obtain ⟨rfl, -, -⟩ := hr
    have h1 := hok.2.1.1
    rw [hb] at h1
    obtain ⟨hlt, hs⟩ := ProofStep.honest_present st.nodes _ n hn
    have : (none : Option Query).isSome = true :=
      h1.mp ⟨hlt, by simpa [List.getElem!_eq_getElem?_getD, hlt] using hs⟩
    cases this
  | some q =>
  have hr' := hr
  rw [Bridge.rTr_base_local crypto codec q hb] at hr'
  simp only [EnumeratedNetwork.Transition.local_.injEq] at hr'
  obtain ⟨rfl, rfl, rfl⟩ := hr'
  have hwl := wrapTransition_local crypto codec c0 st _
    (ChainImplementation.context codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx) l n hpres
  rw [Bridge.rTr_base_local crypto codec q hb, hwl] at hb'
  rcases ProofStep.baseTransitionAt_local_cases codec _ _ l (frontier st) with
    h1 | ⟨t, -, h1⟩ | ⟨cr', src', msg', ps', kmsg, rfl, hd, hk, h1⟩ | h1 <;>
    rw [h1] at hb' <;> simp only [EnumeratedNetwork.Transition.local_.injEq,
      reduceCtorEq] at hb'
  all_goals try (obtain ⟨-, -, h⟩ := hb'; cases h; done)
  obtain ⟨-, rfl, rfl, rfl, rfl, rfl⟩ := hb'
  have hev : EnumeratedNetwork.transitionEvent crypto
      (vtrAt crypto codec c0 st (rTr crypto codec tr (some q)).base tr.abs (frontier st)).base =
      EnumeratedNetwork.transitionEvent crypto tr.base := by
    simp only [vtrAt]; rw [hr, hwl, h1, hb]; rfl
  rw [hev, LiveLink.context_kctx] at hcr
  have hqv : ChildQueryValid pcall0 crypto codec st (uncommitted st (frontier st))
      (EnumeratedNetwork.transitionEvent crypto tr.base) q := by
    have := hok.2.1.2 q rfl
    rw [hb] at this ⊢
    exact this
  have hl := viewChangeLocalized_of hqv hmore.params
  have hcc := commitCorr_of hqv hlive hmore.params hinv.2.1 hinv.2.2.1 hmore.decodes
  have hevt' : EnumeratedNetwork.transitionEvent crypto tr.base =
      .message msg (EnumeratedNetwork.signMessages crypto ps src) := by rw [hb]; rfl
  have hmv : (codec.dec msg).map (·.1) = some (frontier st) := by rw [hd, ← hk]; rfl
  have hcs := (hcc n hn msg _ (frontier st) e ctx.toReads hevt' hmv hex).mpr (by
    rw [unseal_eq hqv hl]; exact hcr)
  unfold AConclusion
  simp only [aTr]
  rw [hb]
  refine ⟨interpretNode n, LiveLink.honest_istate_of codec st hn, frontier st,
    w_le_frontier codec st hF hp.someEntered, ⟨v, pf, by
      simp [istate, ProofBuilder.semiInterpretStateExtra, interpretExtra, hex, hsend]⟩,
    Or.inl ?_⟩
  rw [← hb]
  exact hcs

theorem regionFairDelivers_of (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (hdel : ChildCommitDelivers pcall0 crypto codec) :
    RegionFairDelivers pcall0 crypto codec := by
  intro st tr qy w htier hok hp hf
  obtain ⟨hstab, -, hF, ⟨ex, hex, hcom, hcs, v, pf, hsend⟩, -, -⟩ := id htier
  obtain ⟨c0, hv⟩ := childFair_unfold pcall0 crypto codec st tr qy hex hf
  have hlk := uncommitted_lacks pcall0 crypto codec st tr qy w htier hp
  obtain ⟨⟨node, hn⟩, hcc⟩ := childPremise_of st hok.1.2.2.2.1 ex hlk
  have hls := viewLiveStep_vtrAt pcall0 crypto codec st tr qy c0 hok.1 hF hok.2.1
    hp.liveStep hex
  refine hdel st tr qy w c0 ex node htier hok hp hex hn ?_
  exact hv node hn ⟨hcc node hn, by simp [stAt, hsend], by simp [stAt, hsend],
    hcom, hcs, hstab, hls⟩

theorem region_ok (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hfair : RegionFairDelivers pcall0 crypto codec)
    (hkept : RegionKept pcall0 crypto codec)
    (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (htier : RegionTier st) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt crypto
      codec (cVx M P Nonce).ctx0 ChainImplementation.context
      (refinement pcall0 params crypto).Invar
      (refinement pcall0 params crypto).Less
      (refinement pcall0 params crypto).refst
      (refinement pcall0 params crypto).refn
      (refinement pcall0 params crypto).reftr
      measureOld
      ((cVx M P Nonce).extra' crypto codec pcall0)
      ((cVx M P Nonce).node' crypto codec pcall0)
      (cVx M P Nonce).Tickp
      ((cVx M P Nonce).Qyp crypto codec pcall0)
      ((cVx M P Nonce).Fair crypto codec pcall0)
      (fun atask st tr => fairOldA (interpretPrivateCall pcall0 codec) crypto atask st tr)
      (aCond crypto codec pcall0) atask st tr qy := by
  intro hpre
  have hok : StepOk pcall0 crypto codec st tr qy := hpre
  have hm := measure_region codec atask st htier
  show (match measure codec atask st,
      measure codec atask (nextState pcall0 crypto codec st tr qy) with
    | (amu, ctask), (amu', ctask') =>
      fairOldA (interpretPrivateCall pcall0 codec) crypto atask
          (istate codec st) (aTr pcall0 crypto codec st tr qy) ∨
        Orders.NatNat amu' amu ∨
        (¬ ProofBuilder.Fair (cVx M P Nonce).Tickp
            ((cVx M P Nonce).Fair crypto codec pcall0) ctask st
            (rTr crypto codec tr qy) ∧ amu = amu' ∧ ctask = ctask'))
  rw [hm]
  by_cases hp : APremise (interpretPrivateCall pcall0 codec) crypto (taskView atask)
      (istate codec st) (aTr pcall0 crypto codec st tr qy)
  · by_cases hc : AConclusion (interpretPrivateCall pcall0 codec) crypto (taskView atask)
        (istate codec st) (aTr pcall0 crypto codec st tr qy)
    · exact Or.inl (fair_of_imp fun _ => hc)
    · rw [hkept st tr qy _ atask htier hok hp hc]
      refine Or.inr (Or.inr ⟨fun hf => hc (hfair st tr qy _ htier hok hp hf), rfl, rfl⟩)
  · exact Or.inl (fair_of_imp fun h => absurd h hp)

theorem region_ok' (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hdel : ChildCommitDelivers pcall0 crypto codec)
    (hkept : RegionKept pcall0 crypto codec)
    (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (htier : RegionTier st) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt crypto
      codec (cVx M P Nonce).ctx0 ChainImplementation.context
      (refinement pcall0 params crypto).Invar
      (refinement pcall0 params crypto).Less
      (refinement pcall0 params crypto).refst
      (refinement pcall0 params crypto).refn
      (refinement pcall0 params crypto).reftr
      measureOld
      ((cVx M P Nonce).extra' crypto codec pcall0)
      ((cVx M P Nonce).node' crypto codec pcall0)
      (cVx M P Nonce).Tickp
      ((cVx M P Nonce).Qyp crypto codec pcall0)
      ((cVx M P Nonce).Fair crypto codec pcall0)
      (fun atask st tr => fairOldA (interpretPrivateCall pcall0 codec) crypto atask st tr)
      (aCond crypto codec pcall0) atask st tr qy :=
  region_ok pcall0 params crypto codec (regionFairDelivers_of pcall0 crypto codec hdel)
    hkept atask st tr qy htier

def NonFairStep (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View) : Prop :=
  RegionTier st ∧ StepOk pcall0 crypto codec st tr qy ∧
  APremise (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
    (aTr pcall0 crypto codec st tr qy) ∧
  ¬ AConclusion (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
    (aTr pcall0 crypto codec st tr qy)

def SyncKept (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st tr qy w, NonFairStep pcall0 crypto codec st tr qy w →
    (nextState pcall0 crypto codec st tr qy).stable = true ∧
    SyncOk (nextState pcall0 crypto codec st tr qy) ∧
    FrontierBounded (nextState pcall0 crypto codec st tr qy)

def FrontierStays (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st tr qy w, NonFairStep pcall0 crypto codec st tr qy w →
    frontier (nextState pcall0 crypto codec st tr qy) = frontier st

def RegionExtraKept (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st tr qy w, NonFairStep pcall0 crypto codec st tr qy w →
    ∃ ex, (nextState pcall0 crypto codec st tr qy).extra (frontier st) = some ex ∧
      ex.committing = true ∧ ex.cstable = true ∧ ∃ v pf, ex.send = some (v, some pf)

def QuietKept (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st tr qy w, NonFairStep pcall0 crypto codec st tr qy w →
    Quiet (nextState pcall0 crypto codec st tr qy) (frontier st)

def TickpAt (M P Nonce : Type) : Prop :=
  ∀ (st : State P) (w : View) e, (cVx M P Nonce).Tickp st → st.extra w = some e →
    AbstractHotStuffView.TickOk (stAt st w e)

def TimersKeptLocal (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st tr qy w, NonFairStep pcall0 crypto codec st tr qy w →
    tr.base ≠ .global .tick →
    ∀ id node, HonestNode (nextState pcall0 crypto codec st tr qy).nodes id node →
      (viewNode node (frontier st)).eproof.isSome = true →
      (nextState pcall0 crypto codec st tr qy).time ≤ (viewNode node (frontier st)).start +
        AbstractHotStuffView.committingTimer (nextState pcall0 crypto codec st tr qy).delay

def UncommittedKept (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st tr qy w, NonFairStep pcall0 crypto codec st tr qy w →
    uncommitted (nextState pcall0 crypto codec st tr qy) (frontier st) =
      uncommitted st (frontier st)

theorem timersSafe_tick (stv : AbstractHotStuffView.State P)
    (hst : stv.stable = true) (hc : stv.extra.committing = true)
    (hnot : ¬ AbstractHotStuffView.AllNodesCommitted stv.nodes)
    (htick : AbstractHotStuffView.TickOk stv) {id : NodeID}
    {node : AbstractHotStuffView.Node} (hn : HonestNode stv.nodes id node)
    (he : node.eproof.isSome = true)
    (hle : stv.time ≤ node.start + AbstractHotStuffView.committingTimer stv.delay) :
    stv.time + 1 ≤ node.start + AbstractHotStuffView.committingTimer stv.delay := by
  rcases Nat.lt_or_eq_of_le hle with h | h
  · exact h
  · exact absurd ((htick.2.1 hst id node hn).2 ⟨hc, he, h.symm⟩) hnot

theorem not_allCommitted_of (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query)
    (hok : StepOk pcall0 crypto codec st tr qy)
    (hlk : LacksCommit st (frontier st) (uncommitted st (frontier st)))
    (e : AbstractHotStuffView.ExtraState P) :
    ¬ AbstractHotStuffView.AllNodesCommitted (stAt st (frontier st) e).nodes := by
  intro hall
  obtain ⟨⟨node, hn⟩, hcc⟩ := childPremise_of st hok.1.2.2.2.1 e hlk
  have h1 := hall _ node hn
  have h2 := hcc node hn
  rw [Option.isNone_iff_eq_none] at h2
  rw [h2] at h1; cases h1

theorem not_allCommitted (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View) (htier : RegionTier st)
    (hok : StepOk pcall0 crypto codec st tr qy)
    (hp : APremise (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
      (aTr pcall0 crypto codec st tr qy))
    (e : AbstractHotStuffView.ExtraState P) :
    ¬ AbstractHotStuffView.AllNodesCommitted (stAt st (frontier st) e).nodes :=
  not_allCommitted_of pcall0 crypto codec st tr qy hok
    (uncommitted_lacks pcall0 crypto codec st tr qy w htier hp) e

theorem tick_cases (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hb : tr.base = .global .tick) :
    nextState pcall0 crypto codec st tr qy = st ∨
    ((cVx M P Nonce).Tickp st ∧
      (nextState pcall0 crypto codec st tr qy).time = st.time + 1 ∧
      (nextState pcall0 crypto codec st tr qy).nodes = st.nodes ∧
      (nextState pcall0 crypto codec st tr qy).delay = st.delay) := by
  have hr := Bridge.rTr_base_global crypto codec qy hb
  unfold nextState ProofBuilder.next
  rw [hr]
  by_cases ht : (cVx M P Nonce).Tickp st
  · right
    refine ⟨ht, ?_⟩
    simp only [true_and]
    rw [if_neg (by simpa using ht)]
    exact ⟨rfl, rfl, rfl⟩
  · left
    rw [if_pos (by simpa using ht)]

theorem timersKept_tick (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (htk : TickpAt M P Nonce) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (htier : RegionTier st) (hok : StepOk pcall0 crypto codec st tr qy)
    (hlk : LacksCommit st (frontier st) (uncommitted st (frontier st)))
    (hb : tr.base = .global .tick) :
    ∀ id node, HonestNode (nextState pcall0 crypto codec st tr qy).nodes id node →
      (viewNode node (frontier st)).eproof.isSome = true →
      (nextState pcall0 crypto codec st tr qy).time ≤ (viewNode node (frontier st)).start +
        AbstractHotStuffView.committingTimer (nextState pcall0 crypto codec st tr qy).delay := by
  intro id node hn he
  obtain ⟨hstab, -, -, ⟨ex, hex, hcom, -, -⟩, -, hts⟩ := _root_.id htier
  rcases tick_cases pcall0 crypto codec st tr qy hb with heq | ⟨htp, htime, hnodes, hdelay⟩
  · rw [heq] at hn ⊢; exact hts id node hn he
  · rw [hnodes] at hn
    rw [htime, hdelay]
    have hn' : st.nodes[id]? = some (some node) := hn
    have hv : HonestNode (stAt st (frontier st) ex).nodes id (viewNode node (frontier st)) := by
      show (ProofBuilder.nodesOverNat st.nodes (frontier st))[id]? =
        some (some (viewNode node (frontier st)))
      rw [nodesOverNat_eq hok.1.2.2.2.1]
      simp [viewNodes, hn', viewNode]
    exact timersSafe_tick (stAt st (frontier st) ex) hstab hcom
      (not_allCommitted_of pcall0 crypto codec st tr qy hok hlk ex)
      (htk st _ ex htp hex) hv he (hts id node hn he)

theorem regionTier_next (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (htk : TickpAt M P Nonce) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (htier : RegionTier st) (hok : StepOk pcall0 crypto codec st tr qy)
    (hlk : LacksCommit st (frontier st) (uncommitted st (frontier st)))
    (hsync : (nextState pcall0 crypto codec st tr qy).stable = true ∧
      SyncOk (nextState pcall0 crypto codec st tr qy) ∧
      FrontierBounded (nextState pcall0 crypto codec st tr qy))
    (hf : frontier (nextState pcall0 crypto codec st tr qy) = frontier st)
    (hext : ∃ ex, (nextState pcall0 crypto codec st tr qy).extra (frontier st) = some ex ∧
      ex.committing = true ∧ ex.cstable = true ∧ ∃ v pf, ex.send = some (v, some pf))
    (hq : Quiet (nextState pcall0 crypto codec st tr qy) (frontier st))
    (hloc : tr.base ≠ .global .tick →
      ∀ id node, HonestNode (nextState pcall0 crypto codec st tr qy).nodes id node →
        (viewNode node (frontier st)).eproof.isSome = true →
        (nextState pcall0 crypto codec st tr qy).time ≤ (viewNode node (frontier st)).start +
          AbstractHotStuffView.committingTimer (nextState pcall0 crypto codec st tr qy).delay)
    (hunc : uncommitted (nextState pcall0 crypto codec st tr qy) (frontier st) =
      uncommitted st (frontier st)) :
    RegionTier (nextState pcall0 crypto codec st tr qy) ∧
      regionTask (nextState pcall0 crypto codec st tr qy) = regionTask st := by
  obtain ⟨h1, h2, h3⟩ := hsync
  have ht : RegionTier (nextState pcall0 crypto codec st tr qy) := by
    refine ⟨h1, h2, h3, ?_⟩
    rw [hf]
    refine ⟨hext, hq, ?_⟩
    by_cases hb : tr.base = .global .tick
    · exact timersKept_tick pcall0 crypto codec htk st tr qy htier hok hlk hb
    · exact hloc hb
  refine ⟨ht, ?_⟩
  simp only [regionTask, hf, hunc]

theorem region_kept (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hsync : SyncKept pcall0 crypto codec) (hfr : FrontierStays pcall0 crypto codec)
    (hext : RegionExtraKept pcall0 crypto codec) (hq : QuietKept pcall0 crypto codec)
    (htk : TickpAt M P Nonce) (hloc : TimersKeptLocal pcall0 crypto codec)
    (hunc : UncommittedKept pcall0 crypto codec) :
    RegionKept pcall0 crypto codec := by
  intro st tr qy w task htier hok hp hc
  have hnf : NonFairStep pcall0 crypto codec st tr qy w := ⟨htier, hok, hp, hc⟩
  obtain ⟨ht, hrt⟩ := regionTier_next pcall0 crypto codec htk st tr qy htier hok
    (uncommitted_lacks pcall0 crypto codec st tr qy w htier hp) (hsync st tr qy w hnf)
    (hfr st tr qy w hnf) (hext st tr qy w hnf) (hq st tr qy w hnf) (hloc st tr qy w hnf)
    (hunc st tr qy w hnf)
  rw [measure_region codec task _ ht, hrt]

theorem region_ok_final (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hsync : SyncKept pcall0 crypto codec) (hfr : FrontierStays pcall0 crypto codec)
    (hext : RegionExtraKept pcall0 crypto codec) (hq : QuietKept pcall0 crypto codec)
    (htk : TickpAt M P Nonce) (hloc : TimersKeptLocal pcall0 crypto codec)
    (hunc : UncommittedKept pcall0 crypto codec)
    (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (htier : RegionTier st) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt crypto
      codec (cVx M P Nonce).ctx0 ChainImplementation.context
      (refinement pcall0 params crypto).Invar
      (refinement pcall0 params crypto).Less
      (refinement pcall0 params crypto).refst
      (refinement pcall0 params crypto).refn
      (refinement pcall0 params crypto).reftr
      measureOld
      ((cVx M P Nonce).extra' crypto codec pcall0)
      ((cVx M P Nonce).node' crypto codec pcall0)
      (cVx M P Nonce).Tickp
      ((cVx M P Nonce).Qyp crypto codec pcall0)
      ((cVx M P Nonce).Fair crypto codec pcall0)
      (fun atask st tr => fairOldA (interpretPrivateCall pcall0 codec) crypto atask st tr)
      (aCond crypto codec pcall0) atask st tr qy :=
  region_ok' pcall0 params crypto codec (childCommitDelivers pcall0 crypto codec)
    (region_kept pcall0 crypto codec hsync hfr hext hq htk hloc hunc) atask st tr qy htier

end LiveRegion

end ChainRestriction
