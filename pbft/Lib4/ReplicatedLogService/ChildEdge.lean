import Lib4.ReplicatedLogService.CoreViewProof
import Lib4.LogServiceChild.Rules
import Lib4.LogServiceChild.Lower

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ReplicatedLogServiceRestriction

variable {M P1 P2 P4 Nonce : Type}

theorem deliver_split (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h src : NodeID)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (hcs : AbstractReplicatedLogService.ContextStep
      (ProofBuilder.semiInterpretStateExtra codec (interpretExtra wf) (interpretNodeP wf) st)
      ⟨tr.base, interpretTransition wf pcall0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) crypto codec
        st tr qy⟩)
    (hp : P2At wf codec st h src) :
    let cparams := ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams
    let st0 := nextState wf pcall0 cparams crypto codec st tr qy
    let cnt := frontOfP wf (posState (aState wf codec st)) h src
    AbstractReplicatedLogService.Fair wf (interpretPrivateCallP wf pcall0 codec)
        crypto (.advanceF h src) (posState (aState wf codec st))
        ⟨tr.base, interpretTransition wf pcall0 cparams crypto codec st tr qy⟩ ∨
      LagsP wf (posState (aState wf codec st0)) h src ∨
      (¬ LagsP wf (posState (aState wf codec st0)) h src ∧
        frontOfP wf (posState (aState wf codec st0)) h src = cnt ∧
        P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt h) := by
  obtain ⟨hnl, -, hcf, hr, hfr⟩ := hp
  intro cparams st0 cnt
  have hcs' := (contextStepP_iff wf codec st _).1 hcs
  have hsf := stepFacts_of wf pcall0 crypto codec aparams st tr qy
    (interpretTransition wf pcall0
      (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) crypto codec
      st tr qy) hinv hqv
  obtain ⟨hfold, hcfd⟩ := fold_facts wf pcall0 codec st hinv
  by_cases hpf : AbstractReplicatedLogService.Fair wf (interpretPrivateCallP wf pcall0 codec)
      crypto (.advanceF h src) (posState (aState wf codec st))
      ⟨tr.base, interpretTransition wf pcall0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) crypto codec
        st tr qy⟩
  · exact Or.inl hpf
  right
  simp only [AbstractReplicatedLogService.Fair, not_forall] at hpf
  obtain ⟨a, ha, hen, hnot⟩ := hpf
  obtain ⟨x, hx, rfl⟩ := (posState_honest _ h a).1 ha
  obtain ⟨⟨a0, ha0, hheld, hcase⟩, hconf, hca, hstab⟩ := hen
  have e0 : a0 = toPos x := ha0.unique ha
  subst e0
  obtain ⟨hfh, hfh', -⟩ := advance_frame wf pcall0 crypto codec aparams st tr qy h src
    (toPos x) hinv hqv hcs ha hnot
  set L := aState wf codec st with hL
  set P := posState L with hP
  set atr : AbstractReplicatedLogService.Transition (Private P1 P2 P4) Nonce :=
    ⟨tr.base, interpretTransition wf pcall0
      (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) crypto codec
      st tr qy⟩ with hatr
  set st' := nextState wf pcall0
    (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) crypto codec st tr qy
    with hst'
  set P' := posState (aState wf codec st') with hP'
  set pcP := interpretPrivateCallP wf pcall0 codec with hpcP
  have hall : ∀ i y, HonestNode P.nodes i y →
      AbstractReplicatedLogService.frontierAt wf P y.exec src =
        AbstractReplicatedLogService.frontierAt wf P (toPos x).exec src ∧
      (src, AbstractReplicatedLogService.frontierAt wf P (toPos x).exec src) ∈ y.held := by
    rcases hcase with ⟨i, y, hy, hlt⟩ | hall
    · exact absurd ⟨i, y, hy, by rw [hfh]; exact hlt⟩ hnl
    · exact hall
  by_cases hLg' : LagsP wf P' h src
  · exact Or.inl hLg'
  right
  refine ⟨hLg', hfh'.trans hfh.symm, ?_⟩
  show P2Ctx wf pcall0 _ crypto codec st tr qy src (frontOfP wf P h src) h
  rw [hfh]
  by_cases hen : LedgerLogService.DeliverEnabled (aState wf codec st) src
      (AbstractReplicatedLogService.frontierAt wf P (toPos x).exec src) h
  swap
  · exfalso
    apply hnot
    exact fair_pos_deliver wf _ pcP crypto L atr h src hfold hcfd hsf x hx
      (fun i z hz => hall i _ ((posState_honest _ i _).2 ⟨z, hz, rfl⟩))
      hconf hca hstab (fun _ _ hd => absurd hd hen)
  have hen' := hen
  obtain ⟨hca', ⟨hp0, hpw⟩, hall0, hcap, ⟨hs1, hs2⟩, hexp, hcu, hstab'⟩ :=
    deliver_facts wf codec st src _ h hen
  by_cases hmv : SrcMoves wf pcall0
      (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) crypto codec st tr
      qy src h
  ·
    exfalso
    apply hnot
    exact fair_pos_deliver wf _ pcP crypto L atr h src hfold hcfd hsf x hx
      (fun i z hz => hall i _ ((posState_honest _ i _).2 ⟨z, hz, rfl⟩))
      hconf hca hstab (deliver_moves_fair wf pcall0 _ crypto codec st tr qy src h _ hinv hqv
        hen' hmv)
  · exact ⟨⟨hinv, hqv, hstab', hs1, hs2, hexp, hcu, hall0, hcap, hp0, hpw, hca', hr, hmv,
      hcs'⟩, hcf, hfr⟩

section shapes

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
  (codec : Codec.Bytes (Message M))

theorem mAt_deliver (S : State P1 P2 P4) (src h : NodeID)
    (hs : S.stable = true) (hc : ClocksFresh S) :
    let m := (measureDeliver wf S src h).1
    (Runs wf S src h ∨ FetchReady wf S src h → m.1 = .catchingUp) ∧
      (¬ Runs wf S src h → ¬ FetchReady wf S src h → m.1 = .ordering) := by
  simp only [measureDeliver, hs, hc, not_true_eq_false, ↓reduceIte]
  refine ⟨fun hd => ?_, fun hr hf => ?_⟩
  · simp only [hd, ↓reduceIte]
  · simp only [hr, hf, or_self, ↓reduceIte]

theorem mAt_deliver_off (S : State P1 P2 P4) (src h : NodeID)
    (hn : ¬ (S.stable = true ∧ ClocksFresh S ∧ ¬ Runs wf S src h ∧ ¬ FetchReady wf S src h)) :
    let m := measureDeliver wf S src h
    m.1.1 ≠ .ordering ∧
      (m.2 = .stabilizeF ∨ m.2 = .tickF ∨ ∃ a n, m.2 = .extraF (.slotF a n)) := by
  simp only [measureDeliver]
  by_cases hs : S.stable = true
  · by_cases hc : ClocksFresh S
    · by_cases hr : Runs wf S src h
      · simp only [hs, hc, hr, not_true_eq_false, ↓reduceIte]; simp
      · by_cases hf : FetchReady wf S src h
        · simp only [hs, hc, hr, hf, not_true_eq_false, ↓reduceIte]
          simp
        · exact absurd ⟨hs, hc, hr, hf⟩ hn
    · simp only [hs, hc, not_true_eq_false, not_false_eq_true, ↓reduceIte]; simp
  · simp only [hs]; simp

theorem mAt_catch (S : State P1 P2 P4) (h src : NodeID) :
    let t := (measureCatch wf S h src).2
    t = .stabilizeF ∨ (∃ a n, t = .extraF (.slotF a n)) ∨ t = .tickF := by
  simp only [measureCatch, catchMeasure]
  split_ifs <;> simp

theorem mP_lags (S : State P1 P2 P4) (h src : NodeID)
    (hl : LagsP wf (posState (aState wf codec S)) h src) :
    measureAtP wf pcall0 codec (.advanceF h src) S =
      measureCatch wf S h src := by
  simp only [measureAtP, hl, ↓reduceIte]

theorem mP_deliver (S : State P1 P2 P4) (h src : NodeID)
    (hl : ¬ LagsP wf (posState (aState wf codec S)) h src) :
    measureAtP wf pcall0 codec (.advanceF h src) S =
      measureDeliver wf S src h := by
  simp only [measureAtP, hl, ↓reduceIte]

end shapes

section shapesP

variable (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
  (codec : Codec.Bytes (Message M))

theorem mP_p2 (s : StateJ P1 P2 P4) (h src : NodeID) (hp : P2At wf codec s h src) :
    (measureAtP wf pcJ codec (.advanceF h src) s).1.1 = .ordering := by
  obtain ⟨hl, hs, hc, hr, hf⟩ := hp
  rw [mP_deliver wf pcJ codec _ h src hl]
  exact (mAt_deliver wf s src h hs hc).2 hr hf

theorem mP_deliver_stage (s : StateJ P1 P2 P4) (h src : NodeID)
    (hl : ¬ LagsP wf (posState (aState wf codec s)) h src)
    (hs : s.stable = true) (hc : ClocksFresh s) :
    Runs wf s src h ∨ FetchReady wf s src h →
      (measureAtP wf pcJ codec (.advanceF h src) s).1.1 = .catchingUp := by
  rw [mP_deliver wf pcJ codec _ h src hl]
  exact (mAt_deliver wf s src h hs hc).1

theorem mP_off (s : StateJ P1 P2 P4) (h src : NodeID) (hp : ¬ P2At wf codec s h src) :
    (measureAtP wf pcJ codec (.advanceF h src) s).1.1 ≠ .ordering ∧
      ((measureAtP wf pcJ codec (.advanceF h src) s).2 = .stabilizeF ∨
        (measureAtP wf pcJ codec (.advanceF h src) s).2 = .tickF ∨
        ∃ a n, (measureAtP wf pcJ codec (.advanceF h src) s).2 =
          .extraF (.slotF a n)) := by
  by_cases hl : LagsP wf (posState (aState wf codec s)) h src
  · rw [mP_lags wf pcJ codec _ h src hl]
    refine ⟨mAt_catch_ne wf s h src, ?_⟩
    rcases mAt_catch wf s h src with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr e)
    · exact Or.inr (Or.inl e)
  · rw [mP_deliver wf pcJ codec _ h src hl]
    exact mAt_deliver_off wf s src h (fun hh => hp ⟨hl, hh⟩)

end shapesP

open AbstractLogServiceChild (jSt postI armU resetJ)

def resetVX (x : ExtraState P1 P2 P4) : ExtraState P1 P2 P4 :=
  AbstractLogServiceChild.fillX (AbstractLogServiceChild.keepX x)

noncomputable def reftrU (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce)
    (qy : Option Query) : AbstractReplicatedLogService.ExtraTransition (Private P1 P2 P4) :=
  let a := interpretTransition wf pcJ cparams crypto codec st tr qy
  { a with priv := (resetVX a.priv.1, a.priv.2) }

abbrev TransitionU (P1 P2 P4 Nonce : Type) := AbstractNetwork.Transition
  ReplicatedLogServiceAPI.Context Nonce (AbstractLogServiceChild.ExtraTransition P1 P2 P4)

def jTrU (tr : TransitionU P1 P2 P4 Nonce) : TransitionJ P1 P2 P4 Nonce :=
  { base := tr.base, abs := AbstractLogServiceChild.fillT tr.abs.first }

noncomputable def measureU (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (task : AbstractReplicatedLogService.Task)
    (st : AbstractLogServiceChild.State P1 P2 P4) :
    UPfx × ProofBuilder.AbstractTask AbstractLogServiceChild.Task :=
  match task with
  | .advanceF h src =>
    if P2At wf codec (jSt st) h src then
      ((.ordering, (armU st (src, h)).1), (armU st (src, h)).2)
    else
      measureAtP wf pcJ codec (.advanceF h src) (jSt st)

def InvarU (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : AbstractLogServiceChild.State P1 P2 P4) : Prop :=
  Invar wf pcJ crypto codec (jSt st) ∧ AbstractLogServiceChild.EpochsOk st

abbrev EdgeU (P1 P2 P4 M Nonce : Type) := ProofBuilder.AbstractEdge
  (AbstractLogServiceChild.ExtraState P1 P2 P4)
  (AbstractReplicatedLogService.ExtraState (Private P1 P2 P4))
  (AbstractLogServiceChild.ExtraTransition P1 P2 P4)
  (AbstractReplicatedLogService.ExtraTransition (Private P1 P2 P4))
  NodeJ AbstractReplicatedLogService.Node (Message M) ReplicatedLogServiceAPI.QueryJ
  ReplicatedLogServiceAPI.Context Nonce AbstractLogServiceChild.Task
  AbstractReplicatedLogService.Task UPfx

noncomputable def refinementU (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (_crypto : Cryptosystem Nonce) : EdgeU P1 P2 P4 M Nonce :=
  { pfx0 := (.lagging, 0),
    Less := ULess,
    refst := fun codec st => interpretExtra wf codec (jSt st),
    refn := fun codec st id n => interpretNodeP wf codec (jSt st) id n,
    reftr := fun crypto codec st tr qy => reftrU wf pcJ
      (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) crypto codec
      (jSt st) (jTrU tr) (qy),
    measure := measureU wf pcJ,
    Invar := InvarU wf pcJ }

noncomputable def proof (wf : Runtime.Message → Bool) : ProofBuilder.Edge Nonce UPfx
      (AbstractLogServiceChild.SigI M P1 P2 P4)
      (AbstractReplicatedLogService.sig
        (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters)
        (Codec.Bytes (Message M) → AbstractReplicatedLogService.PrivateCall (Private P1 P2 P4))
        (Private P1 P2 P4) (Message M)) :=
  { ref := refinementU wf,
    cspec := AbstractLogServiceChild.proofSpec wf,
    aspec := AbstractReplicatedLogService.proofSpec wf,
    apcall := fun pcJ => interpretPrivateCallP wf pcJ,
    prog := ReplicatedLogServiceImplementation.edgeJ wf,
    ImplParamsOk := fun _ => ReplicatedLogServiceImplementation.implParamsOk,
    cContextStep := AbstractLogServiceChild.contextStep wf,
    aContextStep := AbstractReplicatedLogService.contextStep }

noncomputable def rtrU (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (tr : TransitionU P1 P2 P4 Nonce)
    (qy : Option ReplicatedLogServiceAPI.QueryJ) : AbstractLogServiceChild.Transition P1 P2 P4 Nonce :=
  { base := ProofBuilder.restrictTransition (ReplicatedLogServiceImplementation.contextJ wf)
      crypto codec (AbstractLogServiceChild.spec (M := M) (P1 := P1) (P2 := P2) (P4 := P4)
        (Nonce := Nonce) wf).ctx0 qy tr.base, abs := tr.abs }

theorem jSt_next (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : AbstractLogServiceChild.State P1 P2 P4) (tr : TransitionU P1 P2 P4 Nonce)
    (qy : Option ReplicatedLogServiceAPI.QueryJ) :
    jSt (postI wf crypto codec pcJ st (rtrU wf crypto codec tr qy)) =
      resetJ (ProofBuilder.next (vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).Tickp
        ((vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).extra' crypto codec pcJ)
        ((vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).node' crypto codec pcJ)
        (jSt st) (rtrJ wf crypto codec (jTrU tr) qy)) :=
  AbstractLogServiceChild.jSt_postI wf crypto codec pcJ st _

theorem live_of_next {E T N C Nonce : Type} (tick : ProofBuilder.AbstractState E N → Prop)
    (ex : ProofBuilder.AbstractState E N → AbstractNetwork.Transition C Nonce T → E)
    (nd : ProofBuilder.AbstractState E N → AbstractNetwork.Transition C Nonce T →
      NodeID → N → N)
    (st : ProofBuilder.AbstractState E N) (tr : AbstractNetwork.Transition C Nonce T) (i : Nat)
    (h : i < (ProofBuilder.next tick ex nd st tr).nodes.length ∧
      (ProofBuilder.next tick ex nd st tr).nodes[i]!.isSome = true) :
    i < st.nodes.length ∧ st.nodes[i]!.isSome = true := by
  obtain ⟨hl, hs⟩ := h
  rw [getElem!_pos _ i hl] at hs
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hs
  have h2 : (ProofBuilder.next tick ex nd st tr).nodes[i]? = some (some n) := by
    rw [List.getElem?_eq_getElem hl, hn]
  rw [next_nodes_getElem? tick ex nd st tr i] at h2
  have h3 : ∃ m, st.nodes[i]? = some (some m) := by
    revert h2
    rcases tr.base with g | ⟨d, c, l⟩ <;> rcases st.nodes[i]? with _ | _ | m <;> simp
  obtain ⟨m, hm⟩ := h3
  have hl' : i < st.nodes.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hm
    cases hm
  refine ⟨hl', ?_⟩
  rw [List.getElem?_eq_getElem hl'] at hm
  rw [getElem!_pos _ i hl', Option.some.inj hm]
  rfl

section conds

variable (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
  (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))

noncomputable abbrev vxI (wf : Runtime.Message → Bool) :=
  AbstractLogServiceChild.spec (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf

theorem state_conditionU (hq : ProofBuilder.Params.HonestQuorum aparams)
    (st : AbstractLogServiceChild.State P1 P2 P4) :
    ProofBuilder.TransparentSemiReducedConditionsStateAt crypto codec
      (refinementU wf pcJ aparams crypto).refst (refinementU wf pcJ aparams crypto).refn
      (InvarU wf pcJ)
      (ProofBuilder.InitAt
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)
        ((vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Init pcJ
            (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)))
      (ProofBuilder.PublicInit (S := AbstractReplicatedLogService.sig
        (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters)
        (Codec.Bytes (Message M) → AbstractReplicatedLogService.PrivateCall (Private P1 P2 P4))
        (Private P1 P2 P4) (Message M)) aparams
        ((avxP (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Init
          (interpretPrivateCallP wf pcJ) aparams))
      (vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Tickp
      (avxP (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Tickp st := by
  have h := state_condition_atP wf pcJ crypto codec aparams (jSt st) hq
  refine ⟨fun hi => ?_, fun hi => h.2 ⟨hi.1.1, hi.2⟩⟩
  obtain ⟨hpat, hpub, hinit, hep⟩ := hi
  obtain ⟨h1, h2⟩ := h.1 ⟨hpat, hpub, hinit⟩
  exact ⟨⟨h1, hep⟩, h2⟩

theorem query_conditionU (st : AbstractLogServiceChild.State P1 P2 P4) (id : NodeID)
    (evt : Event) (qy : ReplicatedLogServiceAPI.QueryJ) :
    ProofBuilder.TransparentSemiReducedConditionsQueryAt crypto codec
      (InvarU wf pcJ) ((vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Qyp
        crypto codec pcJ)
      ((avxP (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Qyp crypto codec
        (interpretPrivateCallP wf pcJ))
      (refinementU wf pcJ aparams crypto).refst (refinementU wf pcJ aparams crypto).refn
      (ReplicatedLogServiceImplementation.interfaceJ wf) st id evt qy := by
  rintro ⟨⟨hinv, -⟩, hq⟩
  exact query_condition_atP wf pcJ crypto codec aparams (jSt st) id evt qy ⟨hinv, hq⟩

theorem transition_conditionU (st : AbstractLogServiceChild.State P1 P2 P4)
    (tr : TransitionU P1 P2 P4 Nonce)
    (qy : Option ReplicatedLogServiceAPI.QueryJ) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionAt
      crypto codec (vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).ctx0
      (ReplicatedLogServiceImplementation.contextJ wf) (InvarU wf pcJ)
      (refinementU wf pcJ aparams crypto).refst (refinementU wf pcJ aparams crypto).refn
      (refinementU wf pcJ aparams crypto).reftr
      ((vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).extra' crypto codec pcJ)
      ((avxP (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).extra' crypto codec
        (interpretPrivateCallP wf pcJ))
      ((vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).node' crypto codec pcJ)
      (vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Tickp
      ((vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Qyp crypto codec pcJ)
      (fun ast atr => AbstractReplicatedLogService.ContextStep ast atr)
      st tr qy := by
  rintro ⟨⟨hinv, hok⟩, hqv, hcs⟩
  have hold := transition_condition_atP wf pcJ crypto codec aparams (jSt st) (jTrU tr) qy
    ⟨hinv, hqv, hcs⟩
  have hJ := jSt_next wf pcJ crypto codec st tr qy
  dsimp only at hold
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show Invar wf pcJ crypto codec (jSt (postI wf crypto codec pcJ st (rtrU wf crypto codec tr qy)))
    rw [hJ]; exact AbstractLogServiceChild.invarJ_reset wf pcJ crypto codec _ hold.1
  ·
    show AbstractLogServiceChild.EpochsOk (postI wf crypto codec pcJ st (rtrU wf crypto codec tr qy))
    rintro ⟨i, hi⟩ e
    have hge := (AbstractLogServiceChild.postI_good wf crypto codec pcJ st
      (rtrU wf crypto codec tr qy)).2
    have hi' := live_of_next _ _ _ st _ i hi
    obtain ⟨e', he', hm⟩ := hok ⟨i, hi'⟩ e
    exact ⟨e', he', by rw [hge]; exact hm⟩
  · show interpretExtra wf codec
      (jSt (postI wf crypto codec pcJ st (rtrU wf crypto codec tr qy))) = _
    rw [hJ]
    exact congrArg (fun E : AbstractReplicatedLogService.ExtraState (Private P1 P2 P4) =>
      { E with priv := (resetVX E.priv.1, E.priv.2) }) hold.2

theorem node_conditionU (st : AbstractLogServiceChild.State P1 P2 P4)
    (tr : TransitionU P1 P2 P4 Nonce)
    (qy : Option ReplicatedLogServiceAPI.QueryJ) (id : NodeID) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt
      crypto codec (vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).ctx0
      (ReplicatedLogServiceImplementation.contextJ wf) (InvarU wf pcJ)
      (refinementU wf pcJ aparams crypto).refst (refinementU wf pcJ aparams crypto).refn
      (refinementU wf pcJ aparams crypto).reftr
      ((vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).extra' crypto codec pcJ)
      ((avxP (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).extra' crypto codec
        (interpretPrivateCallP wf pcJ))
      ((vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).node' crypto codec pcJ)
      ((avxP (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).node' crypto codec
        (interpretPrivateCallP wf pcJ))
      (vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Tickp
      ((vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Qyp crypto codec pcJ)
      (fun ast atr => AbstractReplicatedLogService.ContextStep ast atr)
      st tr qy id := by
  intro hh
  have hold := transition_node_condition_atP wf pcJ crypto codec aparams (jSt st) (jTrU tr) qy id
    ⟨hh.1.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2⟩
  have hJ := jSt_next wf pcJ crypto codec st tr qy
  dsimp only at hold
  obtain ⟨b, a⟩ := tr
  cases b with
  | global g =>
    show interpretNodeP wf codec
      (jSt (postI wf crypto codec pcJ st (rtrU wf crypto codec ⟨.global g, a⟩ qy))) id _ = _
    rw [hJ]; exact hold
  | local_ d c l =>
    show interpretNodeP wf codec
      (jSt (postI wf crypto codec pcJ st (rtrU wf crypto codec ⟨.local_ d c l, a⟩ qy))) id _ = _
    rw [hJ]; exact hold

theorem context_conditionU (st : AbstractLogServiceChild.State P1 P2 P4)
    (tr : TransitionU P1 P2 P4 Nonce)
    (qy : Option ReplicatedLogServiceAPI.QueryJ) :
    ProofBuilder.TransparentSemiReducedConditionsContextAt
      crypto codec (vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).ctx0
      (ReplicatedLogServiceImplementation.contextJ wf) (InvarU wf pcJ)
      (refinementU wf pcJ aparams crypto).refst (refinementU wf pcJ aparams crypto).refn
      (refinementU wf pcJ aparams crypto).reftr
      ((vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Qyp crypto codec pcJ)
      (ProofBuilder.ContextStepAt
        (AbstractLogServiceChild.contextStep (M := M) (P1 := P1) (P2 := P2) (P4 := P4)
          (Nonce := Nonce) wf) crypto codec pcJ)
      (ProofBuilder.ContextStepAt
        (AbstractReplicatedLogService.contextStep (Private := Private P1 P2 P4) (Nonce := Nonce)
          (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters) (Message := Message M))
        crypto codec (interpretPrivateCallP wf pcJ))
      st tr qy := by
  rintro ⟨-, hqv, hcs⟩
  have hcs' : AbstractReplicatedLogService.ContextStep (aState wf codec (jSt st))
      { base := tr.base, abs := (refinementU wf pcJ aparams crypto).reftr crypto codec st tr qy } := by
    have this : AbstractReplicatedLogService.ContextStep
        (ProofBuilder.semiInterpretStateExtra codec (fun codec st => interpretExtra wf codec st)
          (fun codec st id n => interpretNodeP wf codec st id n) (jSt st))
        { base := tr.base,
          abs := (refinementU wf pcJ aparams crypto).reftr crypto codec st tr qy } := hcs
    exact (contextStepP_iff wf codec (jSt st) _).1 this
  obtain ⟨b, a⟩ := tr
  cases b with
  | global g => trivial
  | local_ dest lsctx l =>
    intro hl
    obtain ⟨q0, rfl⟩ := Option.isSome_iff_exists.1 (hqv.1.1 hl)
    have hq := hqv.2 q0 rfl
    obtain ⟨n, hn⟩ : ∃ n, (jSt st).nodes[dest]? = some (some n) := by
      obtain ⟨hlt, hs⟩ := hl
      rw [getElem!_pos _ dest hlt] at hs
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hs
      exact ⟨n, by show st.nodes[dest]? = _; rw [List.getElem?_eq_getElem hlt]; exact congrArg some hn⟩
    have hhon : ∃ node, HonestNode (aState wf codec (jSt st)).nodes dest node :=
      ⟨_, (aState_honest wf codec _ dest _).2 ⟨n, hn, rfl⟩⟩
    obtain ⟨hok, hmsg⟩ := hcs' hhon
    have e := AbstractLogServiceChild.event_ctx crypto dest lsctx
      (ReplicatedLogServiceImplementation.contextJ wf codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest lsctx l)) q0 lsctx) l
    refine ⟨lsctx, q0, ?_, hok, hmsg, ?_⟩
    · show (AbstractLogServiceChild.J M P1 P2 P4 Nonce).Qyp crypto codec pcJ (jSt st) dest
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest
          (ReplicatedLogServiceImplementation.contextJ wf codec
            (EnumeratedNetwork.transitionEvent crypto (.local_ dest lsctx l)) q0 lsctx) l)) q0
      rw [← e]
      exact hq
    · show ReplicatedLogServiceImplementation.contextJ wf codec
          (EnumeratedNetwork.transitionEvent crypto (.local_ dest lsctx l)) q0 lsctx =
        ReplicatedLogServiceImplementation.contextJ wf codec
          (EnumeratedNetwork.transitionEvent crypto (.local_ dest
            (ReplicatedLogServiceImplementation.contextJ wf codec
              (EnumeratedNetwork.transitionEvent crypto (.local_ dest lsctx l)) q0 lsctx) l)) q0 lsctx
      rw [← e]

end conds

theorem measureU_p2 (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : AbstractLogServiceChild.State P1 P2 P4)
    (h src : NodeID) (hp : P2At wf codec (jSt st) h src) :
    measureU wf pcJ codec (.advanceF h src) st =
      ((.ordering, (armU st (src, h)).1), (armU st (src, h)).2) := by
  simp only [measureU, ite_eq_left hp]

theorem measureU_off (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : AbstractLogServiceChild.State P1 P2 P4)
    (h src : NodeID) (hp : ¬ P2At wf codec (jSt st) h src) :
    measureU wf pcJ codec (.advanceF h src) st =
      measureAtP wf pcJ codec (.advanceF h src) (jSt st) := by
  simp only [measureU, ite_eq_right hp]

theorem mU_deliver (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : AbstractLogServiceChild.State P1 P2 P4)
    (h src : NodeID)
    (hl : ¬ LagsP wf (posState (aState wf codec (jSt st))) h src)
    (hs : (jSt st).stable = true) (hc : ClocksFresh (jSt st)) :
    let m := (measureU wf pcJ codec (.advanceF h src) st).1
    Runs wf (jSt st) src h ∨ FetchReady wf (jSt st) src h → m.1 = .catchingUp := by
  by_cases hp : P2At wf codec (jSt st) h src
  · rw [measureU_p2 wf pcJ codec st h src hp]
    intro _ hd
    rcases hd with hr | hf
    · exact absurd hr hp.2.2.2.1
    · exact absurd hf hp.2.2.2.2
  · rw [measureU_off wf pcJ codec st h src hp]
    exact mP_deliver_stage wf pcJ codec (jSt st) h src hl hs hc

theorem less_into_p2 (A A' : UPfx) (x' : Nat)
    (h1 : A'.1 = .ordering) (hA : A.1 ≠ .ordering) (hlt : ULess A' A) :
    ULess (.ordering, x') A := by
  have hle := rank_le_of_uLess hlt
  rw [h1] at hle
  refine uLess_rank ?_
  show Stage.ordering.rank < A.1.rank
  rcases Nat.lt_or_eq_of_le hle with h | h
  · exact h
  · exact absurd (Stage.rank_inj _ _ h).symm hA

section task

variable (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
  (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))

theorem upper_task_intro (atask : AbstractReplicatedLogService.Task)
    (st : AbstractLogServiceChild.State P1 P2 P4) (tr : TransitionU P1 P2 P4 Nonce)
    (qy : Option ReplicatedLogServiceAPI.QueryJ)
    (hh : InvarU wf pcJ crypto codec st →
      ProofBuilder.QueryValidity crypto codec
        ((vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Qyp crypto codec pcJ)
        st tr.base qy →
      AbstractReplicatedLogService.ContextStep
        (ProofBuilder.semiInterpretStateExtra codec (fun codec st => interpretExtra wf codec st)
          (fun codec st id n => interpretNodeP wf codec st id n) (jSt st))
        { base := tr.base, abs := (refinementU wf pcJ aparams crypto).reftr crypto codec st tr qy } →
      (avxP (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Fair crypto codec
          (interpretPrivateCallP wf pcJ) atask
          (ProofBuilder.semiInterpretStateExtra codec
            (fun codec st => interpretExtra wf codec st)
            (fun codec st id n => interpretNodeP wf codec st id n) (jSt st))
          { base := tr.base, abs := (refinementU wf pcJ aparams crypto).reftr crypto codec st tr qy } ∨
      ULess
        (measureU wf pcJ codec atask (postI wf crypto codec pcJ st (rtrU wf crypto codec tr qy))).1
        (measureU wf pcJ codec atask st).1 ∨
      (¬ ProofBuilder.Fair (vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Tickp
          ((vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Fair crypto codec pcJ)
          (measureU wf pcJ codec atask st).2 st (rtrU wf crypto codec tr qy) ∧
        (measureU wf pcJ codec atask st).1 =
          (measureU wf pcJ codec atask (postI wf crypto codec pcJ st (rtrU wf crypto codec tr qy))).1 ∧
        (measureU wf pcJ codec atask st).2 =
          (measureU wf pcJ codec atask (postI wf crypto codec pcJ st (rtrU wf crypto codec tr qy))).2)) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt
      crypto codec (vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).ctx0
      (ReplicatedLogServiceImplementation.contextJ wf) (InvarU wf pcJ)
      (ULess)
      (refinementU wf pcJ aparams crypto).refst (refinementU wf pcJ aparams crypto).refn
      (refinementU wf pcJ aparams crypto).reftr (measureU wf pcJ)
      ((vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).extra' crypto codec pcJ)
      ((vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).node' crypto codec pcJ)
      (vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Tickp
      ((vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Qyp crypto codec pcJ)
      ((vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Fair crypto codec pcJ)
      ((avxP (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Fair crypto codec
        (interpretPrivateCallP wf pcJ))
      (fun ast atr => AbstractReplicatedLogService.ContextStep ast atr)
      atask st tr qy := by
  rintro ⟨hinv, hqv, hcs⟩
  have h' := hh hinv hqv hcs
  dsimp only
  exact h'

theorem task_conditionU (atask : AbstractReplicatedLogService.Task)
    (st : AbstractLogServiceChild.State P1 P2 P4) (tr : TransitionU P1 P2 P4 Nonce)
    (qy : Option ReplicatedLogServiceAPI.QueryJ) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt
      crypto codec (vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).ctx0
      (ReplicatedLogServiceImplementation.contextJ wf) (InvarU wf pcJ)
      (ULess)
      (refinementU wf pcJ aparams crypto).refst (refinementU wf pcJ aparams crypto).refn
      (refinementU wf pcJ aparams crypto).reftr (measureU wf pcJ)
      ((vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).extra' crypto codec pcJ)
      ((vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).node' crypto codec pcJ)
      (vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Tickp
      ((vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Qyp crypto codec pcJ)
      ((vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Fair crypto codec pcJ)
      ((avxP (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Fair crypto codec
        (interpretPrivateCallP wf pcJ))
      (fun ast atr => AbstractReplicatedLogService.ContextStep ast atr)
      atask st tr qy := by
  apply upper_task_intro
  rintro ⟨hinvJ, hok⟩ hqv hcs
  cases atask with
  | advanceF h src =>
  have hJ := jSt_next wf pcJ crypto codec st tr qy
  set st'' := postI wf crypto codec pcJ st (rtrU wf crypto codec tr qy) with hst''
  by_cases hp : P2At wf codec (jSt st) h src
  ·
    rw [measureU_p2 wf pcJ codec st h src hp]
    have hcs0 : AbstractReplicatedLogService.ContextStep
        (ProofBuilder.semiInterpretStateExtra codec (interpretExtra wf) (interpretNodeP wf)
          (jSt st))
        ⟨(jTrU tr).base, interpretTransition wf pcJ
          (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) crypto codec
          (jSt st) (jTrU tr) (qy)⟩ := by
      exact hcs
    have hqvV := hqv
    have hsv' : (jSt st'') = resetJ (nextState wf pcJ
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) crypto codec
        (jSt st) (jTrU tr) (qy)) := by
      rw [hJ]; rfl
    have hstab' : (jSt st'').stable = true := by
      rw [hsv']; exact (step_frame wf pcJ _ crypto codec (jSt st) (jTrU tr)
        (qy)).1 hp.2.1
    rcases deliver_split wf pcJ crypto codec aparams (jSt st) (jTrU tr)
        (qy) h src hinvJ hqvV hcs0 hp with hf | hlag | ⟨hnl', hfr', hp2⟩
    · left
      rw [aStateP_eq]
      exact hf
    ·
      right; left
      have hlag : LagsP wf (posState (aState wf codec (jSt st''))) h src := by
        rw [hsv']; exact hlag
      rw [measureU_off wf pcJ codec st'' h src (fun hh => hh.1 hlag)]
      refine uLess_rank ?_
      show (measureAtP wf pcJ codec (.advanceF h src) (jSt st'')).1.1.rank < Stage.ordering.rank
      rw [mP_lags wf pcJ codec _ h src hlag, mAt_catch_stage wf _ h src hstab']
      decide
    · right
      have hcf' : ClocksFresh (jSt st'') := by
        rw [hsv']; exact clocksFresh_kept wf pcJ _ crypto codec (jSt st) (jTrU tr)
          (qy) hp.2.1 (Or.inl hp.2.2.1) (Or.inl hp.2.2.1)
      have hnl'' : ¬ LagsP wf (posState (aState wf codec (jSt st''))) h src := by
        rw [hsv']; exact hnl'
      have m4 := mU_deliver wf pcJ codec st'' h src hnl'' hstab' hcf'
      have hp2' := hp2
      obtain ⟨⟨-, -, hstab, hs1, hs2, -, hcu, hall0, hcap, hp0, hpw, hca, hr, hmv, -⟩, hcf,
        hfr⟩ := hp2'
      have hgc : AbstractLogServiceChild.GoodCtx wf (jSt st) (src, h) :=
        ⟨hstab, hcf, hs1, hs2, hcu, hall0, hcap, hp0, hpw, hca, hr, hfr⟩
      obtain ⟨-, -, -, -, -, -, -, -, -, hmax, -⟩ :=
        p2_pre wf pcJ _ crypto codec (jSt st) (jTrU tr) (qy)
          src _ h hp2
      have hns := no_skip wf pcJ
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) crypto codec
        (jSt st) (jTrU tr) (qy) hinvJ hqvV
      have hmono : AbstractLogServiceChild.epochOf (jSt st'') ≥
          AbstractLogServiceChild.epochOf (jSt st) := by
        unfold AbstractLogServiceChild.epochOf; rw [hsv', AbstractLogServiceChild.maxEpoch_reset]; exact hmax
      have hskip : AbstractLogServiceChild.epochOf (jSt st'') ≤
          AbstractLogServiceChild.epochOf (jSt st) + 1 := by
        unfold AbstractLogServiceChild.epochOf; rw [hsv', AbstractLogServiceChild.maxEpoch_reset]; exact hns
      have hup := AbstractLogServiceChild.upper_p2 wf crypto codec pcJ st
        (rtrU wf crypto codec tr qy) (src, h) hgc hok hmono hskip
      dsimp only at hup
      by_cases hD : AbstractLogServiceChild.Decided wf (jSt st'') (src, h)
      ·
        left
        refine uLess_rank ?_
        show (measureU wf pcJ codec (.advanceF h src) st'').1.1.rank < Stage.ordering.rank
        rw [m4 hD]; decide
      · have hp'' : P2At wf codec (jSt st'') h src :=
          ⟨hnl'', hstab', hcf', fun hh => hD (Or.inl hh), fun hh => hD (Or.inr hh)⟩
        rw [measureU_p2 wf pcJ codec st'' h src hp'']
        rcases hup with hD' | hM | hx | ⟨hnf, harm⟩
        · exact absurd hD' hD
        · exfalso
          apply hmv
          unfold AbstractLogServiceChild.Moves at hM
          rw [hsv'] at hM
          exact hM
        · left
          have hx' : (armU st'' (src, h)).1 < (armU st (src, h)).1 := hx
          exact uLess_pair _ _ _ hx'
        · right
          exact ⟨hnf, by rw [harm], by rw [harm]⟩
  ·
    rw [measureU_off wf pcJ codec st h src hp]
    have hold := transition_task_condition_atP wf pcJ crypto codec aparams (.advanceF h src)
      (jSt st) (jTrU tr) qy hp ⟨hinvJ, hqv, hcs⟩
    dsimp only at hold
    have hsv' : (jSt st'') = resetJ (nextState wf pcJ
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) crypto codec
        (jSt st) (jTrU tr) (qy)) := by
      rw [hJ]; rfl
    generalize hY : nextState wf pcJ
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) crypto codec
        (jSt st) (jTrU tr) qy = Y at hsv' hold
    obtain ⟨hne, htask⟩ := mP_off wf pcJ codec (jSt st) h src hp
    rcases hold with hf | hlt | ⟨hnf, he1, he2⟩
    · exact Or.inl hf
    · right; left
      by_cases hp' : P2At wf codec (jSt st'') h src
      · rw [measureU_p2 wf pcJ codec st'' h src hp']
        have hpY : P2At wf codec Y h src := by rw [hsv'] at hp'; exact hp'
        exact less_into_p2 _ _ (armU st'' (src, h)).1 (mP_p2 wf pcJ codec Y h src hpY) hne hlt
      · have hpY : ¬ P2At wf codec Y h src := by rw [hsv'] at hp'; exact hp'
        rw [measureU_off wf pcJ codec st'' h src hp', hsv',
          AbstractLogServiceChild.measureAtP_reset wf pcJ codec Y h src hpY]
        exact hlt
    · right; right
      have hpY : ¬ P2At wf codec Y h src := by
        intro hp'
        have m1 := mP_p2 wf pcJ codec Y h src hp'
        rw [← he1] at m1
        exact hne m1
      have hp' : ¬ P2At wf codec (jSt st'') h src := by rw [hsv']; exact hpY
      rw [measureU_off wf pcJ codec st'' h src hp', hsv',
        AbstractLogServiceChild.measureAtP_reset wf pcJ codec Y h src hpY]
      refine ⟨?_, by rw [he1], by rw [he2]⟩
      rcases htask with e | e | ⟨a, c, e⟩
      · rw [e] at hnf ⊢
        exact fun hF => hnf (fair_other wf pcJ _ crypto codec (jSt st) (jTrU tr) qy _ hF)
      · rw [e] at hnf ⊢
        exact fun hF => hnf (fair_other wf pcJ _ crypto codec (jSt st) (jTrU tr) qy _ hF)
      ·
        rw [e] at hnf ⊢
        intro hF
        apply hnf
        simp only [FairU, AbstractLogServiceChild.FairSlotI]
        intro hen
        have h' : c < (jSt st'').nodes[a]!.get!.first.second.first.ledger.exec := hF hen
        rw [hsv'] at h'
        rw [hY]
        exact h'

end task

theorem traversalU (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (hq : ProofBuilder.Params.HonestQuorum aparams) :
    ProofBuilder.TransparentSemiReducedConditions crypto codec
      (refinementU wf pcJ aparams crypto)
      (ReplicatedLogServiceImplementation.contextJ wf)
      (ReplicatedLogServiceImplementation.interfaceJ wf)
      (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)
      aparams (vxI (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf) pcJ
      (aVxP (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf)
      (interpretPrivateCallP wf pcJ)
      (AbstractLogServiceChild.contextStep wf) AbstractReplicatedLogService.contextStep := by
  obtain ⟨hrel, hqcc, hqep, hcep, -⟩ :=
    side_conditions (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf pcJ
      crypto codec aparams
  refine ⟨uLess_wf, hrel, ?_, ?_, ?_,
    ProofBuilder.queryValidCompatible_eq _, fun st => state_conditionU wf pcJ crypto codec aparams hq st,
    fun st id evt qy => query_conditionU wf pcJ crypto codec aparams st id evt qy,
    fun st tr qy => transition_conditionU wf pcJ crypto codec aparams st tr qy,
    fun st tr qy id => node_conditionU wf pcJ crypto codec aparams st tr qy id,
    fun atask st tr qy => task_conditionU wf pcJ crypto codec aparams atask st tr qy,
    fun st tr qy => context_conditionU wf pcJ crypto codec aparams st tr qy⟩
  · exact hqcc
  · exact hqep
  · exact hcep

theorem proof_ok [DecidableEq (Message M)] (wf : Runtime.Message → Bool) :
    ProofBuilder.EdgeOk (proof (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf) := by
  intro pcall crypto addr codec params hI
  exact ⟨fun h => param_refinementJ params h hI,
    traversalU wf pcall crypto codec params hI.2.1⟩

theorem proof_from [DecidableEq (Message M)] (wf : Runtime.Message → Bool) :
    ProofBuilderImplementation.EdgeFrom
      (fun dir p => ProofBuilder.Params.UI dir p ∧
        ProofBuilder.Params.Agree ReplicatedLogServiceAPI.Parameters.priv p)
      (fun dir p => ProofBuilder.TreeFrom2ParamsOk
        (ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.UI dir)
          (ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.UI dir)
            (ProofBuilder.Params.UI dir)))
        (ProofBuilder.Params.UI dir) p ∧ AbstractLogServiceChild.ImplParamsOkL p)
      (proof (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf) :=
  ⟨proof_ok wf, fun _ _ h =>
    ReplicatedLogServiceImplementation.implParamsOk_of_ui h.1 h.2,
    fun _ _ h => ⟨ReplicatedLogServiceImplementation.ppJ_ui h.1,
      ⟨_, rfl, (ReplicatedLogServiceImplementation.implParamsOk_of_ui h.1 h.2).2.1⟩⟩⟩

end ReplicatedLogServiceRestriction
