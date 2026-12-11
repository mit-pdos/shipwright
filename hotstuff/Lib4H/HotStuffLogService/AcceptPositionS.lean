import Lib4H.HotStuffLogService.Assemble
import Lib4.ReplicatedLogService.AcceptPosition

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical
open ReplicatedLogServiceRestriction (toPos posState NodeFold posState_honest
  contextStep_pos frontOfP LagsP nextLog_extends cntsAt_extend cntsAt_mono
  nextNode_exec next_nodes_getElem?)

namespace HotStuffLogServiceRestriction

variable {M CS P1 P2 Nonce : Type}

def interpretNodeP (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (id : NodeID) (node : Node) : AbstractReplicatedLogService.Node :=
  toPos (interpretNode codec st id node)

def privState (priv : Private P1 P2) : State P1 P2 :=
  { stable := false, delay := 0, time := 0, extra := priv.1, nodes := priv.2 }

noncomputable def aState (pcall0 : PrePrivateCall M CS CL P1 P2)
    (params : List (Option ImplParameters))
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2) :
    HSLedgerLogService.State (Private P1 P2) :=
  ProofBuilder.semiInterpretStateExtra codec (interpretExtra pcall0 params)
    interpretNode st

noncomputable def interpretPrivateCallP (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (codec : Codec.Bytes (Message M CS CL)) :
    AbstractReplicatedLogService.PrivateCall (Private P1 P2) :=
  { advance := fun priv id evt chk =>
      match priv.2[id]? with
      | some (some n) =>
        advanceOfL wf (interpretPrivateCall wf pcall0 codec)
          (aState pcall0 [] codec (privState priv)) id evt chk
          (interpretNode codec (privState priv) id n)
      | _ => none }

noncomputable def aVxP (wf : Runtime.Message → Bool) :
    AbstractReplicatedLogService.Vertex
      (Codec.Bytes (Message M CS CL) →
        AbstractReplicatedLogService.PrivateCall (Private P1 P2))
      ReplicatedLogServiceImplementation.PrivateParameters (Private P1 P2)
      (Message M CS CL) Nonce :=
  AbstractReplicatedLogService.spec wf

theorem aState_honest (pcall0 : PrePrivateCall M CS CL P1 P2)
    (params : List (Option ImplParameters))
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2) (i : NodeID)
    (a : HSLedgerLogService.Node) :
    HonestNode (aState pcall0 params codec st).nodes i a ↔
      ∃ n, HonestNode st.nodes i n ∧ interpretNode codec st i n = a := by
  constructor
  · intro h
    obtain ⟨n, hn, rfl⟩ := honest_semiInterpret h
    exact ⟨n, hn, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact honest_semiInterpret_of hn

theorem semiInterpretNodes_map {E1 N1 N2 N3 Msg : Type}
    (refn : Codec.Bytes Msg → ProofBuilder.AbstractState E1 N1 → NodeID →
      N1 → N2) (f : N2 → N3) (codec : Codec.Bytes Msg)
    (st : ProofBuilder.AbstractState E1 N1) :
    ProofBuilder.semiInterpretNodes (fun c s i n => f (refn c s i n)) codec st =
      (ProofBuilder.semiInterpretNodes refn codec st).map (Option.map f) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  unfold ProofBuilder.semiInterpretNodes
  by_cases hi : i < st.nodes.length
  · rw [List.getElem?_eq_getElem (by simpa using hi),
      List.getElem?_eq_getElem (by simpa using hi), Dafny.Seq.getElem_gen,
      Dafny.Seq.getElem_gen]
    simp only [Option.map_some]
    cases st.nodes[i] <;> rfl
  · rw [List.getElem?_eq_none (by simpa using hi),
      List.getElem?_eq_none (by simpa using hi)]
    rfl

theorem aStateP_eq (pcall0 : PrePrivateCall M CS CL P1 P2)
    (params : List (Option ImplParameters))
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2) :
    ProofBuilder.semiInterpretStateExtra codec (interpretExtra pcall0 params)
        interpretNodeP st =
      posState (aState pcall0 params codec st) := by
  unfold posState aState ProofBuilder.semiInterpretStateExtra
  simp only
  congr 1
  exact semiInterpretNodes_map (interpretNode (M := M) (CS := CS)) toPos codec
    st

theorem advance_at (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (params : List (Option ImplParameters))
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2) (id : NodeID)
    (n : Node) (hn : st.nodes[id]? = some (some n)) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) :
    (interpretPrivateCallP wf pcall0 codec).advance
        (aState pcall0 params codec st).extra.priv id evt chk =
      advanceOfL wf (interpretPrivateCall wf pcall0 codec)
        (aState pcall0 params codec st) id evt chk
        (interpretNode codec st id n) := by
  show (match st.nodes[id]? with
    | some (some n) => _
    | _ => none) = _
  rw [hn]
  rfl

theorem stepFacts_of (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL))
    (params : List (Option ImplParameters)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (ab : AExtraTransition P1 P2)
    (hL : InvarL wf pcall0 crypto codec st)
    (hqv : LogFacts.QV pcall0 crypto codec st tr qy) :
    StepFacts wf (interpretPrivateCall wf pcall0 codec)
      (interpretPrivateCallP wf pcall0 codec) crypto
      (aState pcall0 params codec st) ⟨tr.base, ab⟩ := by
  rcases hb : tr.base with _ | ⟨dest, ctx, l⟩
  · simp only [StepFacts]
  simp only [StepFacts]
  intro a ha
  obtain ⟨n, hn, rfl⟩ := (aState_honest pcall0 params codec st dest a).1 ha
  obtain ⟨q, l', -, -, -, -, -, hcl, -⟩ :=
    NodeCond.step_at wf pcall0 crypto codec st tr qy hqv hb hn
  have hAC := hcl.2.2.2.2.2.2.2.1
  refine ⟨⟨hL.2.2 dest n hn, fun k hk => hAC.1 k ?_⟩,
    advance_at wf pcall0 params codec st dest n hn _ _⟩
  simpa [interpretNode, Dafny.Map.mem_keys] using hk

theorem contextStepP_iff (pcall0 : PrePrivateCall M CS CL P1 P2)
    (params : List (Option ImplParameters))
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (atr : AbstractReplicatedLogService.Transition (Private P1 P2) Nonce) :
    AbstractReplicatedLogService.ContextStep
        (ProofBuilder.semiInterpretStateExtra codec
          (interpretExtra pcall0 params) interpretNodeP st) atr ↔
      AbstractReplicatedLogService.ContextStep
        (aState pcall0 params codec st) atr := by
  rw [aStateP_eq]
  exact contextStep_pos _ _

theorem aState_getElem? (pcall0 : PrePrivateCall M CS CL P1 P2)
    (params : List (Option ImplParameters))
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2) (i : Nat) :
    (aState pcall0 params codec st).nodes[i]? =
      (st.nodes[i]?).map (Option.map (interpretNode codec st i)) := by
  unfold aState ProofBuilder.semiInterpretStateExtra
    ProofBuilder.semiInterpretNodes
  by_cases hi : i < st.nodes.length
  · rw [List.getElem?_eq_getElem (by simpa using hi),
      List.getElem?_eq_getElem hi, Dafny.Seq.getElem_gen]
    simp only [Option.map_some]
    cases st.nodes[i] <;> rfl
  · rw [List.getElem?_eq_none (by simpa using hi),
      List.getElem?_eq_none (by omega)]
    rfl

theorem posState_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL))
    (params : List (Option ImplParameters)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hL : InvarL wf pcall0 crypto codec st)
    (hqv : LogFacts.QV pcall0 crypto codec st tr qy)
    (hcs : AbstractReplicatedLogService.ContextStep
      (posState (aState pcall0 params codec st))
      ⟨tr.base, interpretTransition wf pcall0 crypto codec st tr qy⟩) :
    let atr : AbstractReplicatedLogService.Transition (Private P1 P2) Nonce :=
      ⟨tr.base, interpretTransition wf pcall0 crypto codec st tr qy⟩
    let P := posState (aState pcall0 params codec st)
    let P' := posState (aState pcall0 params codec
      (nextState wf pcall0 crypto codec st tr qy))
    (∀ i y', HonestNode P'.nodes i y' ↔ ∃ y, HonestNode P.nodes i y ∧
      y' = AbstractReplicatedLogService.nextNode wf
        (interpretPrivateCallP wf pcall0 codec) crypto P atr i y) ∧
    P'.extra.log = AbstractReplicatedLogService.nextLog P atr ∧
    P'.extra.params = P.extra.params := by
  intro atr P P'
  have hcs' : AbstractReplicatedLogService.ContextStep
      (aState pcall0 params codec st) atr := (contextStep_pos _ _).1 hcs
  have hsf := stepFacts_of wf pcall0 crypto codec params st tr qy atr.abs hL
    hqv
  have hext : P'.extra = AbstractReplicatedLogService.nextBase wf
      (interpretPrivateCallP wf pcall0 codec) crypto P atr := by
    rw [nextBase_pos wf _ _ crypto _ _ hsf]
    exact (transition_condition wf pcall0 crypto codec params st tr qy
      ⟨hL, hqv, hcs'⟩).2
  refine ⟨?_,
    (congrArg AbstractReplicatedLogService.ExtraState.log hext).trans rfl,
    (congrArg AbstractReplicatedLogService.ExtraState.params hext).trans rfl⟩
  have hnodes : ∀ (Q : State P1 P2) i,
      (posState (aState pcall0 params codec Q)).nodes[i]? =
        (Q.nodes[i]?).map (Option.map (interpretNodeP codec Q i)) := by
    intro Q i
    show ((aState pcall0 params codec Q).nodes.map (Option.map toPos))[i]? = _
    rw [List.getElem?_map, aState_getElem?]
    rcases Q.nodes[i]? with _ | _ | n <;> rfl
  intro i y'
  show P'.nodes[i]? = some (some y') ↔ ∃ y, P.nodes[i]? = some (some y) ∧ _
  rw [hnodes _ i, hnodes st i]
  rw [show (nextState wf pcall0 crypto codec st tr qy).nodes[i]? = _ from
    next_nodes_getElem? _ _ _ st _ i]
  rcases hn : st.nodes[i]? with _ | _ | n
  · rcases tr with ⟨g | ⟨d, c, l⟩, abs⟩ <;>
      simp [rTr, ProofBuilder.restrictTransition]
  · rcases tr with ⟨g | ⟨d, c, l⟩, abs⟩ <;>
      simp [rTr, ProofBuilder.restrictTransition]
  have hg : i < st.nodes.length ∧ st.nodes[i]!.isSome = true := by
    have := honestNode_iff_get!.1 (show HonestNode st.nodes i n from hn)
    exact ⟨this.1, this.2.1⟩
  have hget : st.nodes[i]!.get hg.2 = n := by
    have hsn : st.nodes[i]! = some n := by
      rw [getElem!_pos st.nodes i hg.1]
      rw [List.getElem?_eq_getElem hg.1] at hn
      exact Option.some.inj hn
    exact (Option.eq_some_iff_get_eq.1 hsn).2
  have h := NodeCond.node_condition wf pcall0 crypto codec params
    (fun c k s => InvarL wf pcall0 c k s) (fun _ h => h.1.1) st tr qy i
    ⟨hL, hqv, hg.1, hg.2, hcs'⟩
  have hP := nextNode_pos wf _ (interpretPrivateCallP wf pcall0 codec) crypto
    _ atr i _ ((aState_honest pcall0 params codec st i _).2 ⟨n, hn, rfl⟩) hsf
  simp only [hget] at h
  rcases tr with ⟨g | ⟨d, c, l⟩, abs⟩
  · have hb : (rTr wf crypto codec ⟨.global g, abs⟩ qy).base = .global g :=
      rfl
    simp only [hb, Option.map_some, Option.some.injEq, exists_eq_left']
    have e : interpretNodeP codec (nextState wf pcall0 crypto codec st
        ⟨.global g, abs⟩ qy) i n =
        AbstractReplicatedLogService.nextNode wf
          (interpretPrivateCallP wf pcall0 codec) crypto P atr i
          (interpretNodeP codec st i n) :=
      (congrArg toPos h).trans hP
    rw [e]
    exact ⟨fun e' => e'.symm, fun e' => e'.symm⟩
  · obtain ⟨c', hb⟩ : ∃ c', (rTr wf crypto codec ⟨.local_ d c l, abs⟩
        qy).base = .local_ d c' l := ⟨_, rfl⟩
    simp only [hb, Option.map_some, Option.some.injEq, exists_eq_left']
    have e : interpretNodeP codec (nextState wf pcall0 crypto codec st
        ⟨.local_ d c l, abs⟩ qy) i
        ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).node' crypto codec pcall0 st
          (rTr wf crypto codec ⟨.local_ d c l, abs⟩ qy) i n) =
        AbstractReplicatedLogService.nextNode wf
          (interpretPrivateCallP wf pcall0 codec) crypto P atr i
          (interpretNodeP codec st i n) :=
      (congrArg toPos h).trans hP
    rw [e]
    exact ⟨fun e' => e'.symm, fun e' => e'.symm⟩

theorem advance_frame (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL))
    (params : List (Option ImplParameters)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (h src : NodeID) (a : AbstractReplicatedLogService.Node)
    (hL : InvarL wf pcall0 crypto codec st)
    (hqv : LogFacts.QV pcall0 crypto codec st tr qy)
    (hcs : AbstractReplicatedLogService.ContextStep
      (posState (aState pcall0 params codec st))
      ⟨tr.base, interpretTransition wf pcall0 crypto codec st tr qy⟩)
    (ha : HonestNode (posState (aState pcall0 params codec st)).nodes h a)
    (hnot : ¬ match tr.base with
      | .local_ dest _ (.message _ _ _ _) =>
        dest = h ∧
        AbstractReplicatedLogService.frontierAt wf
            (posState (aState pcall0 params codec st)) a.exec src <
          AbstractReplicatedLogService.frontierAt wf
            (posState (aState pcall0 params codec st))
            (AbstractReplicatedLogService.nextNodeLocal wf
              (interpretPrivateCallP wf pcall0 codec) crypto
              (posState (aState pcall0 params codec st))
              ⟨tr.base, interpretTransition wf pcall0 crypto codec st tr qy⟩
              a).exec src
      | _ => False) :
    let P := posState (aState pcall0 params codec st)
    let P' := posState (aState pcall0 params codec
      (nextState wf pcall0 crypto codec st tr qy))
    frontOfP wf P h src = AbstractReplicatedLogService.frontierAt wf P a.exec
        src ∧
      frontOfP wf P' h src =
        AbstractReplicatedLogService.frontierAt wf P a.exec src ∧
      (LagsP wf P h src → LagsP wf P' h src) := by
  intro P P'
  obtain ⟨hH, hlog, hpar⟩ := posState_next wf pcall0 crypto codec params st tr
    qy hL hqv hcs
  set atr : AbstractReplicatedLogService.Transition (Private P1 P2) Nonce :=
    ⟨tr.base, interpretTransition wf pcall0 crypto codec st tr qy⟩ with hatr
  set pcP := interpretPrivateCallP wf pcall0 codec with hpcP
  set nn := AbstractReplicatedLogService.nextNode wf pcP crypto P atr with hnn
  have hdec : ∀ i y, HonestNode P.nodes i y → ∀ k : Nat, k < y.exec →
      Dafny.IMap.Mem P.extra.log k := by
    intro i y hy
    obtain ⟨z, hz, rfl⟩ := (posState_honest _ i y).1 hy
    obtain ⟨x, hx, rfl⟩ := (aState_honest pcall0 params codec st i z).1 hz
    exact (hL.2.2 i x hx).2.2.2.2.2.1
  have hF' : ∀ i y, HonestNode P.nodes i y →
      AbstractReplicatedLogService.frontierAt wf P' (nn i y).exec src =
        AbstractReplicatedLogService.frontierAt wf P (nn i y).exec src ∧
      AbstractReplicatedLogService.frontierAt wf P y.exec src ≤
        AbstractReplicatedLogService.frontierAt wf P (nn i y).exec src := by
    intro i y hy
    obtain ⟨hle, hdec', -⟩ := nextNode_exec wf pcP crypto P atr i y
      (hdec i y hy)
    refine ⟨?_, cntsAt_mono wf _ _ _ _ hle src⟩
    show AbstractReplicatedLogService.cntsAt wf P'.extra.log
        P'.extra.params.issuers _ src =
      AbstractReplicatedLogService.cntsAt wf P.extra.log
        P.extra.params.issuers _ src
    rw [hlog, hpar, cntsAt_extend wf _ _ _ _ (nextLog_extends P atr) hdec']
  have hsame : AbstractReplicatedLogService.frontierAt wf P' (nn h a).exec src =
      AbstractReplicatedLogService.frontierAt wf P a.exec src := by
    obtain ⟨e1, hle⟩ := hF' h _ ha
    rw [e1]
    obtain ⟨-, -, hst⟩ := nextNode_exec wf pcP crypto P atr h a (hdec h _ ha)
    by_cases hmsg : ∃ c cr s m p, tr.base = .local_ h c (.message cr s m p)
    · obtain ⟨c, cr, s, m, p, he⟩ := hmsg
      have hnot' := hnot
      have hb : atr.base = .local_ h c (.message cr s m p) := he
      rw [he] at hnot'
      simp only [true_and, not_lt] at hnot'
      have e2 : nn h a = AbstractReplicatedLogService.nextNodeLocal wf pcP
          crypto P atr a := by
        simp only [hnn, AbstractReplicatedLogService.nextNode, hb, ↓reduceIte]
      rw [e2] at hle ⊢
      exact le_antisymm hnot' hle
    · rw [hst]
      have hb : atr.base = tr.base := rfl
      rw [hb]
      rcases tr with ⟨_ | ⟨d, c, l⟩, abs⟩
      · trivial
      · cases l with
        | message cr s m p =>
          intro hd
          exact hmsg ⟨c, cr, s, m, p, by rw [hd]⟩
        | _ => trivial
  have hfh : frontOfP wf P h src =
      AbstractReplicatedLogService.frontierAt wf P a.exec src := by
    show (match P.nodes[h]? with
      | some (some n) => AbstractReplicatedLogService.frontierAt wf P n.exec src
      | _ => 0) = _
    rw [show P.nodes[h]? = some (some a) from ha]
  have hfh' : frontOfP wf P' h src =
      AbstractReplicatedLogService.frontierAt wf P a.exec src := by
    have : HonestNode P'.nodes h (nn h a) := (hH h _).2 ⟨_, ha, rfl⟩
    show (match P'.nodes[h]? with
      | some (some n) =>
        AbstractReplicatedLogService.frontierAt wf P' n.exec src
      | _ => 0) = _
    rw [show P'.nodes[h]? = some (some (nn h a)) from this]
    exact hsame
  have hlag : LagsP wf P h src → LagsP wf P' h src := by
    rintro ⟨i, y, hy, hlt⟩
    refine ⟨i, _, (hH i _).2 ⟨y, hy, rfl⟩, ?_⟩
    rw [hfh']; rw [hfh] at hlt
    obtain ⟨e1, hle⟩ := hF' i y hy
    rw [e1]
    exact lt_of_lt_of_le hlt hle
  exact ⟨hfh, hfh', hlag⟩

end HotStuffLogServiceRestriction
