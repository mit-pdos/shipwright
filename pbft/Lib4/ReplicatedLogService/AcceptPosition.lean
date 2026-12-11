import Lib4.ReplicatedLogService.CatchUp
import Lib4.ReplicatedLogService.Position

open Runtime (NodeID Event)
open ProtocolDefinitions (SeqNum Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ReplicatedLogServiceRestriction

def interpretNodeP {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (node : Node) : AbstractReplicatedLogService.Node :=
  toPos (interpretNode wf codec st id node)

def privState {P1 P2 P4 : Type} (priv : Private P1 P2 P4) : State P1 P2 P4 :=
  { stable := false, delay := 0, time := 0, extra := priv.1, nodes := priv.2 }

noncomputable def interpretPrivateCallP {M P1 P2 P4 : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) :
    AbstractReplicatedLogService.PrivateCall (Private P1 P2 P4) :=
  { advance := fun priv id evt chk =>
      match priv.2[id]? with
      | some (some n) =>
        advanceOfL wf (interpretPrivateCall wf pcall0 codec)
          (aState wf codec (privState priv)) id evt chk
          (interpretNode wf codec (privState priv) id n)
      | _ => none }

noncomputable def aVxP {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool) :
    AbstractReplicatedLogService.Vertex (Codec.Bytes (Message M) →
        AbstractReplicatedLogService.PrivateCall (Private P1 P2 P4))
      ReplicatedLogServiceImplementation.PrivateParameters
      (Private P1 P2 P4) (Message M) Nonce :=
  AbstractReplicatedLogService.spec (Private := Private P1 P2 P4) (Message := Message M)
    (Nonce := Nonce) wf

theorem aState_getElem? {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) (i : Nat) :
    (aState wf codec st).nodes[i]? =
      (st.nodes[i]?).map (Option.map (interpretNode wf codec st i)) := by
  unfold aState ProofBuilder.semiInterpretStateExtra ProofBuilder.semiInterpretNodes
  by_cases hi : i < st.nodes.length
  · rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem?_eq_getElem hi,
      Dafny.Seq.getElem_gen]
    simp only [Option.map_some]
    cases st.nodes[i] <;> rfl
  · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none (by omega)]
    rfl

theorem aState_honest {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) (i : Nat)
    (a : LedgerLogService.Node) :
    HonestNode (aState wf codec st).nodes i a ↔
      ∃ n, st.nodes[i]? = some (some n) ∧ interpretNode wf codec st i n = a := by
  unfold HonestNode
  rw [aState_getElem?]
  rcases st.nodes[i]? with _ | _ | n
  · simp
  · simp
  · simp

theorem aStateP_eq {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) :
    ProofBuilder.semiInterpretStateExtra codec (interpretExtra wf) (interpretNodeP wf) st =
      posState (aState wf codec st) := by
  unfold posState
  simp only [aState, ProofBuilder.semiInterpretStateExtra]
  congr 1
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  have := aState_getElem? wf codec st i
  unfold aState ProofBuilder.semiInterpretStateExtra at this
  rw [this]
  unfold ProofBuilder.semiInterpretNodes
  by_cases hi : i < st.nodes.length
  · rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem?_eq_getElem hi,
      Dafny.Seq.getElem_gen]
    cases st.nodes[i] <;> rfl
  · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none (by omega)]
    rfl

theorem advance_at {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (n : Node) (hn : st.nodes[id]? = some (some n))
    (evt : Event) (chk : ReplicatedLogServiceAPI.CheckQ) :
    (interpretPrivateCallP wf pcall0 codec).advance (aState wf codec st).extra.priv id
        evt chk =
      advanceOfL wf (interpretPrivateCall wf pcall0 codec) (aState wf codec st) id evt chk
        (interpretNode wf codec st id n) := by
  show (match st.nodes[id]? with
    | some (some n) => _
    | _ => none) = _
  rw [hn]
  rfl

theorem fold_facts {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (hinv : InvarHelper wf pcall0 codec st) :
    (∀ h a, HonestNode (aState wf codec st).nodes h a → NodeFold wf (aState wf codec st) a) ∧
    CastsFoldAt wf (aState wf codec st) := by
  have hNO : NodesOk wf st := hinv.2.2.2.1
  have hHW : HeldWfInvar wf st := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCK : CkInvar wf st := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun h a ha => ?_, fun c hc => hCK.1 c hc⟩
  obtain ⟨n, hn, rfl⟩ := (aState_honest wf codec st h a).1 ha
  have hg := honestNode_iff_get!.1 (show HonestNode st.nodes h n from hn)
  obtain ⟨hok, -⟩ := hNO h ⟨hg.1, hg.2.1⟩
  refine ⟨?_, fun k hk => ?_⟩
  · rw [hg.2.2] at hok; exact hok
  · have := (hHW h ⟨hg.1, hg.2.1⟩ k)
    rw [hg.2.2] at this
    exact (this (by simpa [interpretNode, interpretNodeAt, Dafny.Map.mem_keys] using hk)).1

theorem stepFacts_of {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (ab : AbstractReplicatedLogService.ExtraTransition (Private P1 P2 P4))
    (hinv : InvarHelper wf pcall0 codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy) :
    StepFacts wf (interpretPrivateCall wf pcall0 codec)
      (interpretPrivateCallP wf pcall0 codec) crypto (aState wf codec st)
      ⟨tr.base, ab⟩ := by
  obtain ⟨hfold, -⟩ := fold_facts wf pcall0 codec st hinv
  rcases tr with ⟨_ | ⟨dest, ctx, l⟩, abs⟩
  · trivial
  intro a ha
  obtain ⟨n, hn, rfl⟩ := (aState_honest wf codec st dest a).1 ha
  refine ⟨hfold dest _ ha, ?_, advance_at wf pcall0 codec st dest n hn _ _⟩
  have hg := honestNode_iff_get!.1 (show HonestNode st.nodes dest n from hn)
  have hq : qy.isSome = true := hqv.1.mp ⟨hg.1, hg.2.1⟩
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.1 hq
  have hold := query_condition_at wf pcall0 crypto codec aparams st dest _ q
    ⟨hinv, hqv.2 q rfl⟩
  have hold' : LedgerLogService.QueryValid wf (interpretPrivateCall wf pcall0 codec)
      (aState wf codec st) dest
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
      (ReplicatedLogServiceImplementation.interface wf codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) (qv q)) := hold
  unfold LedgerLogService.QueryValid at hold'
  rw [ifHonest_of_honestNode ha] at hold'
  exact hold'.2.2

theorem contextStepP_iff {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (atr : AbstractReplicatedLogService.Transition (Private P1 P2 P4) Nonce) :
    AbstractReplicatedLogService.ContextStep
        (ProofBuilder.semiInterpretStateExtra codec (interpretExtra wf)
          (interpretNodeP wf) st) atr ↔
      AbstractReplicatedLogService.ContextStep (aState wf codec st) atr := by
  rw [aStateP_eq]
  exact contextStep_pos _ _

theorem nextLog_extends {Priv N Nonce : Type}
    (st : AbstractReplicatedLogService.StateOf Priv N)
    (tr : AbstractReplicatedLogService.Transition Priv Nonce) :
    LogExtends st.extra.log (AbstractReplicatedLogService.nextLog st tr) := by
  intro n hn
  unfold AbstractReplicatedLogService.nextLog
  rcases tr with ⟨_ | ⟨d, c, l⟩, ⟨p, e, v, vv, r⟩⟩
  · exact ⟨hn, rfl⟩
  rcases e with _ | ev
  · exact ⟨hn, rfl⟩
  dsimp only
  split_ifs with hc
  · have hne : n ≠ ev.1 := fun h => hc.1 (h ▸ hn)
    refine ⟨?_, ?_⟩
    · unfold Dafny.IMap.Mem at hn ⊢
      rw [Dafny.IMap.update_ne _ _ _ _ hne]; exact hn
    · rw [Dafny.IMap.update_ne _ _ _ _ hne]
  · exact ⟨hn, rfl⟩

theorem cntsAt_extend (wf : Runtime.Message → Bool) (lg lg' : SeqNum → Option ProtocolDefinitions.ViewValue)
    (size : Nat) (e : SeqNum) (hext : LogExtends lg lg')
    (hdec : ∀ k : Nat, k < e → Dafny.IMap.Mem lg k) :
    AbstractReplicatedLogService.cntsAt wf lg' size e =
      AbstractReplicatedLogService.cntsAt wf lg size e := by
  apply AbstractReplicatedLogService.cntsAt_congr
  intro k hk
  obtain ⟨hk', he⟩ := hext k (hdec k hk)
  have h1 := hdec k hk
  unfold Dafny.IMap.Mem at h1 hk'
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hk'
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h1
  rw [hv, hw] at he ⊢
  simpa using he

theorem cntsAt_mono (wf : Runtime.Message → Bool) (lg : SeqNum → Option ProtocolDefinitions.ViewValue)
    (size : Nat) (j k : SeqNum) (h : j ≤ k) (src : NodeID) :
    AbstractReplicatedLogService.cntsAt wf lg size j src ≤
      AbstractReplicatedLogService.cntsAt wf lg size k src := by
  unfold AbstractReplicatedLogService.cntsAt
  by_cases hs : src < size
  · exact ((fold_monotone wf lg size j k h).2.2 src hs).1
  · rw [getElem!_neg _ src (by rw [AbstractReplicatedLogService.fold_length]; omega)]
    exact Nat.zero_le _

theorem nextNode_exec {Priv Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall : AbstractReplicatedLogService.PrivateCall Priv) (crypto : Cryptosystem Nonce)
    (st : AbstractReplicatedLogService.State Priv)
    (tr : AbstractReplicatedLogService.Transition Priv Nonce) (i : NodeID)
    (y : AbstractReplicatedLogService.Node)
    (hdec : ∀ k : Nat, k < y.exec → Dafny.IMap.Mem st.extra.log k) :
    let y' := AbstractReplicatedLogService.nextNode wf pcall crypto st tr i y
    y.exec ≤ y'.exec ∧ (∀ k : Nat, k < y'.exec → Dafny.IMap.Mem st.extra.log k) ∧
    ((match tr.base with
      | .local_ dest _ (.message _ _ _ _) => dest ≠ i
      | _ => True) → y'.exec = y.exec) := by
  intro y'
  have hreach : ∀ evt chk, let a := AbstractReplicatedLogService.advancedAt pcall st i evt chk y
      y.exec ≤ AbstractReplicatedLogService.reachOf a y ∧
      ∀ k : Nat, k < AbstractReplicatedLogService.reachOf a y →
        Dafny.IMap.Mem st.extra.log k := by
    intro evt chk a
    rcases ha : a with _ | a'
    · exact ⟨le_refl _, hdec⟩
    · have hok : AbstractReplicatedLogService.AdvanceOk st y a' := by
        simp only [a, AbstractReplicatedLogService.advancedAt] at ha
        split at ha
        · split at ha
          · split at ha
            · cases ha; assumption
            · cases ha
          · cases ha
        · cases ha
      obtain ⟨h1, h2, h3⟩ := hok
      simp only [AbstractReplicatedLogService.reachOf, AbstractReplicatedLogService.Advance.reach]
      rcases hi : a'.install with _ | c
      · exact ⟨h1, h2⟩
      · obtain ⟨hlt, -, hc⟩ := h3 c hi
        exact ⟨le_trans h1 (le_of_lt hlt), hc⟩
  rcases tr with ⟨_ | ⟨d, c, l⟩, abs⟩
  · exact ⟨le_refl _, hdec, fun _ => rfl⟩
  by_cases hd : d = i
  · subst hd
    have hy' : y' = AbstractReplicatedLogService.nextNodeLocal wf pcall crypto st
        ⟨.local_ d c l, abs⟩ y := by
      simp only [y', AbstractReplicatedLogService.nextNode, ↓reduceIte]
    rw [hy']
    cases l with
    | timeout t => exact ⟨le_refl _, hdec, fun _ => rfl⟩
    | interrupt =>
      have := hreach (EnumeratedNetwork.transitionEvent crypto (.local_ d c .interrupt))
        c.checkRequest
      refine ⟨this.1, this.2, fun _ => ?_⟩
      simp [AbstractReplicatedLogService.nextNodeLocal, AbstractReplicatedLogService.advancedAt,
        AbstractReplicatedLogService.reachOf, EnumeratedNetwork.transitionEvent]
    | message cr s m p =>
      have := hreach (EnumeratedNetwork.transitionEvent crypto (.local_ d c (.message cr s m p)))
        c.checkRequest
      exact ⟨this.1, this.2, fun h => absurd rfl h⟩
  · have hy' : y' = y := by
      simp only [y', AbstractReplicatedLogService.nextNode, hd, ↓reduceIte]
    rw [hy']
    exact ⟨le_refl _, hdec, fun _ => rfl⟩

noncomputable def frontOfP {Priv : Type} (wf : Runtime.Message → Bool)
    (P : AbstractReplicatedLogService.State Priv) (h src : NodeID) : Counter :=
  match P.nodes[h]? with
  | some (some n) => AbstractReplicatedLogService.frontierAt wf P n.exec src
  | _ => 0

def LagsP {Priv : Type} (wf : Runtime.Message → Bool)
    (P : AbstractReplicatedLogService.State Priv) (h src : NodeID) : Prop :=
  ∃ m mnode, HonestNode P.nodes m mnode ∧
    frontOfP wf P h src < AbstractReplicatedLogService.frontierAt wf P mnode.exec src

noncomputable def measureAtP {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (task : AbstractReplicatedLogService.Task) (st : State P1 P2 P4) :
    UPfx × ProofBuilder.AbstractTask AbstractLogServiceChild.Task :=
  match task with
  | .advanceF h src =>
    if LagsP wf (posState (aState wf codec st)) h src then
      measureCatch wf st h src
    else
      measureDeliver wf st src h

theorem state_condition_atP {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4) (hq : ProofBuilder.Params.HonestQuorum aparams) :
    let vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    let avx := aVxP (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf
    ProofBuilder.TransparentSemiReducedConditionsStateAt crypto codec
      (interpretExtra wf) (interpretNodeP wf) (Invar wf pcall0)
      (ProofBuilder.InitAt
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)
        (vx.Init pcall0
            (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ
            aparams)))
      (ProofBuilder.PublicInit (S := AbstractReplicatedLogService.sig
        (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters)
        (Codec.Bytes (Message M) → AbstractReplicatedLogService.PrivateCall
          (Private P1 P2 P4))
        (Private P1 P2 P4) (Message M)) aparams
          (avx.Init (interpretPrivateCallP wf pcall0) aparams)) vx.Tickp
          avx.Tickp st := by
  intro vx avx
  obtain ⟨h1, -⟩ := state_condition_at (Nonce := Nonce) wf pcall0 crypto codec aparams st hq
  refine ⟨fun hi => ?_, fun _ => trivial⟩
  obtain ⟨hinv, hpub, hinit⟩ := h1 hi
  refine ⟨hinv, ?_⟩
  rw [aStateP_eq]
  exact ⟨hpub, init_pos _ hinit⟩

theorem query_condition_atP {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query) :
    let vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    let avx := aVxP (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf
    ProofBuilder.TransparentSemiReducedConditionsQueryAt crypto codec
      (Invar wf pcall0) (vx.Qyp crypto codec pcall0)
        (avx.Qyp crypto codec (interpretPrivateCallP wf pcall0))
        (interpretExtra wf) (interpretNodeP wf)
        (ReplicatedLogServiceImplementation.interfaceJ wf)
      st id evt qy := by
  intro vx avx
  rintro ⟨hinv, hq⟩
  have hold := query_condition_at wf pcall0 crypto codec aparams st id evt qy ⟨hinv, hq⟩
  have hold' : LedgerLogService.QueryValid wf (interpretPrivateCall wf pcall0 codec)
      (aState wf codec st) id evt
      (ReplicatedLogServiceImplementation.interface wf codec evt (qv qy)) := hold
  show AbstractReplicatedLogService.QueryValid wf (interpretPrivateCallP wf pcall0 codec)
    (ProofBuilder.semiInterpretStateExtra codec (interpretExtra wf) (interpretNodeP wf) st)
    id evt (ReplicatedLogServiceImplementation.interface wf codec evt (qv qy))
  rw [aStateP_eq]
  unfold AbstractReplicatedLogService.QueryValid
  unfold LedgerLogService.QueryValid at hold'
  rw [show (posState (aState wf codec st)).nodes =
    (aState wf codec st).nodes.map (Option.map toPos) from rfl, ifHonest_map]
  rcases hn : (aState wf codec st).nodes[id]? with _ | _ | a
  · simp only [ifHonest, hn]
  · simp only [ifHonest, hn]
  simp only [ifHonest, hn] at hold' ⊢
  obtain ⟨cn, hcn, rfl⟩ := (aState_honest wf codec st id a).1 hn
  obtain ⟨hfold, hcf⟩ := fold_facts wf pcall0 codec st hinv
  exact queryValidHelper_pos wf _ _ _ id evt _ _ (hfold id _ hn).1 hcf hold'
    (fun chk => advance_at wf pcall0 codec st id cn hcn evt chk)

theorem transition_condition_atP {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) :
    let cparams :=
      ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams
    let vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    let avx := aVxP (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf
    ProofBuilder.TransparentSemiReducedConditionsTransitionAt
      crypto codec vx.ctx0
      (ReplicatedLogServiceImplementation.contextJ wf) (Invar wf pcall0)
        (interpretExtra wf)
      (interpretNodeP wf) (interpretTransition wf pcall0 cparams)
        (vx.extra' crypto codec pcall0)
        (avx.extra' crypto codec (interpretPrivateCallP wf pcall0))
          (vx.node' crypto codec pcall0)
      vx.Tickp (vx.Qyp crypto codec pcall0)
      (fun ast atr => AbstractReplicatedLogService.ContextStep ast atr)
      st tr qy := by
  intro cparams vx avx
  rintro ⟨hinv, hqv, hcs⟩
  have hcs' := (contextStepP_iff wf codec st _).1 hcs
  obtain ⟨hinv', heq⟩ := transition_condition_at wf pcall0 crypto codec aparams st tr qy
    ⟨hinv, hqv, hcs'⟩
  refine ⟨hinv', ?_⟩
  refine heq.trans ?_
  show LedgerLogService.nextBase wf (interpretPrivateCall wf pcall0 codec) crypto
      (aState wf codec st) _ =
    AbstractReplicatedLogService.nextBase wf (interpretPrivateCallP wf pcall0 codec) crypto
      (ProofBuilder.semiInterpretStateExtra codec (interpretExtra wf) (interpretNodeP wf) st) _
  rw [aStateP_eq, nextBase_pos wf _ _ crypto _ _ (fold_facts wf pcall0 codec st hinv).2
    (stepFacts_of wf pcall0 crypto codec aparams st tr qy _ hinv hqv)]

theorem transition_node_condition_atP {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (id : NodeID) :
    let cparams :=
      ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams
    let vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    let avx := aVxP (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf
    ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt
      crypto codec vx.ctx0
      (ReplicatedLogServiceImplementation.contextJ wf) (Invar wf pcall0)
        (interpretExtra wf)
      (interpretNodeP wf) (interpretTransition wf pcall0 cparams)
        (vx.extra' crypto codec pcall0)
        (avx.extra' crypto codec (interpretPrivateCallP wf pcall0))
          (vx.node' crypto codec pcall0)
      (avx.node' crypto codec (interpretPrivateCallP wf pcall0)) vx.Tickp
        (vx.Qyp crypto codec pcall0)
        (fun ast atr => AbstractReplicatedLogService.ContextStep ast atr)
      st tr qy id := by
  intro cparams vx avx
  rintro ⟨hinv, hqv, hid, hids, hcs⟩
  have hcs' := (contextStepP_iff wf codec st _).1 hcs
  have hold := transition_node_condition_at wf pcall0 crypto codec aparams st tr qy id
    ⟨hinv, hqv, hid, hids, hcs'⟩
  have hhon : HonestNode (aState wf codec st).nodes id
      (interpretNode wf codec st id (st.nodes[id]!.get hids)) :=
    (aState_honest wf codec st id _).2 ⟨_, honestNode_of_guard ⟨hid, hids⟩, rfl⟩
  have hsf := stepFacts_of wf pcall0 crypto codec aparams st tr qy
    (interpretTransition wf pcall0 cparams crypto codec st tr qy) hinv hqv
  have hcf := (fold_facts wf pcall0 codec st hinv).2
  revert hold
  rcases tr with ⟨_ | ⟨dest, ctx, l⟩, abs⟩
  · intro hold
    exact congrArg toPos hold
  · intro hold
    dsimp only at hold ⊢
    refine (congrArg toPos hold).trans ?_
    have h := nextNode_pos wf _ (interpretPrivateCallP wf pcall0 codec) crypto _ _ id _
      hhon hcf hsf
    rw [← aStateP_eq] at h
    exact h

theorem posState_next {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (hcs : AbstractReplicatedLogService.ContextStep
      (ProofBuilder.semiInterpretStateExtra codec (interpretExtra wf) (interpretNodeP wf) st)
      ⟨tr.base, interpretTransition wf pcall0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) crypto codec
        st tr qy⟩) :
    let atr : AbstractReplicatedLogService.Transition (Private P1 P2 P4) Nonce :=
      ⟨tr.base, interpretTransition wf pcall0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) crypto codec
        st tr qy⟩
    let st' := nextState wf pcall0
      (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) crypto codec st tr qy
    let P := posState (aState wf codec st)
    let P' := posState (aState wf codec st')
    (∀ i y', HonestNode P'.nodes i y' ↔ ∃ y, HonestNode P.nodes i y ∧
      y' = AbstractReplicatedLogService.nextNode wf (interpretPrivateCallP wf pcall0 codec)
        crypto P atr i y) ∧
    P'.extra.log = AbstractReplicatedLogService.nextLog P atr ∧
    P'.extra.params = P.extra.params := by
  intro atr st' P P'
  have hnodes : ∀ (Q : State P1 P2 P4) i, (posState (aState wf codec Q)).nodes[i]? =
      (Q.nodes[i]?).map (Option.map (interpretNodeP wf codec Q i)) := by
    intro Q i
    show ((aState wf codec Q).nodes.map (Option.map toPos))[i]? = _
    rw [List.getElem?_map, aState_getElem?]
    rcases Q.nodes[i]? with _ | _ | n <;> rfl
  have hT := transition_condition_atP wf pcall0 crypto codec aparams st tr qy
    ⟨hinv, hqv, hcs⟩
  dsimp only at hT
  rw [aStateP_eq] at hT
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · have := congrArg AbstractReplicatedLogService.ExtraState.log hT.2
    exact this
  · have := congrArg AbstractReplicatedLogService.ExtraState.params hT.2
    exact this
  intro i y'
  show P'.nodes[i]? = some (some y') ↔ ∃ y, P.nodes[i]? = some (some y) ∧ _
  rw [hnodes st' i, hnodes st i]
  have hst : st'.nodes[i]? = _ := next_nodes_getElem? _ _ _ st _ i
  rw [hst]
  rcases hn : st.nodes[i]? with _ | _ | n
  · rcases tr with ⟨g | ⟨d, c, l⟩, abs⟩ <;>
      simp [rTr, ProofBuilder.restrictTransition]
  · rcases tr with ⟨g | ⟨d, c, l⟩, abs⟩ <;>
      simp [rTr, ProofBuilder.restrictTransition]
  have hg : i < st.nodes.length ∧ st.nodes[i]!.isSome = true := by
    have := (honestNode_iff_get!.1 (show HonestNode st.nodes i n from hn))
    exact ⟨this.1, this.2.1⟩
  have hsn : st.nodes[i]! = some n := by
    rw [getElem!_pos st.nodes i hg.1]
    rw [List.getElem?_eq_getElem hg.1] at hn
    exact Option.some.inj hn
  have h := transition_node_condition_atP wf pcall0 crypto codec aparams st tr qy i
    ⟨hinv, hqv, hg.1, hg.2, hcs⟩
  have hget : st.nodes[i]!.get hg.2 = n := (Option.eq_some_iff_get_eq.1 hsn).2
  dsimp only at h
  simp only [aStateP_eq, hget] at h
  rcases tr with ⟨g | ⟨d, c, l⟩, abs⟩
  · have hb : (rTr wf pcall0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) crypto codec
        ⟨.global g, abs⟩ qy).base = .global g := rfl
    simp only [hb, Option.map_some, Option.some.injEq, exists_eq_left']
    dsimp only at h
    constructor
    · intro e; rw [← e]; exact h
    · intro e; rw [e]; exact h.symm
  · obtain ⟨c', hb⟩ : ∃ c', (rTr wf pcall0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) crypto codec
        ⟨.local_ d c l, abs⟩ qy).base = .local_ d c' l := ⟨_, rfl⟩
    simp only [hb, Option.map_some, Option.some.injEq, exists_eq_left']
    dsimp only at h
    constructor
    · intro e; rw [← e]; exact h
    · intro e; rw [e]; exact h

theorem advance_frame {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h src : NodeID) (a : AbstractReplicatedLogService.Node)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (hcs : AbstractReplicatedLogService.ContextStep
      (ProofBuilder.semiInterpretStateExtra codec (interpretExtra wf) (interpretNodeP wf) st)
      ⟨tr.base, interpretTransition wf pcall0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) crypto codec
        st tr qy⟩)
    (ha : HonestNode (posState (aState wf codec st)).nodes h a)
    (hnot : ¬ match tr.base with
      | .local_ dest _ (.message _ _ _ _) =>
        dest = h ∧
        AbstractReplicatedLogService.frontierAt wf (posState (aState wf codec st)) a.exec src <
          AbstractReplicatedLogService.frontierAt wf (posState (aState wf codec st))
            (AbstractReplicatedLogService.nextNodeLocal wf (interpretPrivateCallP wf pcall0 codec)
              crypto (posState (aState wf codec st))
              ⟨tr.base, interpretTransition wf pcall0
                (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) crypto
                codec st tr qy⟩ a).exec src
      | _ => False) :
    let P := posState (aState wf codec st)
    let P' := posState (aState wf codec (nextState wf pcall0
      (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) crypto codec st tr qy))
    frontOfP wf P h src = AbstractReplicatedLogService.frontierAt wf P a.exec src ∧
      frontOfP wf P' h src = AbstractReplicatedLogService.frontierAt wf P a.exec src ∧
      (LagsP wf P h src → LagsP wf P' h src) := by
  intro P P'
  obtain ⟨hfold, -⟩ := fold_facts wf pcall0 codec st hinv
  obtain ⟨hH, hlog, hpar⟩ := posState_next wf pcall0 crypto codec aparams st tr qy hinv hqv hcs
  set atr : AbstractReplicatedLogService.Transition (Private P1 P2 P4) Nonce :=
    ⟨tr.base, interpretTransition wf pcall0
      (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) crypto codec
      st tr qy⟩ with hatr
  set pcP := interpretPrivateCallP wf pcall0 codec with hpcP
  set nn := AbstractReplicatedLogService.nextNode wf pcP crypto P atr with hnn
  have hdec : ∀ i y, HonestNode P.nodes i y → ∀ k : Nat, k < y.exec →
      Dafny.IMap.Mem P.extra.log k := by
    intro i y hy
    obtain ⟨z, hz, rfl⟩ := (posState_honest _ i y).1 hy
    exact (hfold i z hz).1.2.2.2.2.2.1
  have hF' : ∀ i y, HonestNode P.nodes i y →
      AbstractReplicatedLogService.frontierAt wf P' (nn i y).exec src =
        AbstractReplicatedLogService.frontierAt wf P (nn i y).exec src ∧
      AbstractReplicatedLogService.frontierAt wf P y.exec src ≤
        AbstractReplicatedLogService.frontierAt wf P (nn i y).exec src := by
    intro i y hy
    obtain ⟨hle, hdec', -⟩ := nextNode_exec wf pcP crypto P atr i y (hdec i y hy)
    refine ⟨?_, cntsAt_mono wf _ _ _ _ hle src⟩
    show AbstractReplicatedLogService.cntsAt wf P'.extra.log P'.extra.params.issuers _ src =
      AbstractReplicatedLogService.cntsAt wf P.extra.log P.extra.params.issuers _ src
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
      have e2 : nn h a = AbstractReplicatedLogService.nextNodeLocal wf pcP crypto P atr
          a := by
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
  have hfh : frontOfP wf P h src = AbstractReplicatedLogService.frontierAt wf P a.exec src := by
    show (match P.nodes[h]? with
      | some (some n) => AbstractReplicatedLogService.frontierAt wf P n.exec src
      | _ => 0) = _
    rw [show P.nodes[h]? = some (some a) from ha]
  have hfh' : frontOfP wf P' h src =
      AbstractReplicatedLogService.frontierAt wf P a.exec src := by
    have : HonestNode P'.nodes h (nn h a) := (hH h _).2 ⟨_, ha, rfl⟩
    show (match P'.nodes[h]? with
      | some (some n) => AbstractReplicatedLogService.frontierAt wf P' n.exec src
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

def P2At {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (h src : NodeID) : Prop :=
  ¬ LagsP wf (posState (aState wf codec st)) h src ∧ st.stable = true ∧ ClocksFresh st ∧
    ¬ Runs wf st src h ∧ ¬ FetchReady wf st src h

theorem transition_task_condition_atP {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (atask : AbstractReplicatedLogService.Task) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (hoff : match atask with | .advanceF h src => ¬ P2At wf codec st h src) :
    let cparams :=
      ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams
    let _vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    let avx := aVxP (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf
    TaskAtV wf pcall0 cparams crypto codec (Invar wf pcall0) ULess
        (interpretExtra wf)
      (interpretNodeP wf) (interpretTransition wf pcall0 cparams)
        (measureAtP wf pcall0)
        (avx.Fair crypto codec (interpretPrivateCallP wf pcall0))
        (fun ast atr => AbstractReplicatedLogService.ContextStep ast atr)
        atask st tr qy := by
  dsimp only
  rintro ⟨hinv, hqv, hcs⟩
  have hcs' := (contextStepP_iff wf codec st _).1 hcs
  have hsf := stepFacts_of wf pcall0 crypto codec aparams st tr qy
    (interpretTransition wf pcall0
      (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams) crypto codec
      st tr qy) hinv hqv
  obtain ⟨hfold, hcf⟩ := fold_facts wf pcall0 codec st hinv
  intro ast atr0 st0
  simp only [ast, atr0, st0]
  rw [aStateP_eq]
  rcases atask with ⟨h, src⟩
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
  obtain ⟨hfh, -, hlag⟩ := advance_frame wf pcall0 crypto codec aparams st tr qy h src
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
  by_cases hLg : LagsP wf P h src
  ·
    have hLg' := hlag hLg
    simp only [measureAtP]
    rw [← hL, ← hP, ite_eq_left hLg, ite_eq_left hLg']
    have hold := task_phase_catch wf pcall0 crypto codec aparams st tr qy h src hcs'
      ⟨hinv, hqv, trivial⟩
    dsimp only at hold
    rcases hold with hf | hlt | ⟨hnf, e1, e2⟩
    · exfalso
      apply hnot
      obtain ⟨i, y, hy, hlt⟩ := hLg
      obtain ⟨z, hz, rfl⟩ := (posState_honest _ i y).1 hy
      rw [hfh] at hlt
      exact fair_pos_catch wf _ pcP crypto L atr h src hfold hcf hsf x hx hheld
        ⟨i, z, hz, hlt⟩ hconf hca hstab hf
    · exact Or.inl hlt
    · exact Or.inr ⟨hnf, e1, e2⟩
  ·
    have hall : ∀ i y, HonestNode P.nodes i y →
        AbstractReplicatedLogService.frontierAt wf P y.exec src =
          AbstractReplicatedLogService.frontierAt wf P (toPos x).exec src ∧
        (src, AbstractReplicatedLogService.frontierAt wf P (toPos x).exec src) ∈ y.held := by
      rcases hcase with ⟨i, y, hy, hlt⟩ | hall
      · exact absurd ⟨i, y, hy, by rw [hfh]; exact hlt⟩ hLg
      · exact hall
    simp only [measureAtP]
    by_cases hLg' : LagsP wf P' h src
    · rw [← hL, ← hP, ite_eq_right hLg, ite_eq_left hLg']
      have hs' : st'.stable = true :=
        (step_frame wf pcall0 _ crypto codec st tr qy).1 hstab
      refine Or.inl (uLess_rank ?_)
      rw [mAt_catch_stage wf st' h src hs']
      exact mAt_deliver_rank wf st src h
    rw [← hL, ← hP, ite_eq_right hLg, ite_eq_right hLg']
    have hold := transition_task_condition_src wf pcall0 crypto codec aparams src h
      (AbstractReplicatedLogService.frontierAt wf P (toPos x).exec src)
      st tr qy (fun hh => hoff ⟨hLg, hh⟩) ⟨hinv, hqv, hcs'⟩
    dsimp only at hold
    rcases hold with hf | hlt | ⟨hnf, e1, e2⟩
    · exfalso
      apply hnot
      exact fair_pos_deliver wf _ pcP crypto L atr h src hfold hcf hsf x hx
        (fun i z hz => hall i _ ((posState_honest _ i _).2 ⟨z, hz, rfl⟩))
        hconf hca hstab hf
    · exact Or.inl hlt
    · exact Or.inr ⟨hnf, e1, e2⟩

theorem context_condition_atP {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) :
    let vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    ProofBuilder.TransparentSemiReducedConditionsContextAt crypto codec vx.ctx0
      (ReplicatedLogServiceImplementation.contextJ wf) (Invar wf pcall0)
      (interpretExtra wf) (interpretNodeP wf)
      (interpretTransition wf pcall0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams))
      (vx.Qyp crypto codec pcall0)
      (ProofBuilder.ContextStepAt (childContextStep (M := M) (P1 := P1) (P2 := P2) (P4 := P4)
        (Nonce := Nonce)) crypto codec pcall0)
      (ProofBuilder.ContextStepAt (AbstractReplicatedLogService.contextStep
        (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters)) crypto codec
        (interpretPrivateCallP wf pcall0))
      st tr qy := by
  intro vx
  rintro ⟨hinv, hqv, hcs⟩
  have hcs' := (contextStepP_iff wf codec st _).1 hcs
  exact ⟨⟨child_context_step wf pcall0
    (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)
    crypto codec st tr qy hinv hqv _ hcs', trivial⟩, epoch_context_step wf pcall0
    (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)
    crypto codec st tr qy hinv hqv⟩

end ReplicatedLogServiceRestriction
