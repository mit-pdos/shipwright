import Lib4.ReplicatedLogService.CoreView.NodeOk
import Lib4.LogManager.FetchRule

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical
set_option linter.deprecated false

macro "tomega" : tactic =>
  `(tactic| ((try unfold ProtocolDefinitions.SeqNum at *) <;> (try unfold Runtime.Time at *) <;> omega))

namespace CoreView

variable {Private Nonce : Type}

noncomputable abbrev nextOf (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (st : JState Private)
    (tr : AbstractNetwork.Transition CoreAPI.Context Nonce
      (JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition Private)
        AbstractCoreReq.ExtraTransition))
    (qy : Option (JoinProgram2Sum.X2 LMQuery CRQuery)) : JState Private :=
  ProofBuilder.next (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).Tickp
    (LogServiceJoin.coreSpec.extra' crypto codec pc) (LogServiceJoin.coreSpec.node' crypto codec pc) st
    { base := ProofBuilder.restrictTransition ctxFn crypto codec
        (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 qy tr.base,
      abs := tr.abs }

abbrev lp (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC) (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) :=
  pc.first (AbstractProtocol2Sum.codec1 codec)
abbrev cp (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC) (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) :=
  pc.second (AbstractProtocol2Sum.codec2 codec)

theorem nextNodes_get {N E T C : Type} [Inhabited N]
    (nn : ProofBuilder.AbstractState E N → AbstractNetwork.Transition C Nonce T →
      NodeID → N → N)
    (st : ProofBuilder.AbstractState E N) (tr : AbstractNetwork.Transition C Nonce T)
    (i : NodeID) (n : N) (h : HonestNode st.nodes i n) :
    HonestNode (ProofBuilder.nextNodes nn st tr) i (nn st tr i n) := by
  have hi : i < st.nodes.length := (List.getElem?_eq_some_iff.1 h).1
  unfold HonestNode at h ⊢
  rw [List.getElem?_eq_getElem (by simpa [ProofBuilder.nextNodes] using hi)]
  rw [List.getElem?_eq_getElem hi] at h
  simp only [Option.some.injEq] at h
  simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen]
  split <;> simp_all

theorem nextNodes_length {N E T C : Type}
    (nn : ProofBuilder.AbstractState E N → AbstractNetwork.Transition C Nonce T →
      NodeID → N → N)
    (st : ProofBuilder.AbstractState E N) (tr : AbstractNetwork.Transition C Nonce T) :
    (ProofBuilder.nextNodes nn st tr).length = st.nodes.length := by
  simp [ProofBuilder.nextNodes]

theorem next_local (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (st : JState Private) (dest : NodeID) (cctx : CoreAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition Private)
      AbstractCoreReq.ExtraTransition)
    (q : JoinProgram2Sum.X2 LMQuery CRQuery)
    (hlive : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :
    let evt := EnumeratedNetwork.transitionEvent crypto (.local_ dest cctx l)
    let c := ctxFn codec evt q cctx
    let st' := nextOf pc crypto codec st { base := .local_ dest cctx l, abs := abs } (some q)
    st'.time = st.time ∧ st'.delay = st.delay ∧ st'.stable = st.stable ∧
    st'.extra.first = AbstractLogManager.nextBase (lp pc codec) crypto
      (AbstractProtocol2Sum.codec1 codec) (AbstractProtocol2Sum.state1 st)
      (tr1Of codec dest c l abs.first) ∧
    st'.extra.second = AbstractCoreReq.nextBase (cp pc codec) crypto
      (AbstractProtocol2Sum.codec2 codec) (AbstractProtocol2Sum.state2 st)
      (tr2Of codec dest c l abs.second) ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ i n, HonestNode st.nodes i n →
      HonestNode st'.nodes i (if i = dest then
        { first := AbstractLogManager.nextNodeLocal (lp pc codec) crypto
            (AbstractProtocol2Sum.codec1 codec) (AbstractProtocol2Sum.state1 st)
            (tr1Of codec dest c l abs.first) n.first,
          second := AbstractCoreReq.nextNodeLocal (cp pc codec) crypto
            (AbstractProtocol2Sum.codec2 codec) (AbstractProtocol2Sum.state2 st)
            (tr2Of codec dest c l abs.second) n.second }
        else n)) := by
  intro evt c st'
  have hw : ∀ (ctx0 : JoinProgram2Sum.X2 LogManagerAPI.Context CoreReqAPI.Context),
      AbstractProtocol2Sum.wrapTransition ctx0 st
        (.local_ dest c l : EnumeratedNetwork.Transition _ Nonce) = .local_ dest c l := by
    intro ctx0
    simp only [AbstractProtocol2Sum.wrapTransition, hlive, and_self, ↓reduceIte]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [st', ProofBuilder.next, ProofBuilder.restrictTransition, LogServiceJoin.coreSpec,
      AbstractProtocol2Sum.spec, AbstractProtocol2Sum.extra,
      AbstractProtocol2Sum.transition1, AbstractLogManager.spec, ProofBuilder.Vertex.build]
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    rw [hw]
  · simp only [st', ProofBuilder.next, ProofBuilder.restrictTransition, LogServiceJoin.coreSpec,
      AbstractProtocol2Sum.spec, AbstractProtocol2Sum.extra,
      AbstractProtocol2Sum.transition2, AbstractCoreReq.spec, ProofBuilder.Vertex.build]
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    rw [hw]
  · simp only [st', ProofBuilder.next, ProofBuilder.restrictTransition]
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    exact nextNodes_length _ _ _
  · intro i n hn
    have h := nextNodes_get (LogServiceJoin.coreSpec.node' crypto codec pc) st
      { base := .local_ dest c l, abs := abs } i n hn
    simp only [st', ProofBuilder.next, ProofBuilder.restrictTransition]
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    convert h using 1
    simp only [LogServiceJoin.coreSpec, AbstractProtocol2Sum.spec, AbstractProtocol2Sum.node,
      AbstractProtocol2Sum.transition1, AbstractProtocol2Sum.transition2,
      AbstractLogManager.spec, AbstractCoreReq.spec, ProofBuilder.Vertex.build]
    simp only [AbstractProtocol2Sum.wrapTransition, hlive, and_self, ↓reduceIte]
    rw [lm_nextNode_lockstep, cr_nextNode_lockstep]
    split_ifs <;> rfl

theorem get!_of_honest {T : Type} [Inhabited T] {nodes : List (Option T)} {i : NodeID}
    {n : T} (h : HonestNode nodes i n) : (nodes[i]!).get! = n := by
  unfold HonestNode at h
  have hi : i < nodes.length := (List.getElem?_eq_some_iff.1 h).1
  rw [getElem!_pos nodes i hi]
  rw [List.getElem?_eq_getElem hi] at h
  simp only [Option.some.injEq] at h
  rw [h]; rfl

theorem honest_unique {T : Type} {nodes : List (Option T)} {i : NodeID} {n m : T}
    (h1 : HonestNode nodes i n) (h2 : HonestNode nodes i m) : n = m := by
  unfold HonestNode at h1 h2
  rw [h1] at h2; exact Option.some.inj (Option.some.inj h2)

theorem ast_honest (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st : JState Private) (i : NodeID)
    (n : JoinProgram2Sum.X2 LMNode CRNode) (h : HonestNode st.nodes i n) :
    HonestNode (astOf codec st).nodes i (mk n.first n.second) := by
  have hi : i < st.nodes.length := (List.getElem?_eq_some_iff.1 h).1
  unfold HonestNode at h ⊢
  rw [List.getElem?_eq_getElem (by rw [astOf_nodes_length]; exact hi)]
  rw [List.getElem?_eq_getElem hi] at h
  simp only [Option.some.injEq] at h
  simp only [astOf, ProofBuilder.semiInterpretStateExtra, ProofBuilder.semiInterpretNodes,
    Dafny.Seq.getElem_gen]
  split <;> simp_all [refn, mergeNode]

theorem ast_honest_inv (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st : JState Private) (i : NodeID)
    (m : AbstractCore.Node) (h : HonestNode (astOf codec st).nodes i m) :
    ∃ n, HonestNode st.nodes i n ∧ m = mk n.first n.second := by
  have hi : i < st.nodes.length := by
    have := (List.getElem?_eq_some_iff.1 h).1; rw [astOf_nodes_length] at this; exact this
  unfold HonestNode at h ⊢
  rw [List.getElem?_eq_getElem (by rw [astOf_nodes_length]; exact hi)] at h
  rw [List.getElem?_eq_getElem hi]
  simp only [Option.some.injEq] at h
  simp only [astOf, ProofBuilder.semiInterpretStateExtra, ProofBuilder.semiInterpretNodes,
    Dafny.Seq.getElem_gen] at h
  revert h
  split
  · next n hn => intro h; exact ⟨n, by simp only [Option.some.injEq]; exact hn, by simp_all [refn, mergeNode]⟩
  · intro h; cases h

theorem ast_get! (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st : JState Private) (i : NodeID)
    (n : JoinProgram2Sum.X2 LMNode CRNode) (h : HonestNode st.nodes i n) :
    ((astOf codec st).nodes[i]!).get! = mk n.first n.second :=
  get!_of_honest (ast_honest codec st i n h)

theorem honest_state1_inv {st : JState Private} {i : NodeID} {x : LMNode}
    (h : HonestNode (AbstractProtocol2Sum.state1 st).nodes i x) :
    ∃ n, HonestNode st.nodes i n ∧ x = n.first := by
  have hi : i < st.nodes.length := by
    have := (List.getElem?_eq_some_iff.1 h).1; simpa [AbstractProtocol2Sum.state1] using this
  unfold HonestNode at h ⊢
  rw [List.getElem?_eq_getElem (by simpa [AbstractProtocol2Sum.state1] using hi)] at h
  rw [List.getElem?_eq_getElem hi]
  simp only [Option.some.injEq] at h
  simp only [AbstractProtocol2Sum.state1, AbstractProtocol2Sum.nodes1,
    Dafny.Seq.getElem_gen] at h
  revert h
  split
  · next n hn => intro h; exact ⟨n, by simp only [Option.some.injEq]; exact hn, by simp_all⟩
  · intro h; cases h

def l1Of (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) :
    EnumeratedNetwork.LocalTransition Nonce → EnumeratedNetwork.LocalTransition Nonce
  | .interrupt => .interrupt
  | .timeout t => .timeout t
  | .message created src msg presigs =>
    match codec.dec msg with
    | some (.first _) => .message created src msg presigs
    | _ => .interrupt

theorem lockstep1_local (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (dest : NodeID)
    (c : JoinProgram2Sum.X2 LogManagerAPI.Context CoreReqAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    AbstractProtocol2Sum.lockstep1 codec (.local_ dest c l) = .local_ dest c.first (l1Of codec l) := by
  cases l with
  | interrupt => rfl
  | timeout t => rfl
  | message created src msg presigs =>
    simp only [AbstractProtocol2Sum.lockstep1, l1Of]
    rcases codec.dec msg with _ | (m | m) <;> rfl

theorem l1Of_timeout (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (l : EnumeratedNetwork.LocalTransition Nonce) :
    (match l1Of codec l with | .timeout _ => True | _ => False) ↔
      (match l with | .timeout _ => True | _ => False) := by
  cases l with
  | interrupt => simp [l1Of]
  | timeout t => simp [l1Of]
  | message created src msg presigs =>
    simp only [l1Of]; rcases codec.dec msg with _ | (m | m) <;> simp

theorem l1Of_event (crypto : Cryptosystem Nonce) (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (dest : NodeID) (c : LogManagerAPI.Context) (cc : CoreAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (msg : Runtime.Message) (sigs : List Signature)
    (h : EnumeratedNetwork.transitionEvent crypto (.local_ dest c (l1Of codec l)) = .message msg sigs) :
    (∃ created src presigs m, l = .message created src msg presigs ∧
      codec.dec msg = some (.first m)) ∧
    EnumeratedNetwork.transitionEvent crypto (.local_ dest cc l) = .message msg sigs := by
  cases l with
  | interrupt => simp [l1Of, EnumeratedNetwork.transitionEvent] at h
  | timeout t => simp [l1Of, EnumeratedNetwork.transitionEvent] at h
  | message created src msg' presigs =>
    simp only [l1Of] at h
    rcases hd : codec.dec msg' with _ | (m | m) <;> rw [hd] at h <;>
      simp [EnumeratedNetwork.transitionEvent] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨created, src, presigs, m, rfl, hd⟩, rfl⟩

theorem asker_ticks (lm : LMNode) (cr : CRNode) (cq : CRQuery)
    (hho : cq.holding () = decide (cr.held.size > 0))
    (hin : cq.initial () = decide (AbstractCoreReq.Initial cr))
    (cctx : CoreAPI.Context)
    (hx : lm.awake = cr.awake ∧ (cr.awake = false →
      AbstractLogManager.Initial lm ∧ AbstractCoreReq.Initial cr))
    (hni : mk lm cr ≠ AbstractCore.initNode)
    (hask : cctx.behind = true ∨ cr.held.size > 0) :
    AbstractLogManager.Ticks lm (lmCtx cq cctx) := by
  have haw : lm.awake = true := by
    cases h : cr.awake
    · exact absurd ((mk_eq_initNode lm cr).2 (hx.2 h)) hni
    · rw [hx.1, h]
  refine ⟨haw, ?_⟩
  simp only [lmCtx, hho, hin, decide_eq_true_eq]
  rcases hask with hb | hh
  · right; right
    exact ⟨hb, fun ⟨h1, h2⟩ => hni ((mk_eq_initNode lm cr).2 ⟨h2, h1⟩)⟩
  · exact Or.inl hh

def l2Of (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) :
    EnumeratedNetwork.LocalTransition Nonce → EnumeratedNetwork.LocalTransition Nonce
  | .interrupt => .interrupt
  | .timeout t => .timeout t
  | .message created src msg presigs =>
    match codec.dec msg with
    | some (.second _) => .message created src msg presigs
    | _ => .interrupt

theorem tr2_eq (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (dest : NodeID)
    (c : JoinProgram2Sum.X2 LogManagerAPI.Context CoreReqAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (a : AbstractCoreReq.ExtraTransition) :
    tr2Of codec dest c l a = { base := .local_ dest c.second (l2Of codec l), abs := a } := by
  cases l with
  | interrupt => rfl
  | timeout t => rfl
  | message created src msg presigs =>
    simp only [tr2Of, AbstractProtocol2Sum.lockstep2, l2Of]
    rcases codec.dec msg with _ | (m | m) <;> rfl

theorem lockstep2_local (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (dest : NodeID)
    (c : JoinProgram2Sum.X2 LogManagerAPI.Context CoreReqAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    AbstractProtocol2Sum.lockstep2 codec (.local_ dest c l) =
      .local_ dest c.second (l2Of codec l) := by
  cases l with
  | interrupt => rfl
  | timeout t => rfl
  | message created src msg presigs =>
    simp only [AbstractProtocol2Sum.lockstep2, l2Of]
    rcases codec.dec msg with _ | (m | m) <;> rfl

theorem live_of_honest {T : Type} [Inhabited T] {nodes : List (Option T)} {i : NodeID} {n : T}
    (h : HonestNode nodes i n) : i < nodes.length ∧ nodes[i]!.isSome = true := by
  have hi := (List.getElem?_eq_some_iff.1 h).1
  refine ⟨hi, ?_⟩
  rw [getElem!_pos nodes i hi]
  unfold HonestNode at h; rw [List.getElem?_eq_getElem hi] at h
  simp only [Option.some.injEq] at h; rw [h]; rfl

structure LMReadings (lp : AbstractLogManager.PrivateCall Private)
    (codec1 : Codec.Bytes LogManagerAPI.Message) (priv : Private) : Prop where
  fetch : ∀ msg, lp.fetch msg = AbstractLogManager.fetchOf codec1 msg
  decision : ∀ msg, lp.decision msg = AbstractLogManager.decisionOf codec1 msg
  stablemsg : ∀ msg, lp.stablemsg msg = AbstractLogManager.stableOf codec1 msg
  ckvote : ∀ msg sigs, (lp.ckvote priv msg sigs).isSome = true →
    ∃ voter craw, codec1.dec msg = some (.checkpoint voter craw)

theorem lmReadings_of {lp : AbstractLogManager.PrivateCall Private}
    {codec1 : Codec.Bytes LogManagerAPI.Message} {st1 : AbstractLogManager.State Private}
    {id : NodeID} {evt : Event} {lm : LMNode} {lq : LMQuery}
    (hh : HonestNode st1.nodes id lm)
    (hq : AbstractLogManager.QueryValid lp codec1 st1 id evt lq) :
    LMReadings lp codec1 st1.extra.priv := by
  unfold AbstractLogManager.QueryValid at hq
  rw [ifHonest_of hh] at hq
  obtain ⟨-, -, hf, -, hck, hd, hs⟩ := hq
  exact ⟨hf, hd, hs, hck⟩

theorem LMReadings.fetch_excl {lp : AbstractLogManager.PrivateCall Private}
    {codec1 : Codec.Bytes LogManagerAPI.Message} {priv : Private}
    (h : LMReadings lp codec1 priv) {msg : Runtime.Message} {f : NodeID × SeqNum}
    (hf : lp.fetch msg = some f) :
    lp.decision msg = none ∧ lp.stablemsg msg = none := by
  rw [h.fetch] at hf
  rw [h.decision, h.stablemsg]
  unfold AbstractLogManager.fetchOf at hf
  unfold AbstractLogManager.decisionOf AbstractLogManager.stableOf
  split at hf
  · next a n heq => rw [heq]; exact ⟨rfl, rfl⟩
  · cases hf

theorem LMReadings.ckvote_excl {lp : AbstractLogManager.PrivateCall Private}
    {codec1 : Codec.Bytes LogManagerAPI.Message} {priv : Private}
    (h : LMReadings lp codec1 priv) {msg : Runtime.Message} {sigs : List Signature}
    (hv : (lp.ckvote priv msg sigs).isSome = true) : lp.stablemsg msg = none := by
  obtain ⟨v, c, hc⟩ := h.ckvote msg sigs hv
  rw [h.stablemsg]; unfold AbstractLogManager.stableOf; rw [hc]

theorem staleAsker_stable {lp : AbstractLogManager.PrivateCall Private}
    {codec1 : Codec.Bytes LogManagerAPI.Message} {priv : Private}
    (h : LMReadings lp codec1 priv) (size : NodeID) (node : LMNode) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) (a : NodeID)
    (hs : AbstractLogManager.staleAsker lp priv size node id (.message msg sigs) = some a) :
    lp.stablemsg msg = none := by
  unfold AbstractLogManager.staleAsker at hs
  dsimp only at hs
  split_ifs at hs with h1 h2
  · obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 h1.1
    exact (h.fetch_excl hf).2
  · exact h.ckvote_excl h2.1

theorem tr1_eq (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (dest : NodeID)
    (c : JoinProgram2Sum.X2 LogManagerAPI.Context CoreReqAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (a : AbstractLogManager.ExtraTransition Private) :
    tr1Of codec dest c l a = { base := .local_ dest c.first (l1Of codec l), abs := a } := by
  simp only [tr1Of, lockstep1_local]

theorem next_tick (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st : JState Private) (abs) (qy) :
    nextOf pc crypto codec st { base := .global .tick, abs := abs } qy =
      if (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).Tickp st then
        { st with time := st.time + 1 } else st := by
  simp only [nextOf, ProofBuilder.next, ProofBuilder.restrictTransition]
  by_cases h : (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).Tickp st
  · simp only [h, not_true_eq_false, and_false, ↓reduceIte]; rfl
  · simp only [h, not_false_eq_true, and_self, ↓reduceIte]

theorem next_dead (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st : JState Private) (dest : NodeID)
    (cctx : CoreAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce) (abs)
    (hd : ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)) :
    nextOf pc crypto codec st { base := .local_ dest cctx l, abs := abs } none = st := by
  have hno1 : ¬ ∃ n, HonestNode (AbstractProtocol2Sum.state1 st).nodes dest n := by
    rintro ⟨n, hn⟩
    obtain ⟨h1, h2⟩ := live_of_honest hn
    apply hd
    refine ⟨by simpa [AbstractProtocol2Sum.state1] using h1, ?_⟩
    simp only [AbstractProtocol2Sum.state1, AbstractProtocol2Sum.nodes1_getElem!] at h2
    simpa using h2
  have hno2 : ¬ ∃ n, HonestNode (AbstractProtocol2Sum.state2 st).nodes dest n := by
    rintro ⟨n, hn⟩
    obtain ⟨h1, h2⟩ := live_of_honest hn
    apply hd
    refine ⟨by simpa [AbstractProtocol2Sum.state2] using h1, ?_⟩
    simp only [AbstractProtocol2Sum.state2, AbstractProtocol2Sum.nodes2_getElem!] at h2
    simpa using h2
  obtain ⟨sst, sdl, stm, sex, snd⟩ := st
  simp only [nextOf, ProofBuilder.next, ProofBuilder.restrictTransition]
  simp only [Bool.false_eq_true, false_and, ↓reduceIte]
  congr 1
  · simp only [LogServiceJoin.coreSpec, AbstractProtocol2Sum.spec, AbstractProtocol2Sum.extra,
      AbstractProtocol2Sum.transition1, AbstractProtocol2Sum.transition2,
      AbstractLogManager.spec, AbstractCoreReq.spec, ProofBuilder.Vertex.build,
      AbstractProtocol2Sum.wrapTransition, hd, ↓reduceIte,
      lockstep1_local, lockstep2_local, AbstractLogManager.nextBase, AbstractCoreReq.nextBase]
    simp only [AbstractProtocol2Sum.state1, AbstractProtocol2Sum.state2] at hno1 hno2
    simp only [AbstractProtocol2Sum.state1, AbstractProtocol2Sum.state2, hno1, hno2,
      not_false_eq_true, ↓reduceIte]
  · apply List.ext_getElem
    · exact nextNodes_length _ _ _
    · intro i h1 h2
      simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
      rcases hsn : snd[i] with _ | n
      · rfl
      · have hi : i ≠ dest := by
          rintro rfl
          apply hd
          refine ⟨h2, ?_⟩
          show snd[i]!.isSome = true
          rw [getElem!_pos snd i h2, hsn]; rfl
        simp only [Option.some.injEq]
        simp only [LogServiceJoin.coreSpec, AbstractProtocol2Sum.spec, AbstractProtocol2Sum.node,
          AbstractProtocol2Sum.transition1, AbstractProtocol2Sum.transition2,
          AbstractLogManager.spec, AbstractCoreReq.spec, ProofBuilder.Vertex.build,
          AbstractProtocol2Sum.wrapTransition, hd, ↓reduceIte,
          lockstep1_local, lockstep2_local, AbstractLogManager.nextNode,
          AbstractCoreReq.nextNode, hi, ↓reduceIte]

theorem lm_nextBase_local (pcall : AbstractLogManager.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec1 : Codec.Bytes LogManagerAPI.Message)
    (st1 : AbstractLogManager.State Private) (tr : AbstractLogManager.Transition Private Nonce)
    (dest : NodeID) (ctx : LogManagerAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l) (n : LMNode) (hn : HonestNode st1.nodes dest n) :
    let e := AbstractLogManager.nextBase pcall crypto codec1 st1 tr
    e.params = st1.extra.params ∧
    e.clocks = AbstractLogManager.nextClocks st1 tr ∧
    e.fetchreach = AbstractLogManager.nextFetchreach pcall crypto codec1 st1 tr ∧
    e.decreach = AbstractLogManager.nextDecreach pcall crypto codec1 st1 tr ∧
    e.stablereach = AbstractLogManager.nextStablereach pcall crypto codec1 st1 tr := by
  intro e
  have : ∃ node, HonestNode st1.nodes dest node := ⟨n, hn⟩
  simp only [e, AbstractLogManager.nextBase, hb, this, not_true_eq_false, ↓reduceIte]
  exact ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem cr_nextBase_local (pcall : AbstractCoreReq.PrivateCall)
    (crypto : Cryptosystem Nonce) (codec2 : Codec.Bytes CoreReqAPI.Message)
    (st2 : AbstractCoreReq.State) (tr : AbstractCoreReq.Transition Nonce)
    (dest : NodeID) (ctx : CoreReqAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l) (n : CRNode) (hn : HonestNode st2.nodes dest n) :
    let e := AbstractCoreReq.nextBase pcall crypto codec2 st2 tr
    e.params = st2.extra.params ∧ e.clocks = AbstractCoreReq.nextClocks st2 tr := by
  intro e
  have : ∃ node, HonestNode st2.nodes dest node := ⟨n, hn⟩
  simp only [e, AbstractCoreReq.nextBase, hb, this, not_true_eq_false, ↓reduceIte]
  exact ⟨trivial, trivial⟩

theorem map_get_of {K V : Type} [DecidableEq K] (m : Dafny.Map K V) (k : K) (h : k ∈ m) (v : V)
    (hv : m.get? k = some v) : m.get k h = v := by
  have := Dafny.Map.get_eq_get? m k h
  rw [hv] at this; exact (Option.some.inj this).symm

theorem cr_clocks_step (st2 : AbstractCoreReq.State) (dest : NodeID) (ctx : CoreReqAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : AbstractCoreReq.ExtraTransition)
    (i : NodeID) :
    let cl := AbstractCoreReq.nextClocks st2 { base := .local_ dest ctx l, abs := abs }
    let c0 := if h : i ∈ st2.extra.clocks then st2.extra.clocks.get i h else 0
    let c1 := if h : i ∈ cl then cl.get i h else 0
    c1 = c0 ∨ (i = dest ∧ ∃ t, l = .timeout t ∧ t ≤ st2.time ∧ c0 < t ∧ c1 = t) := by
  intro cl c0 c1
  cases l with
  | interrupt => exact Or.inl rfl
  | message => exact Or.inl rfl
  | timeout t =>
    by_cases hc : t ≤ st2.time ∧ (dest ∉ st2.extra.clocks ∨
        ∃ h : dest ∈ st2.extra.clocks, t > st2.extra.clocks.get dest h)
    · have hcl : cl = st2.extra.clocks.insert dest t := by
        simp only [cl, AbstractCoreReq.nextClocks, hc, and_self, ↓reduceIte]
      by_cases hi : i = dest
      · subst hi
        have h1 : c1 = t := by
          simp only [c1, hcl]
          rw [dif_pos (by simp)]
          exact map_get_of _ _ _ _ (by simp)
        rcases Nat.lt_or_ge c0 t with h2 | h2
        · exact Or.inr ⟨rfl, t, rfl, hc.1, h2, h1⟩
        · left; rw [h1]
          rcases hc.2 with h3 | ⟨h3, h4⟩
          · have e0 : c0 = 0 := by simp only [c0, h3, ↓reduceDIte]
            have := hc.1
            rw [e0] at h2 ⊢; tomega
          · have e0 : c0 = st2.extra.clocks.get _ h3 := by simp only [c0, h3, ↓reduceDIte]
            rw [e0] at h2; tomega
      · left
        have hm : (i ∈ cl) ↔ (i ∈ st2.extra.clocks) := by
          rw [hcl, Dafny.Map.mem_insert]; simp [hi]
        simp only [c1, c0]
        by_cases h0 : i ∈ st2.extra.clocks
        · rw [dif_pos (hm.2 h0), dif_pos h0]
          refine map_get_of _ _ _ _ ?_
          simp only [hcl, Dafny.Map.get?_insert_of_ne _ _ _ _ hi]
          exact Dafny.Map.get_eq_get? _ _ _
        · rw [dif_neg (fun h => h0 (hm.1 h)), dif_neg h0]
    · left
      have hcl : cl = st2.extra.clocks := by
        simp only [cl, AbstractCoreReq.nextClocks, hc, ↓reduceIte]
      simp only [c1, c0, hcl]

end CoreView
