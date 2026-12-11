import Lib4.ReplicatedLogService.IX
import Lib4.ReplicatedLogService.CoreStep

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep

namespace ReplicatedLogServiceRestriction

theorem child_next_nodes {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    (nextState wf pcall0 cparams crypto codec st tr qy).nodes.length =
      st.nodes.length ∧
    ∀ i : Nat, i < st.nodes.length →
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[i]! =
        (st.nodes[i]!).map (fun n =>
          ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce)
              wf).node' crypto codec pcall0)
            st (rTr wf pcall0 cparams crypto codec tr qy) i n) := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  refine ⟨?_, ?_⟩
  · simp [nextState, ProofBuilder.next, rTr, ProofBuilder.restrictTransition,
      ProofBuilder.nextNodes]
  intro i hi
  simp only [nextState, ProofBuilder.next, rTr,
      ProofBuilder.restrictTransition]
  simp only [Bool.false_eq_true, false_and, ↓reduceIte]
  rw [getElem!_pos _ i (by simp [ProofBuilder.nextNodes]; exact hi),
      getElem!_pos _ i hi]
  simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen]
  split <;> simp_all

theorem child_step_frame {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let ltr := lTr wf pcall0 cparams crypto codec st tr qy
    let etr := eTr wf pcall0 cparams crypto codec st tr qy
    st'.stable = st.stable ∧ st'.time = st.time ∧ st'.delay = st.delay ∧
    st'.extra.first.first =
      AbstractLog.nextBase (pcall0.first.first (logCodec codec)) crypto
      (logCodec codec) (lSt st) ltr ∧
    True ∧
    st'.extra.second =
      AbstractEpochs.nextBase (pcall0.second (epochCodec codec)) crypto
      (epochCodec codec) (eSt st) etr ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      st'.nodes[i]!.get!.first.first =
        AbstractLog.nextNode (pcall0.first.first (logCodec codec)) crypto
          (logCodec codec) (lSt st) ltr i st.nodes[i]!.get!.first.first ∧
      True ∧
      st'.nodes[i]!.get!.second =
        AbstractEpochs.nextNode (pcall0.second (epochCodec codec)) crypto
          (epochCodec codec) (eSt st) etr i st.nodes[i]!.get!.second) := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  intro st' ltr etr
  obtain ⟨e1, -, e3, e4, e5, e6⟩ := childStepLocalAuxF wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ qy dest ctx l rfl
  refine ⟨?_, ?_, ?_, e1, trivial, e3, e4, e5, fun i hi => ⟨(e6 i hi).1, trivial, (e6 i hi).2.2⟩⟩
  · simp [st', nextState, ProofBuilder.next, rTr,
        ProofBuilder.restrictTransition]
  · simp [st', nextState, ProofBuilder.next, rTr,
        ProofBuilder.restrictTransition]
  · simp [st', nextState, ProofBuilder.next, rTr,
        ProofBuilder.restrictTransition]

theorem child_step_local {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let ltr := lTr wf pcall0 cparams crypto codec st tr qy
    let mtr := mTr wf pcall0 cparams crypto codec st tr qy
    let etr := eTr wf pcall0 cparams crypto codec st tr qy
    st'.stable = st.stable ∧ st'.time = st.time ∧ st'.delay = st.delay ∧
    st'.extra.first.first =
      AbstractLog.nextBase (pcall0.first.first (logCodec codec)) crypto
      (logCodec codec) (lSt st) ltr ∧
    mergeX st'.extra.first.second =
      AbstractCore.nextBase (mpc pcall0 codec)
        crypto (coreCodec codec) (mSt st) mtr ∧
    st'.extra.second =
      AbstractEpochs.nextBase (pcall0.second (epochCodec codec)) crypto
      (epochCodec codec) (eSt st) etr ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      st'.nodes[i]!.get!.first.first =
        AbstractLog.nextNode (pcall0.first.first (logCodec codec)) crypto
          (logCodec codec) (lSt st) ltr i st.nodes[i]!.get!.first.first ∧
      CoreView.mergeNode st'.nodes[i]!.get!.first.second =
        AbstractCore.nextNode (mpc pcall0 codec)
          crypto (coreCodec codec) (mSt st) mtr i
          (CoreView.mergeNode st.nodes[i]!.get!.first.second) ∧
      st'.nodes[i]!.get!.second =
        AbstractEpochs.nextNode (pcall0.second (epochCodec codec)) crypto
          (epochCodec codec) (eSt st) etr i st.nodes[i]!.get!.second) := by
  obtain ⟨hs, ht, hd, -, -, -, -, -, -⟩ :=
    child_step_frame wf pcall0 cparams crypto codec st tr qy h1
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  intro st' ltr mtr etr
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := childStepLocalAux wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ qy dest ctx l rfl hcore
  exact ⟨hs, ht, hd, e1, e2, e3, e4, e5, e6⟩

theorem coreInvar_next {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    CoreInvar codec (nextState wf pcall0 cparams crypto codec st tr qy) :=
  coreInvar_step wf pcall0 cparams crypto codec st tr qy hcore

theorem child_step_global {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with | .global _ => True | .local_ _ _ _ => False) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.nodes = st.nodes ∧
    st'.extra.first.first.log = st.extra.first.first.log ∧
    st'.extra.first.first.vals = st.extra.first.first.vals ∧
    st'.extra.first.second = st.extra.first.second ∧
    st'.extra.second.cast = st.extra.second.cast ∧
    st'.extra.first.first = st.extra.first.first ∧
    st'.extra.second = st.extra.second := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · intro st'
    have key : st'.nodes = st.nodes ∧
        (st'.extra =
            ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce)
            wf).extra' crypto codec pcall0) st
            (rTr wf pcall0 cparams crypto codec ⟨.global g, abs⟩ qy) ∨
        st'.extra = st.extra) := by
      cases g <;> simp only [st', nextState, ProofBuilder.next, rTr,
        ProofBuilder.restrictTransition] <;> split_ifs <;> simp
    obtain ⟨hnodes, hx⟩ := key
    refine ⟨hnodes, ?_⟩
    rcases hx with hx | hx
    · rw [hx]
      simp only [cVx, childSpec, LogServiceJoin.spec, LogServiceJoin.coreSpec,
        AbstractProtocol2Sum.spec, AbstractProtocol2Sum.extra, AbstractLog.spec,
        AbstractLogManager.spec, AbstractCoreReq.spec, AbstractEpochs.spec,
        AbstractLog.nextBase_old, AbstractLogManager.nextBase, AbstractCoreReq.nextBase,
        AbstractEpochs.nextBase_old, AbstractProtocol2Sum.state1,
        AbstractProtocol2Sum.state2, AbstractProtocol2Sum.transition1,
        AbstractProtocol2Sum.transition2, AbstractProtocol2Sum.wrapTransition,
        AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2, rTr,
        ProofBuilder.restrictTransition]
      cases g <;> simp
    · rw [hx]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact h1.elim

theorem child_labels {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h3 : qy.isSome = true) :
    match tr.base, qy with
    | .local_ dest _ l, some q =>
      let ltr := lTr wf pcall0 cparams crypto codec st tr qy
      let mtr := mTr wf pcall0 cparams crypto codec st tr qy
      let etr := eTr wf pcall0 cparams crypto codec st tr qy
      let ctx := cCtx wf crypto codec tr q
      ltr = { base := .local_ dest ctx.first.first (relabel l
                    (match l with | .message _ _ msg _ => IsLogMsg codec
                                   msg | _ => True)),
              abs := tr.abs.first.first } ∧
      mtr = { base := .local_ dest ctx.first.second (coreLabel codec l),
              abs := mergeT tr.abs.first.second } ∧
      etr = { base := .local_ dest ctx.second (relabel l
                    (match l with | .message _ _ msg _ => IsEPMsg codec
                                   msg | _ => True)),
              abs := tr.abs.second }
    | _, _ => True := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h3
  simp only at h2
  have h2' :
      dest < (AbstractProtocol2OptionalBroadcast.state1 st).nodes.length ∧
      (AbstractProtocol2OptionalBroadcast.state1 st).nodes[dest]!.isSome =
        true := by
    simp only [AbstractProtocol2OptionalBroadcast.state1,
      AbstractProtocol2OptionalBroadcast.nodes1_length,
      AbstractProtocol2OptionalBroadcast.nodes1_getElem!, Option.isSome_map]
    exact h2
  have hR : (rTr wf pcall0 cparams crypto codec ⟨.local_ dest ctx l, abs⟩
      (some q)).base =
      .local_ dest (ReplicatedLogServiceImplementation.contextJ wf codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx) l := rfl
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · simp only [mTr, h2, and_self, ite_true]; rfl
  all_goals simp only [lTr, eTr, oTr, AbstractProtocol2OptionalBroadcast.transition1,
    AbstractProtocol2OptionalBroadcast.transition2]
  all_goals rw [hR]
  on_goal 1 => rw [wrap_honest _ _ _ _ _ h2, lockstep2_local]
  on_goal 2 => rw [wrap_honest _ _ _ _ _ h2, lockstep1_local,
      wrap_honest _ _ _ _ _ h2', lockstep1_local]
  all_goals congr 2
  all_goals
    cases l with
    | interrupt => simp only [relabel_interrupt]
    | timeout t => simp only [relabel_timeout]
    | message created src msg presigs =>
      simp only [IsLogMsg, IsEPMsg,
        AbstractProtocol2OptionalBroadcast.codec1,
        AbstractProtocol2OptionalBroadcast.decode1, SumCodec2Example.decode1]
      obtain ⟨u, hu⟩ : ∃ u, codec.dec msg = u := ⟨_, rfl⟩
      rcases u with _ | ((y | y) | y) <;>
        simp [hu, relabel_true, relabel_false]

theorem child_labels_le {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h3 : qy.isSome = true) :
    match tr.base, qy with
    | .local_ dest _ l, some q =>
      let ltr := lTr wf pcall0 cparams crypto codec st tr qy
      let etr := eTr wf pcall0 cparams crypto codec st tr qy
      let ctx := cCtx wf crypto codec tr q
      ltr = { base := .local_ dest ctx.first.first (relabel l
                    (match l with | .message _ _ msg _ => IsLogMsg codec
                                   msg | _ => True)),
              abs := tr.abs.first.first } ∧
      etr = { base := .local_ dest ctx.second (relabel l
                    (match l with | .message _ _ msg _ => IsEPMsg codec
                                   msg | _ => True)),
              abs := tr.abs.second }
    | _, _ => True := by
  have h := child_labels wf pcall0 cparams crypto codec st tr qy h1 h2 h3
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h3
  exact ⟨h.1, h.2.2⟩

theorem relabel_event {C C' Nonce : Type} (crypto : Cryptosystem Nonce)
    (dest : NodeID) (ctx : C) (ctx' : C')
    (l : EnumeratedNetwork.LocalTransition Nonce) (keep : Prop) :
    EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ dest ctx' (relabel l keep)) =
      (if (match l with | .message _ _ _ _ => True | _ => False) ∧ ¬ keep then
        Runtime.Event.interrupt
      else EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ dest ctx l)) := by
  unfold relabel
  cases l with
  | message created src msg presigs =>
    by_cases hk : keep <;> simp [hk, EnumeratedNetwork.transitionEvent]
  | interrupt => simp [EnumeratedNetwork.transitionEvent]
  | timeout t => simp [EnumeratedNetwork.transitionEvent]

theorem query_children {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (hci : CoreInvar codec st := by core_invar) :
    AbstractLog.QueryValid (pcall0.first.first (logCodec codec))
      (logCodec codec) (lSt st) id evt qy.first.first ∧
    AbstractCore.QueryValid (mpc pcall0 codec)
      (coreCodec codec) (mSt st) id evt (mqy qy) ∧
    AbstractEpochs.QueryValid (pcall0.second (epochCodec codec))
      (epochCodec codec) (eSt st) id evt qy.second := by
  refine ⟨?_, core_query_valid wf pcall0 crypto codec st id evt qy h1 hci, ?_⟩ <;>
  simp only [cVx, childSpec, LogServiceJoin.spec, AbstractProtocol2Sum.spec,
    AbstractProtocol2Sum.QueryOk, AbstractLog.spec, AbstractEpochs.spec] at h1
  exacts [h1.1.1, h1.2]

theorem query_leaves {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy) :
    AbstractLogManager.QueryValid (lpc pcall0 codec)
      (AbstractProtocol2Sum.codec1 (coreCodec codec)) (lmSt st) id evt
        qy.first.second.first ∧
    AbstractCoreReq.QueryValid (cpc pcall0 codec)
      (AbstractProtocol2Sum.codec2 (coreCodec codec)) (crSt st) id evt
        qy.first.second.second := by
  simp only [cVx, childSpec, LogServiceJoin.spec, AbstractProtocol2Sum.spec,
    AbstractProtocol2Sum.QueryOk, LogServiceJoin.coreSpec] at h1
  exact ⟨h1.1.2.1, h1.1.2.2⟩

theorem query_leaf_parts {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let lq := qy.first.second.first
    let cq := qy.first.second.second
    let ln := st.nodes[id]!.get!.first.second.first
    let cn := st.nodes[id]!.get!.first.second.second
    let lc := AbstractProtocol2Sum.codec1 (coreCodec codec)
    let cc := AbstractProtocol2Sum.codec2 (coreCodec codec)
    let lp := lpc pcall0 codec
    let cp := cpc pcall0 codec
    (AbstractLogManager.LedgerQueryValid (lmSt st).extra.params.issuers
        (lmSt st).extra.params.period lq ln.ledger ∧
      AbstractLogManager.CheckpointQueryValid lp (lmSt st) id evt lq ln ∧
      (∀ msg : Runtime.Message, lp.fetch msg = AbstractLogManager.fetchOf lc msg) ∧
      (∀ (msg : Runtime.Message) (sigs : List Signature),
        (lp.ckvote (lmSt st).extra.priv msg sigs).isSome = true →
          AbstractLogManager.fetchOf lc msg = none) ∧
      (∀ (msg : Runtime.Message) (sigs : List Signature),
        (lp.ckvote (lmSt st).extra.priv msg sigs).isSome = true →
          ∃ voter craw, lc.dec msg = some (.checkpoint voter craw)) ∧
      (∀ msg : Runtime.Message, lp.decision msg = AbstractLogManager.decisionOf lc msg) ∧
      (∀ msg : Runtime.Message, lp.stablemsg msg = AbstractLogManager.stableOf lc msg)) ∧
    (AbstractCoreReq.QueryValidHelper cp (crSt st) id evt cq cn ∧
      (∀ msg : Runtime.Message, cp.relay msg = AbstractCoreReq.relayOf cc msg) ∧
      (∀ msg : Runtime.Message, cp.epochcert msg = AbstractCoreReq.epochCertOf cc msg)) := by
  intro lq cq ln cn lc cc lp cp
  obtain ⟨hL, hC⟩ := query_leaves wf pcall0 crypto codec st id evt qy h1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h2.2
  have hl : (lmSt st).nodes[id]! = some v.first.second.first := by
    rw [lmSt_getElem!, hv]; rfl
  have hc : (crSt st).nodes[id]! = some v.first.second.second := by
    rw [crSt_getElem!, hv]; rfl
  have hlen1 : id < (lmSt st).nodes.length := by rw [lmSt_length]; exact h2.1
  have hlen2 : id < (crSt st).nodes.length := by rw [crSt_length]; exact h2.1
  simp only [AbstractLogManager.QueryValid, AbstractCoreReq.QueryValid,
    ifHonest_eq_ite_get!, hl, hc, hlen1, hlen2, Option.isSome_some, and_self,
    ↓reduceIte, Option.get!_some] at hL hC
  simp only [ln, cn, hv, Option.get!_some]
  exact ⟨hL, hC⟩

theorem core_params_agree {M P1 P2 P4 : Type} (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    st.extra.first.second.first.params = st.extra.first.second.second.params := by
  apply hci.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h2.2
  refine ⟨id, v.first.second, ?_⟩
  have hv' : st.nodes[id]? = some (some v) := by
    rw [List.getElem?_eq_getElem h2.1]; rw [getElem!_pos _ id h2.1] at hv; rw [hv]
  simp [HonestNode, coreSt, AbstractProtocol2Sum.state1, AbstractProtocol2Sum.state2,
    nodes2_getElem?, nodes1_getElem?, AbstractProtocol2OptionalBroadcast.state1, hv']

theorem query_lm_ledger {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    AbstractLogManager.LedgerQueryValid (issuers st) (period st)
      qy.first.second.first st.nodes[id]!.get!.first.second.first.ledger := by
  have h := (query_leaf_parts wf pcall0 crypto codec st id evt qy h1 h2).1.1
  have hp : (lmSt st).extra.params = st.extra.first.second.second.params :=
    core_params_agree codec st id h2 hci
  rw [hp] at h
  exact h

theorem query_parts_log {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    (let node := st.nodes[id]!.get!
     let lpcall := pcall0.first.first (logCodec codec)
     AbstractLog.PrivateCallPinned lpcall (logCodec codec) (lSt st) id evt
       qy.first.first ∧
     (∀ f, f ∈ node.first.first.flags ∧ f.1 ∉ node.first.first.retired →
         f.1 ∈ node.first.first.active) ∧
     AbstractLog.SummaryCoversFlags node.first.first qy.first.first.summary ∧
     (AbstractLog.DoneInLog (lSt st) id ∧ AbstractLog.LogIsRequest (lSt st) ∧
       AbstractLog.CertifiedIsLog lpcall (lSt st) ∧
       AbstractLog.CheckCertSecure lpcall (lSt st) qy.first.first.checkCert ∧
       ∀ (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ),
         AbstractLog.NowCommitOkAt (logCodec codec) lpcall (lSt st) id evt
           (qy.first.first.nowCommit u c m) u c m) ∧
     AbstractEpochs.QueryValid (pcall0.second (epochCodec codec))
       (epochCodec codec) (eSt st) id evt qy.second) := by
  have hL : AbstractLog.QueryValid (pcall0.first.first (logCodec codec))
      (logCodec codec) (lSt st) id evt qy.first.first ∧
      AbstractEpochs.QueryValid (pcall0.second (epochCodec codec))
      (epochCodec codec) (eSt st) id evt qy.second := by
    simp only [cVx, childSpec, LogServiceJoin.spec, AbstractProtocol2Sum.spec,
      AbstractProtocol2Sum.QueryOk, AbstractLog.spec, AbstractEpochs.spec] at h1
    exact ⟨h1.1.1, h1.2⟩
  obtain ⟨hL, hE⟩ := hL
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h2.2
  have e1 : (lSt st).nodes[id]! = some v.first.first := by
    simp only [lSt, AbstractProtocol2OptionalBroadcast.state1,
      AbstractProtocol2OptionalBroadcast.nodes1_getElem!, Option.map_map, hv]
    rfl
  have hl : id < (lSt st).nodes.length := by
    simp only [lSt, AbstractProtocol2OptionalBroadcast.state1,
      AbstractProtocol2OptionalBroadcast.nodes1_length]
    exact h2.1
  simp only [AbstractLog.QueryValid, ifHonest_eq_ite_get!, hl, e1,
    Option.isSome_some, and_self, ↓reduceIte, Option.get!_some] at hL
  obtain ⟨p1, p2, p3, _, _, _, _, p8⟩ := hL
  obtain ⟨r1, r2, r3, _, _, _, _, _, r9, r10⟩ := p8
  simp only [hv, Option.get!_some]
  exact ⟨p1, p2, p3, ⟨r1, r2, r3, r9, r10⟩, hE⟩

theorem nodeViews_at_aux {P1 P2 P4 : Type} (st : State P1 P2 P4) (id : NodeID)
    (h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    NodeViews st id := by
  obtain ⟨_, hs⟩ := h
  simp
    only [NodeViews, lSt, eSt, mSt_length, mSt_getElem!, AbstractProtocol2OptionalBroadcast.state1,
    AbstractProtocol2OptionalBroadcast.state2,
      AbstractProtocol2OptionalBroadcast.nodes1_length,
    AbstractProtocol2OptionalBroadcast.nodes2_length,
    AbstractProtocol2OptionalBroadcast.nodes1_getElem!,
    AbstractProtocol2OptionalBroadcast.nodes2_getElem!, Option.map_map]
  cases hn : st.nodes[id]! with
  | none => rw [hn] at hs; simp at hs
  | some n => simp

theorem query_parts_nc {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    NodeViews st id ∧
    (let node := st.nodes[id]!.get!
     let lpcall := pcall0.first.first (logCodec codec)
     let mpcall := mpc pcall0 codec
     AbstractLog.PrivateCallPinned lpcall (logCodec codec) (lSt st) id evt
       qy.first.first ∧
     (∀ f, f ∈ node.first.first.flags ∧ f.1 ∉ node.first.first.retired →
         f.1 ∈ node.first.first.active) ∧
     AbstractLog.SummaryCoversFlags node.first.first qy.first.first.summary ∧
     (CoreInvar codec st → ∀ msg, mpcall.epochcert msg = AbstractCore.epochCertOf
         (coreCodec codec) msg) ∧
     (AbstractLog.DoneInLog (lSt st) id ∧ AbstractLog.LogIsRequest (lSt st) ∧
       AbstractLog.CertifiedIsLog lpcall (lSt st) ∧
       AbstractLog.CheckCertSecure lpcall (lSt st) qy.first.first.checkCert ∧
       ∀ (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ),
         AbstractLog.NowCommitOkAt (logCodec codec) lpcall (lSt st) id evt
           (qy.first.first.nowCommit u c m) u c m) ∧
     (CoreInvar codec st → AbstractCore.QueryValidHelper mpcall (coreCodec codec) (mSt st) id
       evt (mqy qy) (CoreView.mergeNode node.first.second)) ∧
     (CoreInvar codec st → AbstractCore.LedgerQueryValid (issuers st) (period st)
       (mqy qy) node.first.second.first.ledger) ∧
     AbstractEpochs.QueryValid (pcall0.second (epochCodec codec))
       (epochCodec codec) (eSt st) id evt qy.second) := by
  have hNV := nodeViews_at_aux st id h2
  obtain ⟨l1, l2, _, e1, e2, _⟩ := hNV
  refine ⟨nodeViews_at_aux st id h2, ?_⟩
  have hl : id < (lSt st).nodes.length ∧ (lSt st).nodes[id]!.isSome = true := by
    rw [l1, e1]; exact ⟨h2.1, rfl⟩
  have hm : id < (mSt st).nodes.length ∧ (mSt st).nodes[id]!.isSome = true := by
    rw [l2, e2]; exact ⟨h2.1, rfl⟩
  have hM : CoreInvar codec st → _ := fun hci =>
    (query_children wf pcall0 cparams crypto codec st id evt qy h1 hci).2.1
  have hL : AbstractLog.QueryValid (pcall0.first.first (logCodec codec))
      (logCodec codec) (lSt st) id evt qy.first.first ∧
      AbstractEpochs.QueryValid (pcall0.second (epochCodec codec))
      (epochCodec codec) (eSt st) id evt qy.second := by
    simp only [cVx, childSpec, LogServiceJoin.spec, AbstractProtocol2Sum.spec,
      AbstractProtocol2Sum.QueryOk, AbstractLog.spec, AbstractEpochs.spec] at h1
    exact ⟨h1.1.1, h1.2⟩
  obtain ⟨hL, hE⟩ := hL
  simp only [AbstractLog.QueryValid, ifHonest_eq_ite_get!, hl, and_self,
      ↓reduceIte] at hL
  simp only [AbstractCore.queryValid_eq, hm, and_self, ↓reduceDIte] at hM
  rw [e1, Option.get!_some] at hL
  have hmg :
      (mSt st).nodes[id]!.get hm.2 = CoreView.mergeNode st.nodes[id]!.get!.first.second := by
    simp only [e2, Option.get_some]
  rw [hmg] at hM
  obtain ⟨p1, p2, p3, _, _, _, _, p8⟩ := hL
  refine ⟨p1, p2, p3, fun hci => (hM hci).2.2.1, ?_, fun hci => (hM hci).1,
    fun hci => (hM hci).1.2.2.2.2.2.2.2.2.2.2.2.2.1, hE⟩
  obtain ⟨r1, r2, r3, _, _, _, _, _, r9, r10⟩ := p8
  exact ⟨r1, r2, r3, r9, r10⟩

theorem query_parts_m {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    NodeViews st id ∧
    (let node := st.nodes[id]!.get!
     let lpcall := pcall0.first.first (logCodec codec)
     let mpcall := mpc pcall0 codec
     AbstractLog.PrivateCallPinned lpcall (logCodec codec) (lSt st) id evt
       qy.first.first ∧
     (∀ f, f ∈ node.first.first.flags ∧ f.1 ∉ node.first.first.retired →
         f.1 ∈ node.first.first.active) ∧
     AbstractLog.SummaryCoversFlags node.first.first qy.first.first.summary ∧
     (∀ msg, mpcall.epochcert msg = AbstractCore.epochCertOf
         (coreCodec codec) msg) ∧
     (AbstractLog.DoneInLog (lSt st) id ∧ AbstractLog.LogIsRequest (lSt st) ∧
       AbstractLog.CertifiedIsLog lpcall (lSt st) ∧
       AbstractLog.CheckCertSecure lpcall (lSt st) qy.first.first.checkCert ∧
       ∀ (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ),
         AbstractLog.NowCommitOkAt (logCodec codec) lpcall (lSt st) id evt
           (qy.first.first.nowCommit u c m) u c m) ∧
     AbstractCore.QueryValidHelper mpcall (coreCodec codec) (mSt st) id
       evt (mqy qy) (CoreView.mergeNode node.first.second) ∧
     AbstractCore.LedgerQueryValid (issuers st) (period st)
       (mqy qy) node.first.second.first.ledger ∧
     AbstractEpochs.QueryValid (pcall0.second (epochCodec codec))
       (epochCodec codec) (eSt st) id evt qy.second) := by
  obtain ⟨a, b1, b2, b3, b4, b5, b6, b7, b8⟩ :=
    query_parts_nc wf pcall0 cparams crypto codec st id evt qy h1 h2
  exact ⟨a, b1, b2, b3, b4 hci, b5, b6 hci, b7 hci, b8⟩

theorem query_parts {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    NodeViews st id ∧
    (let node := st.nodes[id]!.get!
     let lpcall := pcall0.first.first (logCodec codec)
     let cp := cpc pcall0 codec
     AbstractLog.PrivateCallPinned lpcall (logCodec codec) (lSt st) id evt
       qy.first.first ∧
     (∀ f, f ∈ node.first.first.flags ∧ f.1 ∉ node.first.first.retired →
         f.1 ∈ node.first.first.active) ∧
     AbstractLog.SummaryCoversFlags node.first.first qy.first.first.summary ∧
     (∀ msg, cp.epochcert msg = AbstractCoreReq.epochCertOf
         (AbstractProtocol2Sum.codec2 (coreCodec codec)) msg) ∧
     (AbstractLog.DoneInLog (lSt st) id ∧ AbstractLog.LogIsRequest (lSt st) ∧
       AbstractLog.CertifiedIsLog lpcall (lSt st) ∧
       AbstractLog.CheckCertSecure lpcall (lSt st) qy.first.first.checkCert ∧
       ∀ (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ),
         AbstractLog.NowCommitOkAt (logCodec codec) lpcall (lSt st) id evt
           (qy.first.first.nowCommit u c m) u c m) ∧
     AbstractCoreReq.QueryValidHelper cp (crSt st) id evt qy.first.second.second
       node.first.second.second ∧
     AbstractLogManager.LedgerQueryValid (issuers st) (period st)
       qy.first.second.first node.first.second.first.ledger ∧
     AbstractEpochs.QueryValid (pcall0.second (epochCodec codec))
       (epochCodec codec) (eSt st) id evt qy.second) := by
  obtain ⟨a, b1, b2, b3, -, b5, -, -, b8⟩ :=
    query_parts_nc wf pcall0 cparams crypto codec st id evt qy h1 h2
  have hlp := query_leaf_parts wf pcall0 crypto codec st id evt qy h1 h2
  exact ⟨a, b1, b2, b3, hlp.2.2.2, b5, hlp.2.1,
    query_lm_ledger wf pcall0 crypto codec st id evt qy h1 h2 hci, b8⟩

theorem query_low_win {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    qy.first.second.first.low () = st.nodes[id]!.get!.first.second.first.ledger.low ∧
    qy.first.second.first.window () = st.extra.first.second.second.params.window := by
  obtain ⟨hlow, -, -, -, hwin, -⟩ :=
    (query_leaf_parts wf pcall0 crypto codec st id evt qy h1 h2).1.2.1
  exact ⟨hlow, hwin.trans (congrArg (·.window) (core_params_agree codec st id h2 hci))⟩

theorem nodeViews_at {P1 P2 P4 : Type} (st : State P1 P2 P4) (id : NodeID)
    (h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    NodeViews st id :=
  nodeViews_at_aux st id h

theorem pure_query_clauses_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    (∀ n e k c, qy.first.first.checkCert n e k c () =
      certX (pcall0.first.first (logCodec codec))
        st.extra.first.first.priv n e k c) ∧
    (let epcall := pcall0.second (epochCodec codec)
     ∀ (cp cp' : EpochMultiviewAPI.CheckPayloadAtQ) (e : Nat) (pf : ViewProof),
       epcall.Check st.extra.second.priv cp e pf ∧
         (∀ (e0 : Nat) (pay : Runtime.Message), cp e0 pay () = true →
             cp' e0 pay () = true) →
       epcall.Check st.extra.second.priv cp' e pf) ∧
    (let epcall := pcall0.second (epochCodec codec)
     ∀ cp : EpochMultiviewAPI.CheckPayloadAtQ,
       epcall.Check st.extra.second.priv cp 0 ByteArray.empty) := by
  obtain ⟨hv, hpin, -, -, -, -, -, -, hep⟩ :=
      query_parts_nc wf pcall0 cparams crypto codec st id evt qy h1 h2
  obtain ⟨-, -, hl, -, -, he⟩ := hv
  have hc : id < (eSt st).nodes.length ∧ (eSt st).nodes[id]!.isSome = true := by
    rw [he, hl]; exact ⟨h2.1, rfl⟩
  unfold AbstractEpochs.QueryValid at hep
  rw [ifHonest_eq_ite_get!] at hep
  split at hep
  swap; · exact absurd hc ‹_›
  obtain ⟨-, -, -, -, hmono, hzero, -⟩ := hep
  refine ⟨fun n e k c => hpin.2.2.1 n e k c, fun cp cp' e pf h =>
    hmono cp cp' e pf h, fun cp => hzero cp⟩

theorem checkSummary_is_state_aux {P1 P2 : Type} (log : LogAPI.Query)
    (mc : CoreAPI.Query)
    (lpcall : AbstractLog.PrivateCall P1) (priv : P1)
    (mpcall : AbstractCore.PrivateCall P2) (mpriv : P2)
    (h : ∀ n e k c, log.checkCert n e k c () = certX lpcall priv n e k c)
    (hm : ∀ num cert, (mc.checkCheckpoint num cert ()).isSome =
        (mpcall.ckcheck mpriv num cert).isSome) (w : Nat) (hw : mc.window () = w) :
    ∀ (e0 : Nat) (pay : Runtime.Message),
      ReplicatedLogServiceImplementation.checkSummary log mc e0 pay () =
        stateCP lpcall priv mpcall mpriv w e0 pay () := by
  intro e0 pay
  unfold ReplicatedLogServiceImplementation.checkSummary stateCP
  dsimp only
  cases hd : SummaryCodec.decode pay with
  | none => simp [RuntimeLibrary.futureFalse]
  | some s =>
    simp only [ReplicatedLogServiceImplementation.entriesCheck,
      Option.isSome_some, true_and, Option.get!_some, h, hm, hw]
    rw [Bool.decide_and]
    congr 1
    apply decide_eq_decide.mpr
    constructor
    · intro hh i hi
      have := hh i hi
      rw [getElem!_pos s.entries i hi]; exact this
    · intro hh i hi
      have := hh i hi
      rw [getElem!_pos s.entries i hi] at this; exact this

theorem checkSummary_is_state {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    ∀ (e0 : Nat) (pay : Runtime.Message),
      ReplicatedLogServiceImplementation.checkSummary qy.first.first
        (mqy qy) e0 pay () =
        stateCP (pcall0.first.first (logCodec codec)) st.extra.first.first.priv
          (mpc pcall0 codec)
          st.extra.first.second.first.priv st.extra.first.second.second.params.window e0 pay
          () := by
  have hq := query_parts_m wf pcall0 cparams crypto codec st id evt qy h1 h2
  have hck := hq.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
  have hwin : qy.first.second.first.window () = st.extra.first.second.second.params.window :=
    hq.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1
  exact checkSummary_is_state_aux _ _ _ _ _ _
    (pure_query_clauses_aux wf pcall0 cparams crypto codec st id evt qy h1 h2).1
      (fun num cert => by
        rw [hck num cert]; simp only [AbstractCore.ckAt, Option.isSome_map]; rfl) _ hwin

theorem ep_qv_aux {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let node := st.nodes[id]!.get!.second
    let pcall := pcall0.second (epochCodec codec)
    (∀ e : Nat, (qy.second.voted e = true ↔ e ∈ node.voted)) ∧
    (∀ bound : Nat, qy.second.maxVoted bound =
        AbstractEpochs.maxVotedOf node bound) ∧
    (∀ cp e pf, (qy.second.checkEpoch cp e pf () = true ↔
        pcall.Check st.extra.second.priv cp e pf)) ∧
    (∀ e pf, qy.second.merge e pf = AbstractEpochs.mergeOf pcall
        st.extra.second.priv e pf) ∧
    AbstractEpochs.CheckMonotonicInPayload pcall st.extra.second.priv ∧
    AbstractEpochs.CheckEpochZero pcall st.extra.second.priv ∧
    AbstractEpochs.CheckSecure pcall (eSt st) ∧
    ∀ cp, AbstractEpochs.NowCertificateOkAt (epochCodec codec) pcall
      (eSt st) id evt node cp (qy.second.nowCertificate cp) := by
  obtain ⟨hv, -, -, -, -, -, -, -, hep⟩ :=
    query_parts_nc wf pcall0 cparams crypto codec st id evt qy h1 h2
  obtain ⟨-, -, hl, -, -, he⟩ := hv
  have hc : id < (eSt st).nodes.length ∧ (eSt st).nodes[id]!.isSome = true := by
    rw [he, hl]; exact ⟨h2.1, rfl⟩
  unfold AbstractEpochs.QueryValid at hep
  rw [ifHonest_eq_ite_get!] at hep
  split at hep
  swap; · exact absurd hc ‹_›
  rw [he, Option.get!_some] at hep
  obtain ⟨a, b, c, d, e, f, -, -, i⟩ := hep
  exact ⟨a, b, c, d, e, f, i⟩

theorem step_checks_pointwise_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    let lpcall := pcall0.first.first (logCodec codec)
    let epcall := pcall0.second (epochCodec codec)
    (∀ (e0 : Nat) (p : ViewProof), edgeCheckEpoch qy e0 p () =
        stateCE epcall st.extra.second.priv lpcall st.extra.first.first.priv
          (mpc pcall0 codec)
          st.extra.first.second.first.priv st.extra.first.second.second.params.window e0 p ()) ∧
    (∀ (e0 : Nat) (p : ViewProof),
      edgeMerge qy e0 p = stateMerge epcall st.extra.second.priv e0 p) ∧
    (∀ (e0 : Nat) (p : ViewProof), edgeCheckW qy e0 p () =
        stateCEW epcall st.extra.second.priv lpcall st.extra.first.first.priv
          (mpc pcall0 codec)
          st.extra.first.second.first.priv st.extra.first.second.second.params.window e0 p ()) ∧
    (∀ (e0 : Nat) (p : ViewProof),
      edgeMergeW qy e0 p = stateMergeW epcall st.extra.second.priv
        st.extra.first.second.second.params.window e0 p) := by
  have hq := query_parts_m wf pcall0 cparams crypto codec st id evt qy h1 h2
  have hck := hq.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold AbstractCore.CheckpointQueryValid at hck; leaf_norm at hck
  obtain ⟨-, -, hce, hm, hmono, -, -⟩ :=
      ep_qv_aux wf pcall0 cparams crypto codec st id evt qy h1 h2
  have hcs :=
      checkSummary_is_state wf pcall0 cparams crypto codec st id evt qy h1 h2
  have h1' : ∀ (e0 : Nat) (p : ViewProof),
      edgeCheckEpoch qy e0 p () = stateCE (pcall0.second (epochCodec codec))
        st.extra.second.priv
        (pcall0.first.first (logCodec codec)) st.extra.first.first.priv
          (mpc pcall0 codec)
        st.extra.first.second.first.priv st.extra.first.second.second.params.window e0 p () := by
    intro e0 p
    simp only [edgeCheckEpoch, stateCE]
    rw [Bool.eq_iff_iff, hce, decide_eq_true_iff]
    constructor
    · intro h; exact hmono _ _ _ _ ⟨h, fun e1 pay hp => by rw [← hcs]; exact hp⟩
    · intro h; exact hmono _ _ _ _ ⟨h, fun e1 pay hp => by rw [hcs]; exact hp⟩
  refine ⟨h1', fun e0 p => hm e0 p, fun e0 p => ?_, fun e0 p => ?_⟩
  · simp only [edgeCheckW, ReplicatedLogServiceImplementation.checkWithin,
        stateCEW]
    cases hp : RuntimeLibrary.unpackPair p with
    | none => simp [RuntimeLibrary.futureFalse]
    | some pv =>
      simp only [Option.isSome_some, Option.get!_some, true_and]
      rw [h1', hck.2.2.2.1]
      simp only [stateCE, Bool.decide_and, Bool.decide_eq_true, AbstractCore.ckAt,
        Option.isSome_map]
  · simp only [edgeMergeW, ReplicatedLogServiceImplementation.mergeWithin,
        stateMergeW, edgeMerge]
    rw [hck.2.2.2.2.1]
    cases hp : RuntimeLibrary.unpackPair p with
    | none => simp
    | some pv =>
      simp only [Option.isNone_some, Option.get!_some, hm,
          Bool.false_eq_true, ↓reduceIte]
      split <;> rename_i hmo
      · simp only [hmo, Option.isNone_none, ↓reduceIte]
      · simp only [hmo, Option.isNone_some, ↓reduceIte, Option.get!_some,
            Bool.false_eq_true]

theorem step_checks_pointwise {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    let lpcall := pcall0.first.first (logCodec codec)
    let epcall := pcall0.second (epochCodec codec)
    (∀ (e0 : Nat) (p : ViewProof), edgeCheckEpoch qy e0 p () =
        stateCE epcall st.extra.second.priv lpcall st.extra.first.first.priv
          (mpc pcall0 codec)
          st.extra.first.second.first.priv st.extra.first.second.second.params.window e0 p ()) ∧
    (∀ (e0 : Nat) (p : ViewProof),
      edgeMerge qy e0 p = stateMerge epcall st.extra.second.priv e0 p) ∧
    (∀ (e0 : Nat) (p : ViewProof), edgeCheckW qy e0 p () =
        stateCEW epcall st.extra.second.priv lpcall st.extra.first.first.priv
          (mpc pcall0 codec)
          st.extra.first.second.first.priv st.extra.first.second.second.params.window e0 p ()) ∧
    (∀ (e0 : Nat) (p : ViewProof),
      edgeMergeW qy e0 p = stateMergeW epcall st.extra.second.priv
        st.extra.first.second.second.params.window e0 p) :=
  step_checks_pointwise_aux wf pcall0 cparams crypto codec st id evt qy h1 h2

theorem unseal_is (check : ViewProof → RuntimeLibrary.FutureOption
        ProtocolDefinitions.Value) (p : ViewProof) :
    ReplicatedLogServiceImplementation.unseal_ check p () =
      (ReplicatedLogServiceImplementation.batchUnseal (fun q => check q ())
        p).map some :=
  ReplicatedLogServiceImplementation.unseal_eq check p

theorem mapM_mono {α β : Type} (u u' : α → Option β)
    (hm : ∀ q, (u q).isSome = true → u' q = u q) :
    ∀ (ps : List α) (vs : List β), ps.mapM u = some vs →
      ps.mapM u' = some vs := by
  intro ps
  induction ps with
  | nil => intro vs h; simpa using h
  | cons p ps ih =>
    intro vs h
    rcases hp : u p with _ | a
    · simp [hp] at h
    rcases hps : ps.mapM u with _ | bs
    · simp [hp, hps] at h
    have h' : a :: bs = vs := by simpa [hp, hps] using h
    subst h'
    have hp' : u' p = some a := by rw [hm p (by rw [hp]; rfl), hp]
    simp [hp', ih bs hps]

theorem batchUnseal_mono (u u' : ViewProof → Option ProtocolDefinitions.Value)
    (hm : ∀ q, (u q).isSome = true → u' q = u q) (p : ViewProof)
    (v : ProtocolDefinitions.Value)
    (h : ReplicatedLogServiceImplementation.batchUnseal u p = some v) :
    ReplicatedLogServiceImplementation.batchUnseal u' p = some v := by
  unfold ReplicatedLogServiceImplementation.batchUnseal at h ⊢
  by_cases hb : ClientValueCodec.isBatch p = true
  · rw [ite_eq_left hb] at h ⊢
    rcases hmu : (ClientValueCodec.unpackList p).mapM u with _ | vs
    · simp [hmu] at h
    rw [mapM_mono u u' hm _ _ hmu]
    rw [hmu] at h
    exact h
  · rw [ite_eq_right hb] at h ⊢
    rw [hm p (by rw [h]; rfl)]; exact h

theorem mapM_of_all {α β : Type} (u : α → Option β) (l : List (β × α))
    (h : ∀ r ∈ l, u r.2 = some r.1) :
    (l.map (·.2)).mapM u = some (l.map (·.1)) := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    simp only [List.map_cons, List.mapM_cons, h r (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

theorem batchUnseal_batchOf (u : ViewProof → Option ProtocolDefinitions.Value)
    (hv : ProtocolDefinitions.Value × ViewProof × CoreAPI.Key)
    (rest : List (ProtocolDefinitions.Value × ViewProof × CoreAPI.Key))
    (h : ∀ r ∈ hv :: rest, u r.2.1 = some r.1 ∧
      ClientValueCodec.isBatch r.2.1 = false) :
    ReplicatedLogServiceImplementation.batchUnseal u
        (ReplicatedLogServiceImplementation.batchOf hv rest).2 =
      some (ReplicatedLogServiceImplementation.batchOf hv rest).1 := by
  unfold ReplicatedLogServiceImplementation.batchOf
  split
  · obtain ⟨h1, h2⟩ := h hv (List.mem_cons_self ..)
    rw [ReplicatedLogServiceImplementation.batchUnseal, h2]
    exact h1
  · rw [ReplicatedLogServiceImplementation.batchUnseal,
      ClientValueCodec.isBatch_packList, ite_eq_left rfl,
      ClientValueCodec.unpackList_packList]
    have := mapM_of_all u ((hv :: rest).map (fun r => (r.1, r.2.1)))
      (fun r hr => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
        exact (h x hx).1)
    simp only [List.map_map, List.map_cons, Function.comp_def] at this
    simp only at this ⊢
    rw [this]
    rfl

theorem edge_checks_are_state {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (qy : Query) (chk : ReplicatedLogServiceAPI.CheckQ)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    let lpcall := pcall0.first.first (logCodec codec)
    let mpcall := mpc pcall0 codec
    let epcall := pcall0.second (epochCodec codec)
    AbstractLog.ChecksEquivalent (edgeUnseal chk) (edgeCheckW qy) (edgeMergeW qy)
      (stateU chk)
      (stateCEW epcall st.extra.second.priv lpcall st.extra.first.first.priv
          mpcall st.extra.first.second.first.priv st.extra.first.second.second.params.window)
      (stateMergeW epcall st.extra.second.priv
          st.extra.first.second.second.params.window) := by
  intro lpcall mpcall epcall
  obtain ⟨-, -, hp3, hp4⟩ :=
      step_checks_pointwise_aux wf pcall0 cparams crypto codec st
      id evt qy h1 h2
  refine ⟨?_, hp3, hp4⟩
  intro p
  show ReplicatedLogServiceImplementation.unseal_ chk p () = _
  rw [unseal_is]
  rfl

theorem rls_c_logCodec_is_aux {M : Type} (codec : Codec.Bytes (Message M))
    (m : Runtime.Message) :
    ((logCodec codec).dec m).isSome = true ↔ IsLogMsg codec m := by
  simp only [logCodec_dec, IsLogMsg]
  rcases codec.dec m with _ | ((y | y) | y) <;> simp

theorem fetchedDecision_facts {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (log : LogAPI.Query) (d : SeqNum × ViewValue)
    (h : ReplicatedLogServiceImplementation.fetchedDecision codec evt
        log = some d) : (∃ msg sigs, evt = .message msg sigs) ∧
    ∃ depoch cert, log.checkCert d.1 depoch 1 cert () = some d.2 := by
  simp only [ReplicatedLogServiceImplementation.fetchedDecision,
    ReplicatedLogServiceImplementation.fetched,
      ReplicatedLogServiceImplementation.clientMessage] at h
  cases evt with
  | interrupt => simp at h
  | timeout t => simp at h
  | message msg sigs =>
    refine ⟨⟨msg, sigs, rfl⟩, ?_⟩
    simp only at h
    split at h
    next fv hfv =>
      simp only [Option.some.injEq] at h
      subst h
      split at hfv
      next num depoch dcert _ =>
        split at hfv
        next cert _ =>
          split at hfv
          next vv hv =>
            simp only [Option.some.injEq] at hfv
            subst hfv
            exact ⟨depoch, cert, hv⟩
          · simp at hfv
        · simp at hfv
      · simp at hfv
    · simp at h

theorem rls_c_fetched_is_state {M P1 : Type} (codec : Codec.Bytes (Message M))
    (evt : Event)
    (log : LogAPI.Query) (lpcall : AbstractLog.PrivateCall P1) (lp : P1)
    (h : ∀ n e k c, log.checkCert n e k c () = certX lpcall lp n e k c) :
    ReplicatedLogServiceImplementation.fetchedDecision codec evt log =
      stateFetched lpcall lp codec evt := by
  unfold ReplicatedLogServiceImplementation.fetchedDecision
    ReplicatedLogServiceImplementation.fetched stateFetched
  cases ReplicatedLogServiceImplementation.clientMessage codec evt with
  | none => rfl
  | some m =>
    rcases m with m | m <;> cases m <;> try rfl
    rename_i num depoch dcert
    simp only
    cases ProtocolDefinitions.decodeValueCertificate dcert with
    | none => rfl
    | some cert =>
      simp only [h]
      rcases hx : certX lpcall lp num depoch 1 cert with _ | v <;> simp [hx]

theorem rls_c_log_msg_not_client {M : Type} (codec : Codec.Bytes (Message M))
    (msg : Runtime.Message) (sigs : List Signature) (h : IsLogMsg codec msg) :
    ReplicatedLogServiceImplementation.clientMessage codec (.message msg sigs) =
      none := by
  simp only [IsLogMsg] at h
  simp only [ReplicatedLogServiceImplementation.clientMessage]
  revert h
  rcases codec.dec msg with _ | ((y | y) | y) <;> simp

theorem rls_c_record_held (xn : ExecutionLedger.Ledger)
    (d : ExecutionLedger.Decision)
    (h : d.isSome = true → d.get!.1 ∈ xn.log ∨ d.get!.1 < xn.low) :
    ExecutionLedger.record xn d = xn := by
  unfold ExecutionLedger.record
  rw [LeafStep.ite_false_c]
  intro hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨hs, hge⟩, hn⟩ := hc
  rcases h hs with hm | hlt
  · rw [(Dafny.Map.mem_iff_contains _ _).mp hm] at hn; exact Bool.noConfusion hn
  · exact absurd hge (Nat.not_le_of_lt hlt)

theorem rls_c_recorded_of {Private : Type}
    (pcall : LedgerLogService.PrivateCall Private)
    (ast : LedgerLogService.State Private) (id : NodeID)
    (evt : Event) (chk : ReplicatedLogServiceAPI.CheckQ) (dv : SeqNum × ViewValue)
    (hd : pcall.decision ast.extra.priv id evt chk = some dv) :
    LedgerLogService.recorded pcall ast id evt chk =
      (if Dafny.IMap.Mem ast.extra.log dv.1 ∧ (ast.extra.log dv.1).get! = dv.2 then some dv
       else none) := by
  have key : ∀ (o : Option ViewValue) (h : o.isSome = true),
      o.get h = o.get! := by
    intro o h; cases o
    · simp at h
    · rfl
  unfold LedgerLogService.recorded
  simp only [hd]
  by_cases hm : Dafny.IMap.Mem ast.extra.log dv.1 ∧
      (ast.extra.log dv.1).get! = dv.2
  · rw [LeafStep.ite_true_c hm, LeafStep.ite_true_c ⟨hm.1, by exact (key _ hm.1).trans hm.2⟩]
  · rw [LeafStep.ite_false_c hm, LeafStep.ite_false_c (fun ⟨h, e⟩ => hm ⟨h, by
      rw [← e]; exact (key _ h).symm⟩)]

theorem rls_c_recorded_none {Private : Type}
    (pcall : LedgerLogService.PrivateCall Private)
    (ast : LedgerLogService.State Private) (id : NodeID)
    (evt : Event) (chk : ReplicatedLogServiceAPI.CheckQ)
    (hd : pcall.decision ast.extra.priv id evt chk = none) :
    LedgerLogService.recorded pcall ast id evt chk = none := by
  unfold LedgerLogService.recorded
  simp only [hd]

theorem rls_c_retired_commit_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : InvarHelper wf pcall0 codec st)
    (h4 : RetiredMsg (pcall0.first.first (logCodec codec)) (lSt st) id evt) :
    let lpcall := pcall0.first.first (logCodec codec)
    match evt with
    | .message msg _ =>
      let n := (lpcall.slotx msg).get!
      n < st.nodes[id]!.get!.first.second.first.ledger.low ∧
      IsLogMsg codec msg ∧
      (∀ (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ),
        (qy.first.first.nowCommit u c m).isSome = true →
          (qy.first.first.nowCommit u c m).get!.1 = n) ∧
      (∀ (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ),
        (AbstractLog.commitAt lpcall st.extra.first.first.priv id evt u c
            m).isSome = true →
        (AbstractLog.commitAt lpcall st.extra.first.first.priv id evt u
            c m).get!.1 = n)
    | _ => True := by
  intro lpcall
  obtain ⟨_, ⟨⟨_, pc2, _⟩, _, _, _, p5, _⟩⟩ :=
    query_parts wf pcall0 cparams crypto codec st id evt qy h1 h2
  obtain ⟨_, _, hNH⟩ := nodes_honest st
  have hRB : RetiredBelow st := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1
  obtain ⟨_, _, hkey⟩ :=
      logNode_clauses wf pcall0 cparams crypto codec st id evt qy h1 h2
  obtain ⟨_, _, _, _, hnc⟩ := p5
  rcases evt with _ | _ | ⟨msg, sigs⟩
  · exact h4.2.2.elim
  · exact h4.2.2.elim
  · obtain ⟨_, _, hs, hr⟩ := h4
    simp only
    rw [(hNH id h2).1] at hr
    refine ⟨hRB id _ ⟨h2.1, h2.2, hr⟩, ?_, ?_, ?_⟩
    · rw [hkey msg] at hs
      simp only [logKey] at hs
      apply (rls_c_logCodec_is_aux codec msg).mp
      revert hs; cases (logCodec codec).dec msg <;> simp
    · intro u c m hsome
      have e := (hnc u c m).1 hsome
      simp only at e
      simp only [lpcall, e, Option.get!_some]
    · intro u c m hsome
      have e := pc2 u c m msg sigs hsome
      simp only [lpcall, AbstractLog.commitAt] at hsome ⊢
      simp only [e, Option.get!_some]
      rfl

theorem rls_c_decision_is_state_live_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (qy : Query) (chk : ReplicatedLogServiceAPI.CheckQ)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : InvarHelper wf pcall0 codec st)
    (h4 : ¬ RetiredMsg (pcall0.first.first (logCodec codec)) (lSt st) id evt) :
    let xn := st.nodes[id]!.get!.first.second.first.ledger
    let apcall := interpretPrivateCall wf pcall0 codec
    let ast := aState wf codec st
    let d := ReplicatedLogServiceRestriction.decision codec evt qy chk
    ExecutionLedger.record xn d = ExecutionLedger.record xn
        (LedgerLogService.recorded apcall ast id evt chk) ∧
    (d.isSome = true → Dafny.IMap.Mem st.extra.first.first.log d.get!.1 ∧
        d.get!.2 = (st.extra.first.first.log d.get!.1).get!) ∧
    ((match evt with | .message _ _ => False | _ => True) →
        d.isNone = true) := by
  intro xn apcall ast d
  obtain ⟨hNV, ⟨pc1, _, pc3, _⟩, _, _, _, p5, _, _, _⟩ :=
    query_parts wf pcall0 cparams crypto codec st id evt qy h1 h2
  obtain ⟨pDone, _, pCert, pSec, pNow⟩ := p5
  replace pDone := (AbstractLog.doneInLog_iff _ _).1 pDone
  have hEq :=
      edge_checks_are_state wf pcall0 cparams crypto codec st id evt qy chk h1 h2
  obtain ⟨_, _, _, e1, _, _⟩ := hNV
  have hidL : id < (lSt st).nodes.length ∧
      (lSt st).nodes[id]!.isSome = true := by
    obtain ⟨⟨hl, _, _⟩, _, _⟩ := nodes_honest st
    rw [e1, hl]; exact ⟨h2.1, rfl⟩
  have hdoneL :
      (lSt st).nodes[id]!.get!.done = st.nodes[id]!.get!.first.first.done := by
    rw [e1, Option.get!_some]
  obtain ⟨n0, hn⟩ := (AbstractLog.nowCommitOkAt_iff _ _ _ _ _ _ _ _ _).1
    (pNow (edgeUnseal chk) (edgeCheckW qy) (edgeMergeW qy))
  obtain ⟨n1, _, _, n4⟩ := hn h4
  obtain ⟨_, _, hLC, _⟩ := hn h4
  have hNO := (h3.2.2.2.1 id h2).2
  have hds : apcall.decision ast.extra.priv id evt chk =
      stateDecision pcall0 codec (interpretPrivate st) id evt chk := rfl
  have hlog : ast.extra.log = st.extra.first.first.log := rfl
  have hF : ReplicatedLogServiceImplementation.fetchedDecision codec evt
      qy.first.first = stateFetched (pcall0.first.first (logCodec codec))
        st.extra.first.first.priv codec evt :=
    rls_c_fetched_is_state codec evt qy.first.first _ _ pc3
  have hFin : ∀ x, ReplicatedLogServiceImplementation.fetchedDecision codec evt
      qy.first.first = some x → Dafny.IMap.Mem st.extra.first.first.log x.1 ∧
        x.2 = (st.extra.first.first.log x.1).get! := by
    intro x hx
    obtain ⟨_, depoch, cert, hck⟩ :=
        fetchedDecision_facts codec evt qy.first.first x hx
    have hsec := pSec x.1 depoch 1 cert (by rw [hck]; rfl)
    rw [hck] at hsec
    obtain ⟨hc1, _, _, _⟩ := hsec
    obtain ⟨a, b, _⟩ := pCert x.1 depoch _ (hc1 rfl)
    exact ⟨a, b⟩
  have hdin : d.isSome = true →
      Dafny.IMap.Mem st.extra.first.first.log d.get!.1 ∧
        d.get!.2 = (st.extra.first.first.log d.get!.1).get! := by
    intro hs
    by_cases h0 : (decision0 qy chk).isSome = true
    · have : d = decision0 qy chk := by simp only [d,
                                     ReplicatedLogServiceRestriction.decision,
                                     h0, ↓reduceIte]
      rw [this]; exact hLC h0
    · simp only [d, ReplicatedLogServiceRestriction.decision, h0,
          Bool.false_eq_true, ↓reduceIte] at hs ⊢
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
      rw [hx]; exact hFin x hx
  have hRec : ∀ r, d = r → apcall.decision ast.extra.priv id evt chk = r →
      ExecutionLedger.record xn d = ExecutionLedger.record xn
          (LedgerLogService.recorded apcall ast id evt chk) := by
    intro r hdr hdsr
    cases r with
    | none => rw [rls_c_recorded_none _ _ _ _ _ hdsr, hdr]
    | some dv =>
      rw [rls_c_recorded_of _ _ _ _ _ dv hdsr, hlog]
      have := hdin (by rw [hdr]; rfl)
      rw [hdr] at this
      simp only [Option.get!_some] at this
      rw [LeafStep.ite_true_c ⟨this.1, this.2.symm⟩, hdr]
  have hnc : ∀ msg sigs, evt = .message msg sigs → ¬ IsLogMsg codec msg →
      (decision0 qy chk).isSome = false := by
    intro msg sigs he hl
    cases h : (decision0 qy chk).isSome
    · rfl
    · have := (n1 h).2
      rw [he] at this
      exact absurd ((rls_c_logCodec_is_aux codec msg).mp this) hl
  refine ⟨?_, hdin, ?_⟩
  · rcases evt with _ | t | ⟨msg, sigs⟩
    · have h0 : (decision0 qy chk).isSome = false := by
        cases h : (decision0 qy chk).isSome
        · rfl
        · exact (n0 h).elim
      have hd : d = ReplicatedLogServiceImplementation.fetchedDecision codec
          .interrupt qy.first.first := by
        simp only [d, ReplicatedLogServiceRestriction.decision, h0,
            Bool.false_eq_true, ↓reduceIte]
      refine hRec _ hd ?_
      rw [hds, hF]
      simp [stateDecision, stateFetched,
          ReplicatedLogServiceImplementation.clientMessage]
    · have h0 : (decision0 qy chk).isSome = false := by
        cases h : (decision0 qy chk).isSome
        · rfl
        · exact (n0 h).elim
      have hd : d = ReplicatedLogServiceImplementation.fetchedDecision codec
          (.timeout t) qy.first.first := by
        simp only [d, ReplicatedLogServiceRestriction.decision, h0,
            Bool.false_eq_true, ↓reduceIte]
      refine hRec _ hd ?_
      rw [hds, hF]
      simp [stateDecision, stateFetched,
          ReplicatedLogServiceImplementation.clientMessage]
    · by_cases hL : IsLogMsg codec msg
      ·
        have hcm : AbstractLog.commitAt (pcall0.first.first (logCodec codec))
            st.extra.first.first.priv id
            (.message msg sigs) (edgeUnseal chk) (edgeCheckW qy)
              (edgeMergeW qy) =
            AbstractLog.commitAt (pcall0.first.first (logCodec codec))
              st.extra.first.first.priv id
            (.message msg sigs)
              (stateU chk)
            (stateCEW (pcall0.second (epochCodec codec)) st.extra.second.priv
              (pcall0.first.first (logCodec codec)) st.extra.first.first.priv
                (mpc pcall0 codec)
                st.extra.first.second.first.priv st.extra.first.second.second.params.window)
            (stateMergeW (pcall0.second (epochCodec codec)) st.extra.second.priv
                st.extra.first.second.second.params.window) :=
          pc1 _ _ _ _ _ _ msg sigs hEq
        have hfs : stateFetched (pcall0.first.first (logCodec codec))
            st.extra.first.first.priv codec (.message msg sigs) = none := by
          simp only [stateFetched, rls_c_log_msg_not_client codec msg sigs hL]
        have hdsv : stateDecision pcall0 codec (interpretPrivate st) id
            (.message msg sigs) chk =
            AbstractLog.commitAt (pcall0.first.first (logCodec codec))
              st.extra.first.first.priv id
            (.message msg sigs) (edgeUnseal chk) (edgeCheckW qy)
              (edgeMergeW qy) := by
          rw [hcm]
          simp only [stateDecision, interpretPrivate, hL, ↓reduceIte]
          generalize AbstractLog.commitAt _ _ _ _ _ _ _ = x
          cases x
          · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte];
                exact hfs
          · simp
        by_cases h0 : (decision0 qy chk).isSome = true
        · have hr := (n1 h0).1
          have hd : d = decision0 qy chk := by simp only [d,
                                            ReplicatedLogServiceRestriction.decision,
                                                      h0, ↓reduceIte]
          refine hRec _ hd ?_
          rw [hds, hdsv]; exact hr
        · have hd : d = none := by
            simp only [d, ReplicatedLogServiceRestriction.decision, h0,
                Bool.false_eq_true, ↓reduceIte, hF, hfs]
          rw [hd, rls_c_record_held xn none (fun h => by simp at h)]
          rcases hdr :
              apcall.decision ast.extra.priv id (.message msg sigs) chk with _ | dv
          · rw [rls_c_recorded_none _ _ _ _ _ hdr, rls_c_record_held xn none
                (fun h => by simp at h)]
          · symm
            rw [rls_c_recorded_of _ _ _ _ _ dv hdr]
            rw [hds, hdsv] at hdr
            have hdr' :
                AbstractLog.commitAt (pcall0.first.first (logCodec codec))
                (lSt st).extra.priv id
                (.message msg sigs) (edgeUnseal chk) (edgeCheckW qy)
                  (edgeMergeW qy) = some dv := hdr
            have hin : dv.1 ∈ st.nodes[id]!.get!.first.first.done := by
              by_contra hnd
              apply h0
              refine n4 ⟨hidL.1, hidL.2, by rw [hdr']; rfl, ?_⟩
              rw [hdr', hdoneL]; exact hnd
            have := hNO dv.1 hin
            split_ifs
            · exact rls_c_record_held _ _ (fun _ => this)
            · exact rls_c_record_held xn none (fun h => by simp at h)
      · have h0 := hnc msg sigs rfl hL
        have hd : d = ReplicatedLogServiceImplementation.fetchedDecision codec
            (.message msg sigs) qy.first.first := by
          simp only [d, ReplicatedLogServiceRestriction.decision, h0,
              Bool.false_eq_true, ↓reduceIte]
        refine hRec _ hd ?_
        rw [hds, hF]
        simp [stateDecision, interpretPrivate, hL]
  · intro hn
    rcases evt with _ | t | ⟨msg, sigs⟩
    all_goals first
      | exact hn.elim
      | (have h0 : (decision0 qy chk).isSome = false := by
           cases h : (decision0 qy chk).isSome
           · rfl
           · exact (n0 h).elim
         simp only [d, ReplicatedLogServiceRestriction.decision, h0,
             Bool.false_eq_true, ↓reduceIte]
         simp [ReplicatedLogServiceImplementation.fetchedDecision,
           ReplicatedLogServiceImplementation.fetched,
           ReplicatedLogServiceImplementation.clientMessage])

theorem decision_is_state {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (qy : Query) (chk : ReplicatedLogServiceAPI.CheckQ)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : InvarHelper wf pcall0 codec st) :
    let xn := st.nodes[id]!.get!.first.second.first.ledger
    let apcall := interpretPrivateCall wf pcall0 codec
    let ast := aState wf codec st
    let d := ReplicatedLogServiceRestriction.decision codec evt qy chk
    ExecutionLedger.record xn d = ExecutionLedger.record xn
        (LedgerLogService.recorded apcall ast id evt chk) ∧
    (d.isSome = true ∧ d.get!.1 ≥ xn.low →
      Dafny.IMap.Mem st.extra.first.first.log d.get!.1 ∧
        d.get!.2 = (st.extra.first.first.log d.get!.1).get!) ∧
    ((match evt with | .message _ _ => False | _ => True) →
        d.isNone = true) := by
  intro xn apcall ast d
  by_cases hret :
      RetiredMsg (pcall0.first.first (logCodec codec)) (lSt st) id evt
  swap
  · obtain ⟨a1, a2, a3⟩ :=
      rls_c_decision_is_state_live_aux wf pcall0 cparams crypto codec st id
      evt qy chk h1 h2 h3 hret
    refine ⟨a1, fun h => a2 h.1, fun h => a3 ?_⟩
    revert h; rcases evt with _ | _ | _ <;> exact fun x => x
  have hRC := rls_c_retired_commit_aux wf pcall0 cparams crypto codec st id evt
      qy h1 h2 h3 hret
  obtain ⟨_, ⟨_, _, pc3, _⟩, _⟩ :=
      query_parts wf pcall0 cparams crypto codec st id evt qy h1 h2
  have hF : ReplicatedLogServiceImplementation.fetchedDecision codec evt
      qy.first.first = stateFetched (pcall0.first.first (logCodec codec))
        st.extra.first.first.priv codec evt :=
    rls_c_fetched_is_state codec evt qy.first.first _ _ pc3
  rcases evt with _ | t | ⟨msg, sigs⟩
  · exact hret.2.2.elim
  · exact hret.2.2.elim
  simp only at hRC
  obtain ⟨hlow, hL, hnc, hca⟩ := hRC
  have hfs : stateFetched (pcall0.first.first (logCodec codec))
      st.extra.first.first.priv codec (.message msg sigs) = none := by
    simp only [stateFetched, rls_c_log_msg_not_client codec msg sigs hL]
  have hd : d.isSome = true →
      d.get!.1 = ((pcall0.first.first (logCodec codec)).slotx msg).get! := by
    intro hs
    by_cases h0 : (decision0 qy chk).isSome = true
    · have : d = decision0 qy chk := by simp only [d,
                                     ReplicatedLogServiceRestriction.decision,
                                     h0, ↓reduceIte]
      rw [this]; exact hnc _ _ _ h0
    · simp only [d, ReplicatedLogServiceRestriction.decision, h0,
          Bool.false_eq_true, ↓reduceIte, hF, hfs] at hs
      simp at hs
  have hds : apcall.decision ast.extra.priv id (.message msg sigs) chk =
      AbstractLog.commitAt (pcall0.first.first (logCodec codec))
        st.extra.first.first.priv id (.message msg sigs)
        (stateU chk)
        (stateCEW (pcall0.second (epochCodec codec)) st.extra.second.priv
          (pcall0.first.first (logCodec codec))
          st.extra.first.first.priv (mpc pcall0 codec)
            st.extra.first.second.first.priv st.extra.first.second.second.params.window)
        (stateMergeW (pcall0.second (epochCodec codec)) st.extra.second.priv
            st.extra.first.second.second.params.window) := by
    show stateDecision pcall0 codec (interpretPrivate st) id
        (.message msg sigs) chk = _
    simp only [stateDecision, interpretPrivate, hL, ↓reduceIte]
    generalize AbstractLog.commitAt _ _ _ _ _ _ _ = x
    cases x
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; exact hfs
    · simp
  unfold SeqNum at *
  refine ⟨?_, ?_, fun h => h.elim⟩
  · rw [rls_c_record_held xn d (fun hs => Or.inr (by rw [hd hs]; exact hlow))]
    rcases hdr :
        apcall.decision ast.extra.priv id (.message msg sigs) chk with _ | dv
    · rw [rls_c_recorded_none _ _ _ _ _ hdr, rls_c_record_held xn none
          (fun h => by simp at h)]
    · rw [rls_c_recorded_of _ _ _ _ _ dv hdr]
      have h1' := hca _ _ _ (by rw [← hds, hdr]; rfl)
      rw [← hds, hdr] at h1'
      simp only [Option.get!_some] at h1'
      split_ifs
      · exact (rls_c_record_held _ _ (fun _ => Or.inr
            (by simp only [Option.get!_some]; rw [h1']; exact hlow))).symm
      · exact (rls_c_record_held xn none (fun h => by simp at h)).symm
  · rintro ⟨hs, hge⟩
    rw [hd hs] at hge
    exact absurd hlow (Nat.not_lt_of_le hge)

theorem stepCheck_local {P1 P2 P4 Nonce : Type} (dest : NodeID)
    (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P1 P2 P4) :
    stepCheck (⟨.local_ dest ctx l, abs⟩ : Transition P1 P2 P4 Nonce) =
      ctx.checkRequest := rfl

theorem stepCtx_local {M P1 P2 P4 Nonce : Type} (dest : NodeID)
    (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P1 P2 P4) :
    stepCtx (M := M) (⟨.local_ dest ctx l, abs⟩ : Transition P1 P2 P4 Nonce) =
      ctx := rfl

theorem cCtx_shape {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P1 P2 P4 Nonce) (qy : Query)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let c := cCtx wf crypto codec tr qy
    c.first.first.unseal_ = edgeUnseal (stepCheck tr) ∧
    c.first.first.checkEpoch = edgeCheckW qy ∧
    c.first.first.merge = edgeMergeW qy ∧
    c.first.second.record = decision codec evt qy (stepCheck tr) ∧
    c.first.second.run =
      (match evt with | .message _ _ => true | _ => false) ∧
    c.first.second.wellformed = wf ∧
    (match tr.base with
     | .local_ _ ctx _ => c.first.second.snapshot = ctx.snapshot
     | .global _ => True) ∧
    c.first.second.stable = stepStable codec evt qy (stepCheck tr) ∧
    c.first.first.low = qy.first.second.first.low () := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  simp only [cCtx]
  delta ReplicatedLogServiceImplementation.contextHelper
  simp only [edgeUnseal, edgeCheckW, edgeCheckEpoch, edgeMergeW, edgeMerge,
    decision, decision0, stepStable, stepCheck]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> trivial

theorem cCtx_certified {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P1 P2 P4 Nonce) (qy : Query)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    (cCtx wf crypto codec tr qy).first.second.certified =
      stepCertified codec (EnumeratedNetwork.transitionEvent crypto tr.base) qy
        (stepCheck tr) := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  simp only [cCtx]
  delta ReplicatedLogServiceImplementation.contextHelper
  simp only [edgeUnseal, edgeCheckW, edgeCheckEpoch, edgeMergeW, edgeMerge,
    stepStable, stepCertified, stepCheck]
  rfl

theorem higherCert_ge (a b : Option (SeqNum × Runtime.Message)) :
    (a.isSome = true →
      (ReplicatedLogServiceImplementation.higherCert a b).isSome = true ∧
      (ReplicatedLogServiceImplementation.higherCert a b).get!.1 ≥ a.get!.1) ∧
    (b.isSome = true →
      (ReplicatedLogServiceImplementation.higherCert a b).isSome = true ∧
      (ReplicatedLogServiceImplementation.higherCert a b).get!.1 ≥ b.get!.1) := by
  unfold ReplicatedLogServiceImplementation.higherCert
  cases a with
  | none => simp
  | some x =>
    cases b with
    | none => simp
    | some y =>
      by_cases hxy : x.1 ≥ y.1
      · simp [hxy]
      · simp only [Option.isSome_some, Option.isNone_some,
          Option.get!_some, Bool.false_or,
          Bool.true_and, decide_eq_true_eq, hxy, ↓reduceIte, le_refl,
            and_true, forall_const]
        exact ⟨trivial, by unfold SeqNum at *; omega⟩

theorem higherCert_cases (a b : Option (SeqNum × Runtime.Message))
    (c : SeqNum × Runtime.Message)
    (h : ReplicatedLogServiceImplementation.higherCert a b = some c) :
    a = some c ∨ b = some c := by
  unfold ReplicatedLogServiceImplementation.higherCert at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

theorem certifiedOf_cases (mc : CoreAPI.Query) (om : Option SummaryCodec.Merged)
    (ent : Option (SeqNum × Nat × ViewProof))
    (stable : Option (SeqNum × Runtime.Message × Runtime.Message))
    (c : SeqNum × Runtime.Message)
    (h : ReplicatedLogServiceImplementation.certifiedOf mc om ent stable =
      some c) :
    (stable.isSome = true ∧ c = (stable.get!.1, stable.get!.2.1)) ∨
    (om.isSome = true ∧ om.get!.low > mc.wm () ∧
      c = (om.get!.low, om.get!.lowcert)) ∨
    (ent.isSome = true ∧
      ReplicatedLogServiceImplementation.packedCK ent.get!.2.2 = some c ∧
      c.1 > mc.wm ()) := by
  unfold ReplicatedLogServiceImplementation.certifiedOf at h
  dsimp only at h
  rcases higherCert_cases _ _ c h with h12 | h3
  · rcases higherCert_cases _ _ c h12 with h1 | h2
    · left
      cases stable with
      | none => simp at h1
      | some s =>
        simp only [Option.map_some, Option.some.injEq] at h1
        exact ⟨rfl, by rw [← h1]; rfl⟩
    · right; left
      by_cases hc : (om.isSome && decide (om.get!.low > mc.wm ())) = true
      · rw [if_pos hc] at h2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨hc.1, hc.2, (Option.some.inj h2).symm⟩
      · rw [if_neg hc] at h2; simp at h2
  · right; right
    by_cases he : ent.isSome = true
    · simp only [he, ↓reduceIte] at h3
      by_cases hp : ((ReplicatedLogServiceImplementation.packedCK ent.get!.2.2).isSome &&
          decide ((ReplicatedLogServiceImplementation.packedCK ent.get!.2.2).get!.1 >
            mc.wm ())) = true
      · rw [if_pos hp] at h3
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        refine ⟨he, h3, ?_⟩
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hp.1
        rw [hk] at h3 hp
        rw [← Option.some.inj h3]
        simpa using hp.2
      · rw [if_neg hp] at h3; simp at h3
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h3
      simp at h3

theorem certifiedOf_ge (mc : CoreAPI.Query) (om : Option SummaryCodec.Merged)
    (ent : Option (SeqNum × Nat × ViewProof))
    (stable : Option (SeqNum × Runtime.Message × Runtime.Message)) :
    let c := ReplicatedLogServiceImplementation.certifiedOf mc om ent stable
    (stable.isSome = true → c.isSome = true ∧ c.get!.1 ≥ stable.get!.1) ∧
    (om.isSome = true ∧ om.get!.low > mc.wm () →
      c.isSome = true ∧ c.get!.1 ≥ om.get!.low) ∧
    (∀ k, ent.isSome = true →
      ReplicatedLogServiceImplementation.packedCK ent.get!.2.2 = some k →
      k.1 > mc.wm () → c.isSome = true ∧ c.get!.1 ≥ k.1) := by
  intro c
  simp only [c, ReplicatedLogServiceImplementation.certifiedOf]
  generalize hc1 : stable.map (fun s => (s.1, s.2.1)) = c1
  generalize hc2 : (if om.isSome && decide (om.get!.low > mc.wm ()) then
      some (om.get!.low, om.get!.lowcert) else none) = c2
  generalize hc3 : (if (if ent.isSome then
          ReplicatedLogServiceImplementation.packedCK ent.get!.2.2 else none).isSome &&
        decide ((if ent.isSome then
          ReplicatedLogServiceImplementation.packedCK ent.get!.2.2 else none).get!.1 >
            mc.wm ()) then
      (if ent.isSome then
          ReplicatedLogServiceImplementation.packedCK ent.get!.2.2 else none) else none) = c3
  have outer := higherCert_ge (ReplicatedLogServiceImplementation.higherCert c1 c2) c3
  have inner := higherCert_ge c1 c2
  refine ⟨fun hs => ?_, fun ha => ?_, fun k he hk hkw => ?_⟩
  · obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp hs
    have e1 : c1 = some (s.1, s.2.1) := by rw [← hc1, hs']; rfl
    have i := inner.1 (by rw [e1]; rfl)
    have o := outer.1 i.1
    have g : c1.get!.1 = s.1 := by rw [e1]; rfl
    rw [hs', Option.get!_some]
    exact ⟨o.1, by have := i.2; have := o.2; unfold SeqNum at *; omega⟩
  · have e2 : c2 = some (om.get!.low, om.get!.lowcert) := by
      rw [← hc2, if_pos (by simp [ha.1, ha.2])]
    have i := inner.2 (by rw [e2]; rfl)
    have o := outer.1 i.1
    have g : c2.get!.1 = om.get!.low := by rw [e2]; rfl
    exact ⟨o.1, by have := i.2; have := o.2; unfold SeqNum at *; omega⟩
  · have e3 : c3 = some k := by
      rw [← hc3]; simp [he, hk, hkw]
    have o := outer.2 (by rw [e3]; rfl)
    have g : c3.get!.1 = k.1 := by rw [e3]; rfl
    exact ⟨o.1, by have := o.2; unfold SeqNum at *; omega⟩

theorem cCtx_shape_fe {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P1 P2 P4 Nonce) (qy : Query)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let c := cCtx wf crypto codec tr qy
    c.first.second.incoming = (stepCtx (M := M) tr).incoming ∧
    c.first.second.readRequest = (stepCtx (M := M) tr).readRequest ∧
    c.first.second.expected = stepExpected wf codec evt qy (stepCheck tr) := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  simp only [cCtx]
  delta ReplicatedLogServiceImplementation.contextHelper
  simp only [stepExpected, decision, decision0, edgeUnseal, edgeCheckW,
    edgeCheckEpoch, edgeMergeW, edgeMerge, stepCtx, stepCheck]
  refine ⟨?_, ?_, ?_⟩ <;> trivial

theorem within_unseal (checkCert : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue)
    (u : LogAPI.UnsealQ) (c0 : EpochMultiviewAPI.CheckEpochQ)
    (ck : CoreAPI.CheckCheckpointQ) (m0 : EpochMultiviewAPI.MergeQ)
    (win : SeqNum) (num : SeqNum) (epoch : Nat) (pf : ViewProof)
    (h1 : (epochUnseal checkCert u
      (ReplicatedLogServiceImplementation.checkWithin c0 ck)
      (ReplicatedLogServiceImplementation.mergeWithin m0 win) num epoch
      pf).isSome = true) : ((EpochProofCodec.decode pf).isSome = true ∧
        (EpochProofCodec.decode pf).get!.epoch = epoch) ∧
    (let op := (EpochProofCodec.decode pf).get!
     let p := RuntimeLibrary.unpackPair op.cert
     p.isSome = true ∧
     c0 epoch p.get!.1 () = true ∧
     (ck (ReplicatedLogServiceImplementation.unpackCK p.get!.2).1
         (ReplicatedLogServiceImplementation.unpackCK p.get!.2).2 ()).isSome =
       true ∧
     (m0 epoch p.get!.1).isSome = true ∧
     ReplicatedLogServiceImplementation.mergeWithin m0 win epoch op.cert = some
         { (m0 epoch p.get!.1).get! with limit :=
                                          (ReplicatedLogServiceImplementation.unpackCK p.get!.2).1 + win } ∧
     (m0 epoch p.get!.1).get!.low ≤ num ∧
       num < (ReplicatedLogServiceImplementation.unpackCK p.get!.2).1 + win ∧
     (let om := (m0 epoch p.get!.1).get!
      let r := epochUnseal checkCert u
        (ReplicatedLogServiceImplementation.checkWithin c0 ck)
        (ReplicatedLogServiceImplementation.mergeWithin m0 win) num epoch pf
      if num ∈ om.m then
        op.request.isNone = true ∧
        (checkCert num (om.m.get! num).epoch (om.m.get! num).kind
          (om.m.get! num).cert ()).isSome = true ∧
        r.get!.1 = (checkCert num (om.m.get! num).epoch (om.m.get! num).kind
              (om.m.get! num).cert ()).get!
      else if op.request.isNone = true then
        r.get!.1 = none
      else
        (u op.request.get! ()).isSome = true ∧
            r.get!.1 = (u op.request.get! ()).get!)) := by
  unfold epochUnseal at h1 ⊢
  rcases hop : EpochProofCodec.decode pf with _ | op
  · simp [hop] at h1
  by_cases he : op.epoch = epoch
  swap
  · simp [hop, he] at h1
  subst he
  rcases hp : RuntimeLibrary.unpackPair op.cert with _ | ⟨a, b⟩
  · simp [hop, hp, ReplicatedLogServiceImplementation.mergeWithin] at h1
  rcases hm : m0 op.epoch a with _ | md
  · simp [hop, hp, hm, ReplicatedLogServiceImplementation.mergeWithin] at h1
  simp only [hop, Option.get!_some, Option.isNone_some,
    bne_self_eq_false, Bool.false_or, Option.isSome_some, true_and, hp, hm,
      ReplicatedLogServiceImplementation.mergeWithin,
    ReplicatedLogServiceImplementation.checkWithin,
      Bool.false_eq_true, ↓reduceIte,
    Bool.not_eq_true', Bool.and_eq_false_iff] at h1 ⊢
  generalize ReplicatedLogServiceImplementation.unpackCK b = nb at h1 ⊢
  obtain ⟨n, cb⟩ := nb
  simp only at h1 ⊢
  split_ifs at h1 <;> simp_all [Option.isSome_iff_ne_none] <;>
    rw [LeafStep.ite_false_c
                (by unfold SeqNum at *; simp only [not_or, not_lt]; omega)] <;>
    simp

theorem epochUnseal_is_logs_aux (checkCert : SeqNum → Nat → Nat →
      ValueCertificate → RuntimeLibrary.FutureOption ViewValue)
    (cx : SeqNum → Nat → Nat → ValueCertificate → Option ViewValue)
    (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (num : SeqNum) (e : Nat) (pf : ViewProof)
    (h : ∀ n0 e0 k cert, checkCert n0 e0 k cert () = cx n0 e0 k cert) :
    AbstractLog.epochUnseal cx u c m num e pf =
      epochUnseal checkCert u c m num e pf := by
  simp only [AbstractLog.epochUnseal, SlotMultiviewAPI.epochUnseal,
      epochUnseal, h]

theorem log_unsealPinned {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    UnsealPinned (pcall0.first.first (logCodec codec)) (lSt st)
      qy.first.first.checkCert := by
  obtain ⟨_, ⟨⟨_, _, p1, p2, _⟩, _⟩⟩ :=
      query_parts_nc wf pcall0 cparams crypto codec st id evt qy h1 h2
  intro u c m num e pf
  rw [p2 u c m num e pf]
  exact epochUnseal_is_logs_aux _ _ u c m num e pf
      (fun n0 e0 k cert => p1 n0 e0 k cert)

theorem proposables_mem (node : AbstractCoreReq.Node)
    (e : CoreAPI.ExpectedQ) (i : Nat) :
    ∀ r ∈ AbstractCoreReq.proposables node e i,
      r.2.2 ∈ node.held ∧ (r.1, r.2.1) = node.held.get! r.2.2 ∧
      r.2.2 ∉ node.inflight ∧ r.2.2.2 = e r.2.2.1 := by
  intro r hr
  rw [AbstractCoreReq.proposables] at hr
  by_cases hi : i ≥ node.arrivals.length
  · simp [hi] at hr
  · simp only [hi, ↓reduceDIte] at hr
    split at hr
    · next hk =>
      rcases List.mem_cons.1 hr with rfl | hr
      · refine ⟨hk.1, ?_, hk.2.1, hk.2.2⟩
        simp only [Dafny.Map.get!, Dafny.Map.get_eq_get? _ _ hk.1,
          Option.get!_some]
      · exact proposables_mem node e (i + 1) r hr
    · exact proposables_mem node e (i + 1) r hr
termination_by node.arrivals.length - i

theorem reproposals_mem_aux (log : LogAPI.Query) (merged : SummaryCodec.Merged)
    (num limit : SeqNum) (woken : SeqNum → Bool)
    (epoch : Nat) (cert : ViewProof) (p : LogAPI.Proposal)
    (hp : p ∈ ReplicatedLogServiceImplementation.reproposals log merged num
      limit woken epoch cert) : p.1 ∈ merged.m ∧ num ≤ p.1 ∧ p.1 < limit ∧
      let entry := merged.m.get! p.1
      let v := log.checkCert p.1 entry.epoch entry.kind entry.cert ()
      v.isSome = true ∧ p.2.1 = v.get! ∧
      p.2.2 = EpochProofCodec.encode
        { epoch := epoch, cert := cert, request := none } := by
  rw [ReplicatedLogServiceImplementation.reproposals] at hp
  split at hp
  · simp at hp
  next hlt =>
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · split at hp
      next hm =>
        dsimp only at hp
        have hg : merged.m.get! num = merged.m.get num hm.1 := by
          unfold Dafny.Map.get!; rw [Dafny.Map.get_eq_get? _ _ hm.1]; rfl
        generalize hv : log.checkCert num (merged.m.get num hm.1).epoch
          (merged.m.get num hm.1).kind (merged.m.get num hm.1).cert () = v at hp
        cases v with
        | some vv =>
          simp only [List.mem_singleton] at hp
          subst hp
          refine ⟨hm.1, le_refl _, by unfold SeqNum at *; omega, ?_⟩
          simp only [hg, hv, Option.isSome_some, Option.get!_some, and_self]
        | none => simp at hp
      · simp at hp
    · have :=
          reproposals_mem_aux log merged (num + 1) limit woken epoch cert p hp
      exact ⟨this.1, by unfold SeqNum at *; omega, this.2.2⟩
termination_by merged.hi - num
decreasing_by unfold SeqNum at *; omega

theorem reproposals_shape (log : LogAPI.Query) (merged : SummaryCodec.Merged)
    (num limit : SeqNum) (woken : SeqNum → Bool)
    (epoch : Nat) (cert : ViewProof) :
    let rp := ReplicatedLogServiceImplementation.reproposals log merged num
      limit woken epoch cert
    ∀ i : Nat, i < rp.length → (rp[i]!).1 ∈ merged.m ∧
      let entry := merged.m.get! (rp[i]!).1
      let v := log.checkCert (rp[i]!).1 entry.epoch entry.kind entry.cert ()
      v.isSome = true ∧
      (rp[i]!).2.1 = v.get! ∧
      (rp[i]!).2.2 = EpochProofCodec.encode
          { epoch := epoch, cert := cert, request := none } ∧
      num ≤ (rp[i]!).1 ∧ (rp[i]!).1 < limit := by
  intro rp i hi
  have := reproposals_mem_aux log merged num limit woken epoch cert (rp[i]!)
    (by rw [getElem!_pos rp i hi]; exact List.getElem_mem hi)
  exact ⟨this.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2,
      this.2.1, this.2.2.1⟩

theorem ep_msg_not_log {M : Type} (codec : Codec.Bytes (Message M))
    (msg : Runtime.Message) (h : IsEPMsg codec msg) : ¬ IsLogMsg codec msg := by
  unfold IsEPMsg at h; unfold IsLogMsg
  dsimp only at h ⊢
  rcases hd : codec.dec msg with _ | ((_ | _) | _) <;> simp_all

theorem mc_msg_not_log {M : Type} (codec : Codec.Bytes (Message M))
    (msg : Runtime.Message) (h : IsMCMsg codec msg) : ¬ IsLogMsg codec msg := by
  unfold IsMCMsg at h; unfold IsLogMsg
  dsimp only at h ⊢
  rcases hd : codec.dec msg with _ | ((_ | _) | _) <;> simp_all

theorem adopting_checks {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : CountedInvar pcall0 codec st)
    (hci : CoreInvar codec st := by core_invar) :
    let a := stepAdopting codec evt qy
    a.isSome = true → edgeCheckEpoch qy a.get!.1 a.get!.2 () = true ∧
      (match evt with
       | .message msg _ => ¬ IsLogMsg codec msg
       | _ => False) := by
  intro a ha
  obtain ⟨-, -, hce, -, -, -, -, hnow⟩ :=
      ep_qv_aux wf pcall0 cparams crypto codec st id evt qy h1 h2
  have hcs :=
      checkSummary_is_state wf pcall0 cparams crypto codec st id evt qy h1 h2
  let cp := ReplicatedLogServiceImplementation.checkSummary qy.first.first
      (mqy qy)
  have hca :
      ∀ e0, AbstractEpochs.CountedAccepted st.nodes[id]!.get!.second cp e0 := by
    intro e0 pay hp
    show ReplicatedLogServiceImplementation.checkSummary qy.first.first
        (mqy qy) e0 pay () = true
    rw [hcs]
    exact h4 id (e0, pay) ⟨h2.1, h2.2, hp⟩
  obtain ⟨-, hmsg, hchk⟩ := hnow cp
  have hdef : a = ReplicatedLogServiceImplementation.adopting codec evt
      (mqy qy) qy.second cp (qy.second.checkEpoch cp) := rfl
  clear_value a
  unfold ReplicatedLogServiceImplementation.adopting at hdef
  dsimp only at hdef
  leaf_norm at hdef
  generalize hc0 : qy.second.nowCertificate cp = c0 at hdef hmsg hchk
  cases c0 with
  | some c =>
    simp only [Option.isSome_some, ↓reduceIte, Bool.true_and] at hdef
    simp only [Option.get!_some] at hdef
    have hgt : c.1 > qy.first.second.second.epoch () := by
      by_contra hn
      simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte] at hdef
      rw [hdef] at ha; exact absurd ha (by simp)
    simp only [hgt, decide_true, ↓reduceIte] at hdef
    subst hdef
    have hm := hmsg rfl
    simp only [Option.get!_some]
    cases evt with
    | message msg sigs =>
      simp only [Option.get!_some] at hm
      refine ⟨?_, ep_msg_not_log codec msg ((epochCodec_is codec msg).mp hm.1)⟩
      exact (hce cp c.1 c.2).mpr (hchk ⟨rfl, hm.2.1, hca _⟩)
    | _ => simp at hm
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hdef
    unfold ReplicatedLogServiceImplementation.learnedCert at hdef
    unfold ReplicatedLogServiceImplementation.clientMessage at hdef
    cases evt with
    | message msg sigs =>
      dsimp only at hdef ⊢
      rcases hd :
          codec.dec msg with _ | ((_ | c) | _) <;> simp only [hd] at hdef
      · subst hdef; simp at ha
      · subst hdef; simp at ha
      · rcases c with m | m
        · subst hdef; cases m <;> simp at ha
        cases m with
        | epochCert e cert =>
          dsimp only at hdef
          by_cases hk : qy.second.checkEpoch cp e cert () = true
          · simp only [hk, ↓reduceIte, Option.isSome_some,
              Option.get!_some, Bool.true_and] at hdef
            by_cases hgt : e > qy.first.second.second.epoch ()
            · simp only [hgt, decide_true, ↓reduceIte] at hdef
              subst hdef
              refine ⟨hk, ?_⟩
              apply mc_msg_not_log
              unfold IsMCMsg; rw [hd]; trivial
            · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
                  at hdef
              subst hdef; simp at ha
          · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hdef
            subst hdef; simp at ha
        | _ => subst hdef; simp at ha
      · subst hdef; simp at ha
    | _ => subst hdef; simp at ha

theorem mcqv_aux {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    AbstractCore.QueryValidHelper
      (mpc pcall0 codec) (coreCodec codec)
      (mSt st) id evt (mqy qy) (CoreView.mergeNode st.nodes[id]!.get!.first.second) ∧
    AbstractCore.LedgerQueryValid (issuers st) (period st)
      (mqy qy) st.nodes[id]!.get!.first.second.first.ledger :=
  let h := query_parts_m wf pcall0 cparams crypto codec st id evt qy h1 h2
  ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

theorem ecert_checks {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : InvarHelper wf pcall0 codec st) :
    edgeCheckEpoch qy (qy.first.second.second.epoch ()) (qy.first.second.second.ecert ()) () =
      true ∧
    (edgeMerge qy (qy.first.second.second.epoch ())
        (qy.first.second.second.ecert ())).isSome = true := by
  obtain ⟨hpw1, hpw2, -⟩ :=
      step_checks_pointwise_aux wf pcall0 cparams crypto codec st
      id evt qy h1 h2
  obtain ⟨hmc, -⟩ := mcqv_aux wf pcall0 cparams crypto codec st id evt qy h1 h2
  obtain ⟨hep, hecs, -⟩ := hmc
  obtain ⟨-, -, hce, hm, -, hzero, -⟩ :=
      ep_qv_aux wf pcall0 cparams crypto codec st id evt qy h1 h2
  have hinv := h3.2.2.2.2.2.2.2.1 id h2
  leaf_norm at hecs hep
  rw [hep, hecs]
  by_cases h0 : st.nodes[id]!.get!.first.second.second.epoch = 0
  · rw [h0, hinv.1 h0]
    refine ⟨(hce _ _ _).mpr (hzero _), ?_⟩
    rw [edgeMerge, hm]; unfold AbstractEpochs.mergeOf; simp
  · have := hinv.2 (by omega)
    rw [hpw1, hpw2]
    exact this

theorem freshFrom_unwoken_aux (w : SeqNum → Bool)
    (ws : Finset SeqNum) (num : SeqNum) (budget : Nat)
    (h1 : ∀ n : SeqNum, n ≥ num ∧ w n = true → n ∈ ws) (h2 : ws.card < budget) :
    ¬ w (LogImplementation.freshFromHelper w num budget) = true := by
  induction budget generalizing ws num with
  | zero => omega
  | succ b ih =>
    rw [LogImplementation.freshFromHelper]
    simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    by_cases hw : w num = true
    · simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hin : num ∈ ws := h1 num ⟨le_refl _, hw⟩
      apply ih (ws.erase num)
      · intro n ⟨hn, hwn⟩
        rw [Finset.mem_erase]
        exact
            ⟨by unfold SeqNum
                 at *; omega, h1 n ⟨by unfold SeqNum at *; omega, hwn⟩⟩
      · rw [Finset.card_erase_of_mem hin]; have := Finset.card_pos.mpr
                                            ⟨num, hin⟩; omega
    · simp [hw]

theorem freshFrom_above_aux (w : SeqNum → Bool) (num : SeqNum) (budget : Nat) :
    LogImplementation.freshFromHelper w num budget ≥ num := by
  induction budget generalizing num with
  | zero => rw [LogImplementation.freshFromHelper]; simp
  | succ b ih =>
    rw [LogImplementation.freshFromHelper]
    simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    split
    · exact le_refl _
    · have := ih (num + 1); unfold SeqNum at *; omega

theorem fresh_not_merged {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : (stepOm codec evt qy).isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    let om := stepOm codec evt qy
    let fslot := stepFslot codec evt qy
    fslot ∉ om.get!.m ∧
    fslot ≥ om.get!.low ∧
    fslot ≥ stepStart codec evt qy := by
  intro om fslot
  obtain ⟨hmc, hlq⟩ :=
      mcqv_aux wf pcall0 cparams crypto codec st id evt qy h1 h2
  obtain ⟨-, -, -, -, -, -, hwoken, hpend, -⟩ := hmc
  obtain ⟨-, -, -, -, -, -, hrec, hrc, -⟩ := hlq
  leaf_norm at hwoken hpend hrec hrc
  set mn := st.nodes[id]!.get!.first.second with hmn
  have h3' : om.isSome = true := h3
  let w := ReplicatedLogServiceImplementation.wokenOrMerged (mqy qy) om
  let ws : Finset SeqNum := mn.proposed ∪ mn.ledger.log.keys ∪ om.get!.m.keys
  have hw : ∀ n : SeqNum, n ≥ stepStart codec evt qy ∧ w n = true → n ∈ ws := by
    rintro n ⟨-, hn⟩
    simp only [w, ReplicatedLogServiceImplementation.wokenOrMerged] at hn
    leaf_norm at hn
    simp only [hwoken, hrec, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hn
    simp only [ws, Finset.mem_union, Dafny.Map.mem_keys,
        Dafny.Map.mem_iff_contains]
    rcases hn with (hn | hn) | hn
    · exact Or.inl (Or.inl hn)
    · exact Or.inl (Or.inr hn)
    · exact Or.inr ((Dafny.Map.mem_iff_contains _ _).mp hn.2)
  have hcard : ws.card < ReplicatedLogServiceImplementation.budgetWithin
      (mqy qy) om := by
    show (mn.proposed ∪ mn.ledger.log.keys ∪ om.get!.m.keys).card < _
    unfold ReplicatedLogServiceImplementation.budgetWithin
        ReplicatedLogServiceImplementation.budget
    simp only [h3', ↓reduceIte]
    leaf_norm
    rw [hpend, hrc, Dafny.Map.size_eq_card_keys, Dafny.Map.size_eq_card_keys]
    have :=
        Finset.card_union_le (mn.second.proposed ∪ mn.first.ledger.log.keys) om.get!.m.keys
    have := Finset.card_union_le mn.second.proposed mn.first.ledger.log.keys
    omega
  have hfu := freshFrom_unwoken_aux w ws _ _ hw hcard
  have hfa := freshFrom_above_aux w (stepStart codec evt qy)
    (ReplicatedLogServiceImplementation.budgetWithin (mqy qy) om)
  have hfs :
      fslot = LogImplementation.freshFromHelper w (stepStart codec evt qy)
      (ReplicatedLogServiceImplementation.budgetWithin (mqy qy) om) :=
        rfl
  clear_value fslot
  rw [← hfs] at hfu hfa
  have hst : stepStart codec evt qy ≥ om.get!.low := by
    show (if om.isSome = true then
      ReplicatedLogServiceImplementation.max_
          (qy.first.second.first.progress ()) om.get!.low
      else qy.first.second.first.progress ()) ≥ om.get!.low
    simp only [h3', ↓reduceIte, ReplicatedLogServiceImplementation.max_]
    split <;> unfold SeqNum at * <;> omega
  refine ⟨fun hin => hfu ?_, by unfold SeqNum at *; omega, hfa⟩
  simp only [w, ReplicatedLogServiceImplementation.wokenOrMerged,
    h3', Bool.true_and, decide_eq_true hin, Bool.or_true]

theorem repro_unseal (log : LogAPI.Query) (u : LogAPI.UnsealQ)
    (ce : LogAPI.CheckEpochQ)
    (mg : LogAPI.MergeQ) (merged : SummaryCodec.Merged) (base limit : SeqNum)
    (woken : SeqNum → Bool) (epoch : Nat) (ecert pcert : ViewProof) (i : Nat)
    (h1 : (mg epoch pcert).isSome = true ∧ (mg epoch pcert).get!.m = merged.m)
    (h2 : (mg epoch pcert).get!.low ≤ base ∧ limit ≤
        (mg epoch pcert).get!.limit) (h3 : ce epoch pcert () = true)
    (h4 : i <
        (ReplicatedLogServiceImplementation.reproposals log merged base limit
        woken epoch pcert).length) :
    let p :=
      (ReplicatedLogServiceImplementation.reproposals log merged base limit
        woken epoch pcert)[i]!
    let r := epochUnseal log.checkCert u ce mg p.1 epoch p.2.2
    r.isSome = true ∧ r.get!.1 = p.2.1 := by
  obtain ⟨hm, hv, hp1, hp2, hlo, hhi⟩ :=
    reproposals_shape log merged base limit woken epoch pcert i h4
  generalize (ReplicatedLogServiceImplementation.reproposals log merged base
    limit woken epoch pcert)[i]! = p at hm hv hp1 hp2 hlo hhi ⊢
  obtain ⟨md, hmd⟩ := Option.isSome_iff_exists.mp h1.1
  rw [hmd, Option.get!_some] at h1 h2
  obtain ⟨-, hmm⟩ := h1
  have hr : epochUnseal log.checkCert u ce mg p.1 epoch p.2.2 = some
        ((log.checkCert p.1 (merged.m.get! p.1).epoch (merged.m.get! p.1).kind
      (merged.m.get! p.1).cert ()).get!, some (merged.m.get! p.1).cert) := by
    have hlt1 : ¬ p.1 < md.low := by unfold SeqNum at *; omega
    have hlt2 : ¬ p.1 ≥ md.limit := by unfold SeqNum at *; omega
    simp only [epochUnseal]
    rw [hp2, epochProof_invertible]
    simp [hmd, h3, hmm, hm, hv, hlt1, hlt2]
  dsimp only
  rw [hr]
  exact ⟨rfl, hp1.symm⟩

theorem fresh_unseal (log : LogAPI.Query) (u : LogAPI.UnsealQ)
    (ce : LogAPI.CheckEpochQ)
    (mg : LogAPI.MergeQ) (held : ReplicatedLogServiceImplementation.Held)
    (rest : List (ProtocolDefinitions.Value × ViewProof × CoreAPI.Key))
    (fslot fill : SeqNum) (epoch : Nat) (ecert : ViewProof) (i : Nat)
    (h1 : (mg epoch ecert).isSome = true ∧ fslot ∉ (mg epoch ecert).get!.m)
    (h2 : (mg epoch ecert).get!.low ≤ fslot ∧ fslot <
        (mg epoch ecert).get!.limit) (h3 : ce epoch ecert () = true)
    (h4 : held.isSome = true →
      u (ReplicatedLogServiceImplementation.batchOf held.get! rest).2 () =
        some (some (ReplicatedLogServiceImplementation.batchOf held.get!
          rest).1))
    (h5 : i <
        (ReplicatedLogServiceImplementation.freshProposal held rest fslot fill
        epoch ecert).length) :
    let p := (ReplicatedLogServiceImplementation.freshProposal held rest fslot
        fill epoch ecert)[i]!
    let r := epochUnseal log.checkCert u ce mg p.1 epoch p.2.2
    r.isSome = true ∧ r.get!.1 = p.2.1 := by
  have hn : (mg epoch ecert).isNone = false := by simpa using h1.1
  have hlt1 : ¬ fslot < (mg epoch ecert).get!.low := by
    unfold SeqNum at *; omega
  have hlt2 : ¬ fslot ≥ (mg epoch ecert).get!.limit := by
    unfold SeqNum at *; omega
  unfold ReplicatedLogServiceImplementation.freshProposal at h5 ⊢
  cases held with
  | some hv =>
    simp only [List.length_singleton, Nat.lt_one_iff] at h5
    subst h5
    have h4' := h4 rfl
    simp only [Option.get!_some] at h4'
    simp only [epochUnseal, List.getElem!_cons_zero, epochProof_invertible]
    simp [hn, h3, h1.2, h4', hlt1, hlt2]
  | none =>
    simp only at h5 ⊢
    by_cases hlt : fslot < fill
    · simp only [hlt, ↓reduceIte, List.length_singleton, Nat.lt_one_iff] at h5 ⊢
      subst h5
      simp only [epochUnseal, List.getElem!_cons_zero, epochProof_invertible]
      simp [hn, h3, h1.2, hlt1, hlt2]
    · simp [hlt] at h5

theorem helper_proposals_aux {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (evt : Event) (qy : Query)
    (ctx : ReplicatedLogServiceAPI.Context) :
    let c := ReplicatedLogServiceImplementation.contextHelper wf
      codec evt (qv qy) ctx
    c.first.first.epoch = stepEpoch codec evt qy ∧
    c.first.first.proposals () = stepRepro codec evt qy ++
      stepFresh wf codec evt qy ctx :=
  ⟨rfl, rfl⟩

theorem proposals_shape {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P1 P2 P4 Nonce) (qy : Query)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let c := cCtx wf crypto codec tr qy
    c.first.first.epoch = stepEpoch codec evt qy ∧
    c.first.first.proposals () = stepRepro codec evt qy ++
      stepFresh wf codec evt qy (stepCtx (M := M) tr) := by
  have _h1 := h1
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩ <;>
    exact helper_proposals_aux wf codec _ qy _

theorem checked_merges_aux {P4 : Type} (epcall : AbstractEpochs.PrivateCall P4)
    (est : AbstractEpochs.State P4) (cp : EpochMultiviewAPI.CheckPayloadAtQ)
    (e : Nat) (pf : ViewProof) (h1 : AbstractEpochs.CheckSecure epcall est)
    (h2 : epcall.Check est.extra.priv cp e pf)
    (h3 : ∀ (e0 : Nat) (pay : Runtime.Message), cp e0 pay () = true →
      (SummaryCodec.decode pay).isSome = true) :
    (AbstractEpochs.mergeOf epcall est.extra.priv e pf).isSome = true := by
  have hs := h1 cp e pf h2
  unfold AbstractEpochs.mergeOf
  by_cases h0 : e = 0
  · simp only [h0, ↓reduceIte] at hs ⊢
    simp [hs]
  · simp only [h0, ↓reduceIte] at hs ⊢
    obtain ⟨hr, -, hpay, -⟩ := hs
    have hd := decodeSummaries_some (epcall.records est.extra.priv e pf).get!
      (fun i hi => h3 _ _ (hpay i hi).2)
    have hr' : (epcall.records est.extra.priv e pf).isNone =
        false := by simpa using hr
    have hd' : (AbstractEpochs.decodeSummaries
      (epcall.records est.extra.priv e pf).get!).isNone
      = false := by simpa using hd
    simp [hr', hd']

theorem edgeMerge_of_check {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (q : Query) (e : Nat) (cert : ViewProof)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt q)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : edgeCheckEpoch q e cert () = true) :
    (e = 0 ∧ edgeMerge q e cert =
      some { m := Dafny.Map.empty, hi := 0, low := 0, lowcert :=
              ByteArray.empty, limit := 0 }) ∨
    ∃ ss : List SummaryCodec.Summary, edgeMerge q e cert =
      some (SummaryCodec.merge ss) ∧
      ∀ j : Nat, j < ss.length →
        (q.first.second.first.checkCheckpoint (ss[j]!).ckpt (ss[j]!).ckcert
            ()).isSome = true ∧
        ReplicatedLogServiceImplementation.entriesCheck q.first.first (e - 1)
          (ss[j]!).ckpt (q.first.second.first.window ()) (ss[j]!).entries () =
            true := by
  obtain ⟨-, -, hchk, hmrg, -, -, hsec, -⟩ :=
      ep_qv_aux wf pcall0 cparams crypto codec st id evt q h1 h2
  have hc := (hchk _ e cert).mp h4
  have hs := hsec _ e cert hc
  have hm : edgeMerge q e cert =
      AbstractEpochs.mergeOf (pcall0.second (epochCodec codec))
      (eSt st).extra.priv e cert := hmrg e cert
  by_cases he : e = 0
  · left
    rw [ite_eq_left he] at hs
    refine ⟨he, ?_⟩
    rw [hm]; unfold AbstractEpochs.mergeOf; rw [ite_eq_left he, ite_eq_left hs]
  · right
    rw [ite_eq_right he] at hs
    obtain ⟨hrs, _, hall, _⟩ := hs
    set recs :=
        ((pcall0.second (epochCodec codec)).records (eSt st).extra.priv e
        cert).get! with hrecs
    have hdec : ∀ i : Nat, i < recs.length →
        (SummaryCodec.decode (recs[i]!).2).isSome = true := by
      intro i hi
      have := (hall i hi).2
      unfold ReplicatedLogServiceImplementation.checkSummary at this
      dsimp only at this
      revert this
      cases SummaryCodec.decode (recs[i]!).2 with
      | none => intro h; exact absurd h (by simp [RuntimeLibrary.futureFalse])
      | some _ => intro _; rfl
    have hds := decodeSummaries_some recs hdec
    obtain ⟨hlen, hdf⟩ := decodeSummaries_facts recs hds
    refine ⟨(AbstractEpochs.decodeSummaries recs).get!, ?_, ?_⟩
    · rw [hm]; unfold AbstractEpochs.mergeOf
      rw [ite_eq_right he]; dsimp only
      rw [← hrecs, ite_eq_right
          (by rw [Option.isNone_iff_eq_none]; exact
               Option.ne_none_iff_isSome.mpr hrs),
        ite_eq_right
          (by rw [Option.isNone_iff_eq_none]; exact
               Option.ne_none_iff_isSome.mpr hds)]
    · intro j hj
      rw [hlen] at hj
      have := (hall j hj).2
      unfold ReplicatedLogServiceImplementation.checkSummary at this
      dsimp only at this
      rw [hdf j hj] at this
      leaf_norm at this
      simpa only [Bool.and_eq_true] using this

theorem mergeEntries_low (md : SummaryCodec.Merged)
    (s : List SummaryCodec.Entry) :
    (SummaryCodec.mergeEntries md s).low = md.low ∧
    (SummaryCodec.mergeEntries md s).lowcert = md.lowcert := by
  induction s generalizing md with
  | nil => rw [SummaryCodec.mergeEntries]; simp
  | cons e s ih =>
    rw [SummaryCodec.mergeEntries]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
        List.drop_succ_cons, List.drop_zero]
    exact ih _

theorem mergeAll_low (ss : List SummaryCodec.Summary) :
    let md := SummaryCodec.mergeAll ss
    md.low = 0 ∨ ∃ j : Nat, j < ss.length ∧ (ss[j]!).ckpt = md.low ∧
      (ss[j]!).ckcert = md.lowcert := by
  induction ss with
  | nil => rw [SummaryCodec.mergeAll]; simp
  | cons s ss ih =>
    intro md
    have hmd : md = SummaryCodec.mergeInto (SummaryCodec.mergeAll ss) s := by
      show SummaryCodec.mergeAll (s :: ss) = _
      rw [SummaryCodec.mergeAll]; simp
    have hl := mergeEntries_low
      (if s.ckpt > (SummaryCodec.mergeAll ss).low then
        { SummaryCodec.mergeAll ss with low := s.ckpt, lowcert := s.ckcert }
       else SummaryCodec.mergeAll ss) s.entries
    rw [hmd]; unfold SummaryCodec.mergeInto
    simp only [] at hl ⊢
    rw [hl.1, hl.2]
    split
    · right; exact ⟨0, by simp⟩
    · rcases ih with h | ⟨j, hj, h1, h2⟩
      · left; exact h
      · right; exact ⟨j + 1, by simp [hj], by simpa using h1, by simpa using h2⟩

theorem merged_low_checks {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (q : Query) (e : Nat) (cert : ViewProof)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt q)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : edgeCheckEpoch q e cert () = true ∧
        (edgeMerge q e cert).isSome = true) :
    let md := (edgeMerge q e cert).get!
    md.low > 0 → (q.first.second.first.checkCheckpoint md.low md.lowcert ()).isSome =
      true := by
  intro md hlow
  rcases edgeMerge_of_check wf pcall0 cparams crypto codec st id evt q e cert h1
      h2 h4.1 with
    ⟨_, hm⟩ | ⟨ss, hm, hss⟩
  · have : md =
        { m := Dafny.Map.empty, hi := 0, low := 0, lowcert := ByteArray.empty,
           limit := 0 } := by
      show (edgeMerge q e cert).get! = _; rw [hm]; rfl
    rw [this] at hlow; exact absurd hlow (by simp)
  · have hmd : md =
        SummaryCodec.merge ss := by show (edgeMerge q e cert).get! =
                                     _; rw [hm]; rfl
    have hl : md.low = (SummaryCodec.mergeAll ss).low ∧
        md.lowcert = (SummaryCodec.mergeAll ss).lowcert := by
      rw [hmd]; exact ⟨rfl, rfl⟩
    rcases mergeAll_low ss with h0 | ⟨j, hj, hc1, hc2⟩
    · rw [hl.1] at hlow; (unfold SeqNum at *; omega)
    · rw [hl.1, hl.2, ← hc1, ← hc2]
      exact (hss j hj).1

theorem query_ck_wm {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    (∀ (num : SeqNum) (cert : Runtime.Message),
      (qy.first.second.first.checkCheckpoint num cert ()).isSome =
        ((mpc pcall0 codec).ckcheck st.extra.first.second.first.priv num cert).isSome) ∧
    qy.first.second.second.wm () = st.nodes[id]!.get!.first.second.second.wm ∧
    qy.first.second.second.wmCert () = st.nodes[id]!.get!.first.second.second.wmcert := by
  obtain ⟨hqv, -⟩ :=
      queryMCEPAt wf pcall0 cparams crypto codec st id evt qy h1 h2 hci
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hcq, hwm, hwc⟩ := hqv
  obtain ⟨-, -, -, qck0, -⟩ := hcq
  leaf_norm at hwm hwc
  refine ⟨fun num cert => ?_, hwm, hwc⟩
  have : qy.first.second.first.checkCheckpoint num cert () =
      ((mpc pcall0 codec).ckcheck st.extra.first.second.first.priv num cert).map
        (AbstractCore.heldOrEmpty
          (CoreView.mergeNode st.nodes[id]!.get!.first.second) num) := qck0 num cert
  rw [this, Option.isSome_map]

theorem lead_window_aux (q : Query) (e : Nat)
    (c : ViewProof) (num : SeqNum) (cert : Runtime.Message)
    (h1 : edgeCheckEpoch q e c () = true)
    (h2 : (q.second.merge e c).isSome = true)
    (h3 : (q.first.second.first.checkCheckpoint num cert ()).isSome = true) :
    edgeCheckW q e (ReplicatedLogServiceImplementation.payCert c num cert) () = true ∧
    edgeMergeW q e (ReplicatedLogServiceImplementation.payCert c num cert) =
        some { (q.second.merge e c).get! with limit := num + q.first.second.first.window () } := by
  obtain ⟨hu, hck⟩ := payCert_unpacks c num cert
  refine ⟨?_, ?_⟩
  · simp only [edgeCheckW, ReplicatedLogServiceImplementation.checkWithin,
      hu, hck, h1, h3, Bool.and_self]
  · simp only [edgeMergeW, edgeMerge]; exact
        mergeWithin_packed _ _ _ _ _ _ h2

theorem checkSummary_decodes_aux (log : LogAPI.Query)
    (mc : CoreAPI.Query) (e0 : Nat) (pay : Runtime.Message)
    (h : ReplicatedLogServiceImplementation.checkSummary log mc e0
        pay () = true) : (SummaryCodec.decode pay).isSome = true := by
  unfold ReplicatedLogServiceImplementation.checkSummary at h
  cases hd : SummaryCodec.decode pay with
  | none => simp [hd, RuntimeLibrary.futureFalse] at h
  | some _ => rfl

theorem proposals_lead_setup_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (q : Query)
    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h2 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt q)
    (h3 : InvarHelper wf pcall0 codec st)
    (h4 : stepLeads codec evt q = true) :
    let epoch := stepEpoch codec evt q
    let om := stepOm codec evt q
    let paycert := stepPayCert codec evt q
    om.isSome = true ∧
    edgeCheckW q epoch paycert () = true ∧
    edgeMergeW q epoch paycert =
      some { om.get! with limit := stepLimit codec evt q } := by
  intro epoch om paycert
  have hom : om = q.second.merge epoch (stepEcert codec evt q) := by
    show stepOm codec evt q = _
    simp only [stepOm, h4, Bool.true_or, ↓reduceIte]; rfl
  have hckpt : (q.first.second.first.checkCheckpoint (q.first.second.first.low ())
      (q.first.second.first.stableCert ()) ()).isSome = true := by
    obtain ⟨hmc, -⟩ := mcqv_aux wf pcall0 cparams crypto codec st id evt q h2 h1
    obtain ⟨hlow, hsc, -, hcc, -, -, -, -, -, -, hgen, -⟩ :=
        hmc.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    leaf_norm at hcc hgen hlow hsc
    rw [hcc, hlow, hsc]
    simp only [AbstractCore.ckAt, Option.isSome_map]
    rw [hgen]; rfl
  have hce : edgeCheckEpoch q epoch (stepEcert codec evt q) () = true ∧
      (q.second.merge epoch (stepEcert codec evt q)).isSome = true := by
    cases ha : stepAdopting codec evt q with
    | some a =>
      have he :
          epoch = a.1 := by show stepEpoch codec evt q = _; simp [stepEpoch, ha]
      have hc : stepEcert codec evt q = a.2 := by simp [stepEcert, ha]
      rw [he, hc]
      have hac :=
        adopting_checks wf pcall0 cparams crypto codec st id evt q h2 h1
        h3.2.2.2.2.2.2.2.2.2.1
      simp only [ha, Option.isSome_some, Option.get!_some, forall_const] at hac
      obtain ⟨-, -, hce', hm, -, -, hsec, -⟩ :=
          ep_qv_aux wf pcall0 cparams crypto codec st id evt q h2 h1
      have hchk := (hce' _ _ _).mp hac.1
      refine ⟨hac.1, ?_⟩
      rw [hm]
      exact checked_merges_aux _ (eSt st) _ _ _ hsec hchk
        (fun e0 pay h => checkSummary_decodes_aux _ _ e0 pay h)
    | none =>
      have he : epoch = q.first.second.second.epoch () := by
        show stepEpoch codec evt q = _; simp [stepEpoch, ha]
      have hc : stepEcert codec evt q =
          q.first.second.second.ecert () := by simp [stepEcert, ha]
      rw [he, hc]
      exact ecert_checks wf pcall0 cparams crypto codec st id evt q h2 h1 h3
  have hkck : (q.first.second.first.checkCheckpoint (stepKlead codec evt q)
      (stepKcert codec evt q) ()).isSome = true := by
    unfold stepKlead stepKcert
    by_cases hk : stepKraise codec evt q = true
    · simp only [hk, ↓reduceIte]
      have hml := merged_low_checks wf pcall0 cparams crypto codec st id evt q
        epoch (stepEcert codec evt q) h2 h1 hce
      dsimp only at hml
      have hom' : stepOm codec evt q = edgeMerge q epoch (stepEcert codec evt q) := hom
      rw [hom']
      apply hml
      unfold stepKraise at hk
      rw [hom'] at hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      unfold SeqNum at *; omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      exact hckpt
  have hw := lead_window_aux q epoch (stepEcert codec evt q) (stepKlead codec evt q)
    (stepKcert codec evt q) hce.1 hce.2 hkck
  rw [hom]
  exact ⟨hce.2, hw⟩

theorem offer_unseals {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (ctx : ReplicatedLogServiceAPI.Context) (hctx : CtxOk st ctx)
    (mq : CoreAPI.Query) (c : CoreAPI.Candidate)
    (hc : ReplicatedLogServiceImplementation.offer mq ctx = some c)
    (hok : c.ok () = true) :
    ctx.checkRequest c.proof () = some c.val ∧
      ClientValueCodec.keyOf (ClientValueCodec.decode c.val) = c.key := by
  obtain ⟨-, -, hrv, -, hing, -⟩ := hctx
  unfold ReplicatedLogServiceImplementation.offer at hc
  cases hi : ctx.incoming () with
  | some c' =>
    rw [hi] at hc
    simp only [Option.some.injEq] at hc
    subst hc
    exact hing c' hi hok
  | none =>
    rw [hi] at hc
    cases hp : mq.relayed () with
    | none => rw [hp] at hc; cases hc
    | some p =>
      rw [hp] at hc
      obtain ⟨hp1, hp2, hp3⟩ := hrv p c hc
      rw [hp1]
      exact ⟨hp3.mp hok, hp2⟩

theorem held_pcall_aux {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (ctx : ReplicatedLogServiceAPI.Context)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hctx : CtxOk st ctx)
    (hci : CoreInvar codec st := by core_invar) :
    ∀ r ∈ (stepHeld wf codec evt qy ctx).toList ++
        stepRest wf codec evt qy ctx.checkRequest,
      ctx.checkRequest r.2.1 () = some r.1 ∧
      ClientValueCodec.isBatch r.2.1 = false := by
  obtain ⟨-, -, -, -, -, -, -, -, hheld, -, -, hadm, -⟩ :=
    (query_leaf_parts wf pcall0 crypto codec st id evt qy h1 h2).2.1
  have hnb : ∀ p v, ctx.checkRequest p () = some v →
      ClientValueCodec.isBatch p = false :=
    fun p v h => (hctx.2.2.2.2.2 p v h).1
  have hpr : ∀ r ∈ qy.first.second.second.heldBatch
      (stepExpected wf codec evt qy ctx.checkRequest),
      ctx.checkRequest r.2.1 () = some r.1 := by
    intro r hr
    rw [(hheld _)] at hr
    obtain ⟨hk, heq, -, -⟩ := proposables_mem _ _ _ r hr
    have hv : (r.2.1, r.1) ∈ vouchedOf st := by
      refine Or.inl ⟨id, h2.1, h2.2, r.2.2, hk, ?_⟩
      rw [← heq]
    exact hctx.1 _ _ hv
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · have hr' : stepHeld wf codec evt qy ctx = some r := by simpa using hr
    suffices hs : ctx.checkRequest r.2.1 () = some r.1 from ⟨hs, hnb _ _ hs⟩
    unfold stepHeld at hr'
    dsimp only at hr'
    split at hr'
    · next h0 =>
      rw [List.head?_eq_some_iff] at hr'
      obtain ⟨tl, htl⟩ := hr'
      exact hpr r (by rw [htl]; exact List.mem_cons_self ..)
    · rw [hadm] at hr'
      unfold AbstractCoreReq.admitting at hr'
      split at hr'
      next hok =>
        cases hoc : ReplicatedLogServiceImplementation.offer (mqy qy)
            ctx with
        | none => rw [hoc] at hr'; cases hr'
        | some c =>
          rw [hoc] at hr' hok
          dsimp only at hr'
          split at hr'
          · simp only [Option.some.injEq] at hr'
            subst hr'
            exact (offer_unseals st ctx hctx _ c hoc hok.2.2.2.2.2.2).1
          · cases hr'
      · cases hr'
  · have hr' : r ∈ qy.first.second.second.heldBatch
        (stepExpected wf codec evt qy ctx.checkRequest) :=
      List.mem_of_mem_drop
        (ReplicatedLogServiceImplementation.mem_of_mem_capRest hr)
    have hs := hpr r hr'
    exact ⟨hs, hnb _ _ hs⟩

theorem held_offered_aux {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (ctx : ReplicatedLogServiceAPI.Context)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : (stepHeld wf codec evt qy ctx).isSome = true)
    (hctx : CtxOk st ctx)
    (hci : CoreInvar codec st := by core_invar) :
    let held := stepHeld wf codec evt qy ctx
    let b := ReplicatedLogServiceImplementation.batchOf held.get!
      (stepRest wf codec evt qy ctx.checkRequest)
    edgeUnseal ctx.checkRequest b.2 () = some (some b.1) := by
  intro held b
  have hp := held_pcall_aux wf pcall0 cparams crypto codec st id evt qy ctx h1 h2
    hctx
  obtain ⟨hv, hhv⟩ := Option.isSome_iff_exists.mp h3
  rw [edgeUnseal, unseal_is]
  simp only [b, held, hhv, Option.get!_some]
  rw [batchUnseal_batchOf _ hv _ (fun r hr => hp r (by
    rw [hhv]; simpa using hr))]
  rfl

theorem append_get_aux {α : Type} [Inhabited α] (l1 l2 : List α) (i : Nat) :
    (l1 ++ l2)[i]! = if i < l1.length then l1[i]! else l2[i - l1.length]! := by
  split
  · rename_i h; simp [List.getElem?_append_left h]
  · rename_i h; simp [List.getElem?_append_right (by omega : l1.length ≤ i)]

theorem stepStart_ge_aux {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (q : Query) (h : (stepOm codec evt q).isSome = true) :
    stepStart codec evt q ≥ (stepOm codec evt q).get!.low := by
  simp only [stepStart, h, ↓reduceIte, ReplicatedLogServiceImplementation.max_]
  split <;> unfold SeqNum at * <;> omega

theorem proposals_unseal_edge_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (q : Query)
    (ctx : ReplicatedLogServiceAPI.Context)
    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h2 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt q)
    (h3 : InvarHelper wf pcall0 codec st)
    (hctx : CtxOk st ctx) :
    let props := stepRepro codec evt q ++ stepFresh wf codec evt q ctx
    ∀ i : Nat, i < props.length →
      let r := epochUnseal q.first.first.checkCert (edgeUnseal ctx.checkRequest)
        (edgeCheckW q) (edgeMergeW q)
        (props[i]!).1 (stepEpoch codec evt q) (props[i]!).2.2
      r.isSome = true ∧ r.get!.1 = (props[i]!).2.1 := by
  intro props i hi
  have hprops : props = stepRepro codec evt q ++ stepFresh wf codec evt q ctx := rfl
  clear_value props
  subst hprops
  by_cases hl : stepLeads codec evt q = true
  · obtain ⟨hsome, hcw, hmw⟩ :=
      proposals_lead_setup_aux wf pcall0 cparams crypto codec st id evt q
      h1 h2 h3 hl
    have hst := stepStart_ge_aux codec evt q hsome
    rw [append_get_aux]
    split
    next hir =>
      have hrepro : stepRepro codec evt q =
          ReplicatedLogServiceImplementation.reproposals q.first.first
          (stepOm codec evt q).get! (stepStart codec evt q) (stepLimit codec evt q)
          (ReplicatedLogServiceImplementation.woken (mqy q))
            (stepEpoch codec evt q)
          (stepPayCert codec evt q) := by
        simp only [stepRepro, hl, hsome, Bool.and_self, ↓reduceIte]
      rw [hrepro] at hir ⊢
      exact repro_unseal q.first.first (edgeUnseal ctx.checkRequest) (edgeCheckW q)
        (edgeMergeW q) _ _ _ _ _
        (stepEcert codec evt q) _ i ⟨by rw [hmw]; rfl, by rw [hmw]; rfl⟩
        ⟨by rw [hmw, Option.get!_some]; exact hst, by
             rw [hmw, Option.get!_some]⟩ hcw hir
    next hir =>
      have hlen : i - (stepRepro codec evt q).length <
          (stepFresh wf codec evt q ctx).length := by
        rw [List.length_append] at hi; omega
      have hfr := hlen
      unfold stepFresh at hfr
      dsimp only at hfr
      split at hfr
      next hc =>
        have hc' := hc
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
            at hc'
        obtain ⟨⟨⟨-, -⟩, -⟩, hlim, -⟩ := hc'
        obtain ⟨hfm, hflo, -⟩ :=
          fresh_not_merged wf pcall0 cparams crypto codec st id evt q h2 h1
          hsome
        have hfresh : stepFresh wf codec evt q ctx =
            ReplicatedLogServiceImplementation.freshProposal
            (stepHeld wf codec evt q ctx) (stepRest wf codec evt q ctx.checkRequest)
              (stepFslot codec evt q) (stepFill codec evt q)
            (stepEpoch codec evt q) (stepPayCert codec evt q) := by
          unfold stepFresh; dsimp only; simp only [hc, ↓reduceIte]
        rw [hfresh] at hlen ⊢
        exact fresh_unseal q.first.first (edgeUnseal ctx.checkRequest) (edgeCheckW q)
          (edgeMergeW q) _ _ _ _ _ _ _
          ⟨by rw [hmw]; rfl, by rw [hmw, Option.get!_some]; exact hfm⟩
          ⟨by rw [hmw, Option.get!_some]; exact hflo, by
               rw [hmw, Option.get!_some]; exact hlim⟩
          hcw (fun hh => held_offered_aux wf pcall0 cparams crypto codec st id
              evt q ctx h2 h1 hh hctx) hlen
      · simp at hfr
  · exfalso
    have hr : stepRepro codec evt q = [] := by simp [stepRepro, hl]
    have hf : stepFresh wf codec evt q ctx = [] := by simp [stepFresh, hl]
    rw [hr, hf] at hi; simp at hi

theorem proposals_ok_proof {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st)
    (hctx : CtxOk st (stepCtx (M := M) tr)) :
    AbstractLog.ValidContextProposals (pcall0.first.first (logCodec codec))
      st.extra.first.first.priv
      (lTr wf pcall0 cparams crypto codec st tr qy) := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact absurd h1 id
  | local_ dest ctx l =>
  cases qy with
  | none => exact absurd h2 (by simp)
  | some q =>
  have hcl := child_labels_le wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial h1 h2
  dsimp only at hcl h1 h3
  obtain ⟨hltr, -⟩ := hcl
  have hpin := log_unsealPinned wf pcall0 cparams crypto codec st dest _ q h3 h1
  obtain ⟨hcu, hcc, hcm, -⟩ :=
      cCtx_shape wf crypto codec ⟨.local_ dest ctx l, abs⟩ q trivial
  obtain ⟨hE, hP⟩ :=
      proposals_shape wf crypto codec ⟨.local_ dest ctx l, abs⟩ q trivial
  unfold AbstractLog.ValidContextProposals
  rw [hltr]
  dsimp only
  intro i hi
  unfold AbstractLog.unsealCtx
  dsimp only
  have hpin' : ∀ u c m num e pf, (pcall0.first.first (logCodec codec)).unseal_
      st.extra.first.first.priv
      u c m num e pf = epochUnseal q.first.first.checkCert u c m num e pf :=
        hpin
  dsimp only at hcu hcc hcm hE hP
  rw [hcu, hcc, hcm, hpin', hE, hP]
  rw [hP] at hi
  exact proposals_unseal_edge_aux wf pcall0 cparams crypto codec st dest _
      q ctx h1 h3 h4 hctx i hi

theorem epochUnseal_extensional (cc : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue)
    (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (cc' : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue)
    (u' : LogAPI.UnsealQ) (c' : LogAPI.CheckEpochQ) (m' : LogAPI.MergeQ)
    (num : SeqNum) (e : Nat) (pf : ViewProof)
    (h1 : ∀ n e0 k ct, cc n e0 k ct () = cc' n e0 k ct ())
    (h2 : ∀ p, u p () = u' p ()) (h3 : ∀ e0 p, c e0 p () = c' e0 p ())
    (h4 : ∀ e0 p, m e0 p = m' e0 p) :
    epochUnseal cc u c m num e pf = epochUnseal cc' u' c' m' num e pf := by
  simp only [epochUnseal, h1, h2, h3, h4]

theorem step_checks_are_state {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (qy : Query) (u : LogAPI.UnsealQ)
    (num : SeqNum) (e : Nat) (pf : ViewProof)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    epochUnseal qy.first.first.checkCert u (edgeCheckW qy)
      (edgeMergeW qy) num e pf = stateUnsealWith pcall0 codec st u num e pf := by
  obtain ⟨hcc, -, -⟩ :=
      pure_query_clauses_aux wf pcall0 cparams crypto codec st id evt qy h1 h2
  obtain ⟨-, -, hp3, hp4⟩ :=
      step_checks_pointwise_aux wf pcall0 cparams crypto codec st
      id evt qy h1 h2
  unfold stateUnsealWith
  apply epochUnseal_extensional
  · intro n e0 k ct; rw [hcc]; rfl
  · intro p; rfl
  · exact hp3
  · exact hp4

theorem edgeUnseal_is_stateU (chk : ReplicatedLogServiceAPI.CheckQ)
    (p : ViewProof) : edgeUnseal chk p () = stateU chk p () := by
  rw [edgeUnseal, unseal_is]; rfl

theorem vouchedCheck_le (V : Set (ViewProof × ProtocolDefinitions.Value))
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (hall : ∀ p v, (p, v) ∈ V → chk p () = some v) :
    ∀ q, (vouchedCheck V q ()).isSome = true →
      chk q () = vouchedCheck V q () := by
  intro q hq
  unfold vouchedCheck at hq ⊢
  split at hq
  · next h => rw [dite_eq_left h]; exact hall _ _ (Classical.choose_spec h)
  · simp at hq

theorem stateU_vouched_le (V : Set (ViewProof × ProtocolDefinitions.Value))
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (hall : ∀ p v, (p, v) ∈ V → chk p () = some v) :
    ∀ P, (stateU (vouchedCheck V) P ()).isSome = true →
      stateU chk P () = stateU (vouchedCheck V) P () := by
  intro P hP
  unfold stateU at hP ⊢
  obtain ⟨x, hx⟩ : ∃ x, ReplicatedLogServiceImplementation.batchUnseal
      (fun q => vouchedCheck V q ()) P = some x := by
    revert hP
    cases ReplicatedLogServiceImplementation.batchUnseal
      (fun q => vouchedCheck V q ()) P <;> simp
  rw [hx, batchUnseal_mono _ (fun q => chk q ())
    (fun q hq => vouchedCheck_le V chk hall q hq) P x hx]

theorem epochUnseal_u_mono (cc : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue)
    (u u' : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (num : SeqNum) (e : Nat) (pf : ViewProof)
    (hu : ∀ P, (u P ()).isSome = true → u' P () = u P ())
    (h : (epochUnseal cc u c m num e pf).isSome = true) :
    epochUnseal cc u' c m num e pf = epochUnseal cc u c m num e pf := by
  unfold epochUnseal at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ <;> simp_all

theorem epochUnseal_rebuild (cc : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue)
    (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (num : SeqNum) (e : Nat) (pf : ViewProof) (w : ViewValue)
    (h : UnsealsTo cc (constUnseal w) c m num e pf w)
    (hw : ∀ x, w = some x → ∃ P, u P () = some (some x)) :
    ∃ pf', UnsealsTo cc u c m num e pf' w := by
  obtain ⟨hs, hv⟩ := h
  cases hd : EpochProofCodec.decode pf with
  | none => simp [epochUnseal, hd] at hs
  | some ep =>
    have key : ∀ R : Option ViewProof,
        EpochProofCodec.decode (EpochProofCodec.encode { ep with request := R }) =
          some { ep with request := R } := fun R => epochProof_invertible _
    cases hr : ep.request with
    | none =>
      refine ⟨pf, ?_, ?_⟩
      · unfold epochUnseal at hs ⊢; simp only [hd] at hs ⊢
        split_ifs at hs ⊢ <;> simp_all
      · unfold epochUnseal at hv ⊢; simp only [hd] at hv hs ⊢
        unfold epochUnseal at hs; simp only [hd] at hs
        split_ifs at hs hv ⊢ <;> simp_all
    | some P =>
      have hsimp : ∀ R : Option ViewProof, ∀ w' : ViewValue,
          (∀ Q, R = some Q → u Q () = some w') →
          (R = none → w' = none) →
          ((num < (m e ep.cert).get!.low ∨ num ≥ (m e ep.cert).get!.limit) → False) →
          ep.epoch = e → (m e ep.cert).isSome = true → c e ep.cert () = true →
          num ∉ (m e ep.cert).get!.m →
          UnsealsTo cc u c m num e
            (EpochProofCodec.encode { ep with request := R }) w' := by
        intro R w' hQ hN hwin he hm hc hnm
        unfold UnsealsTo epochUnseal
        dsimp only
        simp only [epochProof_invertible, Option.get!_some, Option.isNone_some,
          Bool.false_or]
        have hm' : (m e ep.cert).isNone = false := by
          revert hm; cases m e ep.cert <;> simp
        simp only [he, bne_self_eq_false, hm', hc, Bool.not_true, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte, hnm]
        have hw2 : (decide (num < (m e ep.cert).get!.low) ||
            decide (num ≥ (m e ep.cert).get!.limit)) = false := by
          cases h1 : decide (num < (m e ep.cert).get!.low) <;>
            cases h2 : decide (num ≥ (m e ep.cert).get!.limit) <;>
              simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 <;>
              first | rfl | (exfalso; exact hwin (Or.inl h1)) |
                (exfalso; exact hwin (Or.inr h2))
        rw [hw2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases R with
        | none => simp [hN rfl]
        | some Q => simp [hQ Q rfl]
      unfold epochUnseal at hs hv
      dsimp only at hs hv
      simp only [hd, Option.get!_some, Option.isNone_some, Bool.false_or, hr,
        Option.isSome_some, Option.isNone_some] at hs hv
      split_ifs at hs hv with h1 h2 h3 h4 <;> try simp at hs
      all_goals
        have he : ep.epoch = e := by simpa using h1
        have hm : (m e ep.cert).isSome = true := by
          revert h2; cases m e ep.cert <;> simp
        have hc : c e ep.cert () = true := by
          revert h2; cases c e ep.cert () <;> simp
        have hwin : (num < (m e ep.cert).get!.low ∨
            num ≥ (m e ep.cert).get!.limit) → False := by
          intro h; apply h3; simpa using h
        simp only [constUnseal, Option.get!_some] at hv
        cases w with
        | none =>
          exact ⟨_, hsimp none none (fun Q h => by cases h) (fun _ => rfl)
            hwin he hm hc h4⟩
        | some x =>
          obtain ⟨P', hP'⟩ := hw x rfl
          exact ⟨_, hsimp (some P') (some x)
            (fun Q h => by cases h; exact hP') (fun h => by cases h)
            hwin he hm hc h4⟩

theorem proposals_ok {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st)
    (hctx : CtxOk st (stepCtx (M := M) tr)) :
    AbstractLog.ValidContextProposals (pcall0.first.first (logCodec codec))
      st.extra.first.first.priv (lTr wf pcall0 cparams crypto codec st tr qy) :=
  proposals_ok_proof wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4 hctx

theorem pfsSealed_at {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (ctx : ReplicatedLogServiceAPI.Context)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : InvarHelper wf pcall0 codec st)
    (hctx : CtxOk st ctx) :
    PfsSealed (lSt st) qy.first.first.checkCert (edgeUnseal ctx.checkRequest)
      (edgeCheckW qy) (edgeMergeW qy) := by
  intro p hp
  have hinv := h3.2.2.2.2.2.1 p hp
  simp only [] at hinv ⊢
  rw [step_checks_are_state wf pcall0 cparams crypto codec st id evt qy _ p.1
      p.2.1 p.2.2.1 h1 h2]
  unfold stateUnseal at hinv
  have he : stateUnsealWith pcall0 codec st (edgeUnseal ctx.checkRequest) p.1
      p.2.1 p.2.2.1 = stateUnsealWith pcall0 codec st
        (stateU (vouchedCheck (vouchedOf st))) p.1 p.2.1 p.2.2.1 := by
    unfold stateUnsealWith
    apply epochUnseal_u_mono _ _ _ _ _ _ _ _ _ hinv.1
    intro P hP
    rw [edgeUnseal_is_stateU]
    exact stateU_vouched_le _ _ hctx.1 P hP
  rw [he]
  exact hinv

theorem propsSealed_at {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : InvarHelper wf pcall0 codec st) :
    PropsSealedQ (lSt st) qy.first.first.checkCert
      (edgeCheckW qy) (edgeMergeW qy) := by
  intro p hp
  obtain ⟨pf, hpf⟩ := h3.2.2.2.2.2.2.1 p hp
  refine ⟨pf, ?_⟩
  unfold UnsealsTo
  rw [step_checks_are_state wf pcall0 cparams crypto codec st id evt qy _ p.1
      p.2.1 pf h1 h2]
  exact hpf

private theorem nextFlagsLocalAux {Private Nonce : Type} (dest : NodeID)
    (c : LogAPI.Context) (lab : EnumeratedNetwork.LocalTransition Nonce)
    (a : AbstractLog.ExtraTransition Private) (i : NodeID)
    (node : AbstractLog.Node) (f : SeqNum × Nat × ViewValue)
    (h : f ∈ AbstractLog.nextFlags
      (⟨.local_ dest c lab, a⟩ : AbstractLog.Transition Private Nonce)
      i node) : f ∈ node.flags ∨ (i = dest ∧ ¬ c.stop f.2.1 = true) := by
  unfold AbstractLog.nextFlags at h
  cases lab with
  | message _ _ _ _ =>
    dsimp only at h
    split_ifs at h with hid
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hid, h.2⟩
    · exact Or.inl h
  | _ => exact Or.inl h

theorem merge_ok_proof {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st)
    (hctx : CtxOk st (stepCtx (M := M) tr)) :
    AbstractLog.ValidContextMerge (pcall0.first.first (logCodec codec)) (lSt st)
      (lTr wf pcall0 cparams crypto codec st tr qy) := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact absurd h1 id
  | local_ dest ctx l =>
  cases qy with
  | none => exact absurd h2 (by simp)
  | some q =>
  have hcl := child_labels_le wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial h1 h2
  have hstop := stop_covers_voted wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) h1 h2 h3 h4.2.2.2.2.1.2.1
  dsimp only at hcl h1 h3 hstop
  obtain ⟨hltr, -⟩ := hcl
  rw [hltr] at hstop
  try dsimp only at hstop
  have hpin := log_unsealPinned wf pcall0 cparams crypto codec st dest _ q h3 h1
  obtain ⟨hcu, hcc, hcm, -⟩ :=
      cCtx_shape wf crypto codec ⟨.local_ dest ctx l, abs⟩ q trivial
  obtain ⟨⟨hlL, -, hlE⟩, hsm, hget⟩ := nodes_honest st
  obtain ⟨hagree, hadm⟩ :=
      log_ix_clauses wf pcall0 cparams crypto codec st dest _ q h3 h1
  obtain ⟨-, -, hce, hm, -, -, hsec, -⟩ :=
      ep_qv_aux wf pcall0 cparams crypto codec st dest _ q h3 h1
  have hix : IXFacts (lSt st) (pcall0.second (epochCodec codec)) (eSt st)
      q.first.first (mqy q) q.second (edgeUnseal ctx.checkRequest) := by
    refine ⟨by rw [hlL, hlE], fun i hi => ?_, ?_, hagree, hadm,
      pfsSealed_at wf pcall0 cparams crypto codec st dest _ q ctx h3 h1 h4 hctx,
      propsSealed_at wf pcall0 cparams crypto codec st dest _ q h3 h1 h4,
      hce, hm, hsec,
      castCovers_of st h4.2.2.2.2.1.2.2.2.2, ?_⟩
    · rw [hlL] at hi; rw [(hsm i hi).1, (hsm i hi).2.2]
    · rw [(honestPart_of st).1, hlL]; exact h4.2.2.2.2.1.1
    · rintro e i ⟨hi, his, hin⟩
      rw [hlE] at hi
      rw [(hsm i hi).2.2] at his
      rw [(hget i ⟨hi, his⟩).2.2]
      exact ((h4.2.2.2.2.1.2.2.1 i e ⟨hi, his⟩).1 hin)
  unfold AbstractLog.ValidContextMerge
  rw [hltr]
  dsimp only
  intro num w e x pf hwe ⟨hmaj, hsome⟩
  unfold AbstractLog.unsealCtx at hsome ⊢
  dsimp only at hsome ⊢
  have hpin' : ∀ u c m num e pf, (pcall0.first.first (logCodec codec)).unseal_
      (lSt st).extra.priv
      u c m num e pf = epochUnseal q.first.first.checkCert u c m num e pf :=
        hpin
  rw [hcu, hcc, hcm, hpin'] at hsome ⊢
  have hfc : FlagsCounted (lSt st) (eSt st) dest
      (cCtx wf crypto codec ⟨.local_ dest ctx l, abs⟩ q).first.first.stop
      (AbstractLog.flaggedAfter (lSt st)
        (lTr wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
            (some q)) num w x)
      num w x := by
    refine ⟨AbstractLog.flaggedAfter_spec _ _ _ _ _, ?_, ?_, ?_⟩
    · rw [hltr]; exact hmaj
    · rintro i ⟨hi, hfi⟩
      rw [hltr] at hi hfi
      have hi' := hi
      rw [AbstractLog.flaggedAfter_spec] at hi'
      rw [getElem!_pos _ i hi] at hfi
      simp only [AbstractLog.flaggedAfter, Dafny.Seq.getElem_gen,
        Bool.and_eq_true, decide_eq_true_eq] at hfi
      obtain ⟨hs, hf⟩ := hfi
      rw [getElem!_pos _ i hi']
      refine ⟨hs, ?_⟩
      exact nextFlagsLocalAux _ _ _ _ _ _ _ hf
    · rintro - e0 e' ⟨he, hle⟩
      rw [(hget dest h1).2.2] at he
      exact hstop e0 e' ⟨he, hle⟩
  rw [hltr] at hfc
  exact merge_at (lSt st) (pcall0.second (epochCodec codec)) (eSt st)
    q.first.first (mqy q) q.second (edgeUnseal ctx.checkRequest)
    dest _ _ num w x e pf hix hfc hwe hsome

theorem merge_ok {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st)
    (hctx : CtxOk st (stepCtx (M := M) tr)) :
    AbstractLog.ValidContextMerge (pcall0.first.first (logCodec codec)) (lSt st)
      (lTr wf pcall0 cparams crypto codec st tr qy) :=
  merge_ok_proof wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4 hctx

theorem context_ok {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st)
    (hctx : CtxOk st (stepCtx (M := M) tr)) :
    AbstractLog.ContextStep (pcall0.first.first (logCodec codec)) (lSt st)
      (lTr wf pcall0 cparams crypto codec st tr qy) := by
  have hprop := proposals_ok wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
    hctx
  have hmerge := merge_ok wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
    hctx
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact absurd h1 id
  | local_ dest ctx l =>
  cases qy with
  | none => exact absurd h2 (by simp)
  | some q =>
  have hcl := child_labels_le wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial h1 h2
  dsimp only at hcl h1 h3
  obtain ⟨hltr, -⟩ := hcl
  have hpin := log_unsealPinned wf pcall0 cparams crypto codec st dest _ q h3 h1
  have hpin' : ∀ u c m num e pf, (pcall0.first.first (logCodec codec)).unseal_
      (lSt st).extra.priv
      u c m num e pf = epochUnseal q.first.first.checkCert u c m num e pf :=
        hpin
  obtain ⟨hcu, hcc, hcm, -, -, -, -, -, hlow⟩ :=
    cCtx_shape wf crypto codec ⟨.local_ dest ctx l, abs⟩ q trivial
  have hctx' : CtxOk st ctx := hctx
  have hpfs := pfsSealed_at wf pcall0 cparams crypto codec st dest _ q ctx h3 h1
    h4 hctx'
  have hmc := (query_parts_m wf pcall0 cparams crypto codec st dest _ q h3
      h1).2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hckq, -⟩ := hmc
  obtain ⟨⟨hlL, -, -⟩, hsm, hget⟩ := nodes_honest st
  unfold AbstractLog.ContextStep
  rw [hltr] at hprop hmerge ⊢
  dsimp only
  refine ⟨hprop, hmerge, ?_, ?_, ?_⟩
  ·
    intro p hp
    unfold AbstractLog.ValidContextPfAt AbstractLog.unsealCtx
    dsimp only
    rw [hcu, hcc, hcm, hpin']
    exact hpfs p hp
  ·
    intro p hp
    obtain ⟨pf, hpf⟩ := h4.2.2.2.2.2.2.1 p hp
    have hU : UnsealsTo q.first.first.checkCert (constUnseal p.2.2)
        (edgeCheckW q) (edgeMergeW q) p.1 p.2.1 pf p.2.2 := by
      unfold UnsealsTo
      rw [step_checks_are_state wf pcall0 cparams crypto codec st dest _ q _
        p.1 p.2.1 pf h3 h1]
      exact hpf
    obtain ⟨pf', hpf'⟩ := epochUnseal_rebuild _ (edgeUnseal ctx.checkRequest)
      _ _ _ _ _ _ hU (fun x hx => by
        have hv : x ∈ vouchedValsOf st :=
          Or.inl ⟨p.1, p.2.1, by rw [← hx]; exact hp⟩
        obtain ⟨P, hP⟩ := hctx'.2.1 x hv
        refine ⟨P, ?_⟩
        rw [edgeUnseal_is_stateU]
        unfold stateU
        have hP' : ReplicatedLogServiceImplementation.batchUnseal
            (fun q => ctx.checkRequest q ()) P = some x := hP
        rw [hP']
        rfl)
    refine ⟨pf', ?_⟩
    unfold AbstractLog.ValidContextPfAt AbstractLog.unsealCtx
    dsimp only
    rw [hcu, hcc, hcm, hpin']
    exact hpf'
  ·
    intro node hn num hnum
    obtain ⟨-, -, rfl⟩ := honestNode_iff_get!.1 hn
    leaf_norm at hckq hlow
    rw [hlow, hckq.1]
    rw [(hget dest h1).1] at hnum
    exact h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1 dest num ⟨h1.1, h1.2, hnum⟩

theorem logCodec_is {M : Type} (codec : Codec.Bytes (Message M))
    (m : Runtime.Message) :
    ((logCodec codec).dec m).isSome = true ↔ IsLogMsg codec m :=
  rls_c_logCodec_is_aux codec m

theorem lTr_event {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : Nat) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P1 P2 P4) (q : Query)
    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    (EnumeratedNetwork.transitionEvent crypto
        (lTr wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
            (some q)).base = EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l) ∧
      ∀ msg sigs, EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l) =
        .message msg sigs →
        IsLogMsg codec msg) ∨ (EnumeratedNetwork.transitionEvent crypto
        (lTr wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
            (some q)).base = .interrupt ∧
      ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l) =
        .message msg sigs ∧ ¬ IsLogMsg codec msg) := by
  have hCL := child_labels wf pcall0 cparams crypto codec st
    ⟨.local_ id ctx l, abs⟩ (some q) trivial h1 rfl
  simp only at hCL
  rw [hCL.1]
  cases l with
  | interrupt =>
    left; rw [relabel_interrupt]
    exact ⟨rfl, fun msg sigs h => by simp [EnumeratedNetwork.transitionEvent] at h⟩
  | timeout t =>
    left; rw [relabel_timeout]
    exact ⟨rfl, fun msg sigs h => by simp [EnumeratedNetwork.transitionEvent] at h⟩
  | message a b msg d =>
    simp only
    by_cases hk : IsLogMsg codec msg
    · left
      rw [relabel_keep _ _ hk]
      refine ⟨rfl, fun msg' sigs h => ?_⟩
      simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq] at h
      rw [← h.1]; exact hk
    · right
      rw [relabel_drop _ _ _ _ _ hk]
      exact ⟨rfl, msg, _, rfl, hk⟩

theorem commitAt_not_msg {P1 : Type} (lpcall : AbstractLog.PrivateCall P1)
    (priv : P1) (id : Nat) (evt : Event) (u : LogAPI.UnsealQ)
    (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (h : (AbstractLog.commitAt lpcall priv id evt u c m).isSome = true) :
    ∃ msg sigs, evt = .message msg sigs := by
  cases evt with
  | message msg sigs => exact ⟨msg, sigs, rfl⟩
  | _ => simp [AbstractLog.commitAt] at h

theorem rls_c_decision_facts_live_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h5 : match tr.base with
      | .local_ dest _ _ =>
        ¬ RetiredMsg (pcall0.first.first (logCodec codec)) (lSt st) dest
          (EnumeratedNetwork.transitionEvent crypto tr.base)
      | .global _ => True) :
    match tr.base, qy with
    | .local_ id ctx _, some q =>
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      let L := st.extra.first.first
      let d0 := decision0 q ctx.checkRequest
      let d := decision codec evt q ctx.checkRequest
      let res := logRes wf pcall0 cparams crypto codec st tr qy
      let done := st.nodes[id]!.get!.first.first.done
      (res.isSome = true →
          match evt with | .message msg _ => IsLogMsg codec msg | _ => False) ∧
      (d0.isSome = true → res = d0) ∧
      (res.isSome = true ∧ res.get!.1 ∉ done → d0.isSome = true) ∧
      (d.isSome = true → Dafny.IMap.Mem L.log d.get!.1 ∧ d.get!.2 =
          (L.log d.get!.1).get!) ∧
      (¬ (match evt with | .message _ _ => True | _ => False) →
          d.isNone = true) ∧
      (∀ num, num ∈ done → Dafny.IMap.Mem L.log num) ∧
      (∀ num, Dafny.IMap.Mem L.log num ∧ (L.log num).get!.isSome = true →
        (L.log num).get!.get! ∈ L.vals)
    | _, _ => True := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨id, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  simp only at h1 h3 h5 ⊢
  have hCL := child_labels_le wf pcall0 cparams crypto codec st
    ⟨.local_ id ctx l, abs⟩ (some q) trivial h1 rfl
  have hCC := cCtx_shape wf crypto codec
    (⟨.local_ id ctx l, abs⟩ : Transition P1 P2 P4 Nonce) q trivial
  simp only at hCL hCC
  obtain ⟨hltr, _⟩ := hCL
  obtain ⟨hu, hc, hm, _⟩ := hCC
  obtain ⟨hNV, _, _, _, _, p5, _⟩ :=
      query_parts_nc wf pcall0 cparams crypto codec st id _ q h3 h1
  obtain ⟨pDone, pReq, pCert, pSec, pNow⟩ := p5
  replace pDone := (AbstractLog.doneInLog_iff _ _).1 pDone
  have hNow := (AbstractLog.nowCommitOkAt_iff _ _ _ _ _ _ _ _ _).1
    (pNow (edgeUnseal ctx.checkRequest) (edgeCheckW q) (edgeMergeW q))
  obtain ⟨n1, _, n3, n4⟩ := hNow.2 h5
  obtain ⟨_, _, _, e1, _, _⟩ := hNV
  have hres : logRes wf pcall0 cparams crypto codec st
      ⟨.local_ id ctx l, abs⟩ (some q) =
      AbstractLog.commitAt (pcall0.first.first (logCodec codec))
        st.extra.first.first.priv id
        (EnumeratedNetwork.transitionEvent crypto
          (lTr wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
              (some q)).base)
        (edgeUnseal ctx.checkRequest) (edgeCheckW q) (edgeMergeW q) := by
    simp only [logRes]
    rw [hltr]
    simp only [AbstractLog.commitCtx, hu, hc, hm, stepCheck]
  have hEv := lTr_event wf pcall0 cparams crypto codec st id ctx l abs q h1
  generalize EnumeratedNetwork.transitionEvent crypto
    (lTr wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
        (some q)).base = evt' at hres hEv
  rw [hres]
  generalize EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ id ctx l) = evt at *
  have hdoneL :
      (lSt st).nodes[id]!.get!.done = st.nodes[id]!.get!.first.first.done := by
    rw [e1, Option.get!_some]
  have hidL : id < (lSt st).nodes.length ∧
      (lSt st).nodes[id]!.isSome = true := by
    obtain ⟨⟨hl, _, _⟩, _, _⟩ := nodes_honest st
    rw [e1, hl]; exact ⟨h1.1, rfl⟩
  have hsome : ∀ r, AbstractLog.commitAt (pcall0.first.first (logCodec codec))
      st.extra.first.first.priv id evt'
      (edgeUnseal ctx.checkRequest) (edgeCheckW q) (edgeMergeW q) = some r →
      evt' = evt ∧ ∀ msg sigs, evt = .message msg sigs →
        IsLogMsg codec msg := by
    intro r hr
    rcases hEv with hE | ⟨hE, _⟩
    · exact hE
    · rw [hE] at hr; simp [AbstractLog.commitAt] at hr
  have hd0 : (decision0 q ctx.checkRequest).isSome = true →
      AbstractLog.commitAt (pcall0.first.first (logCodec codec))
        st.extra.first.first.priv id evt'
        (edgeUnseal ctx.checkRequest) (edgeCheckW q) (edgeMergeW q) =
          decision0 q ctx.checkRequest := by
    intro hs
    obtain ⟨r1, hm1⟩ := n1 hs
    rcases hEv with ⟨hE, _⟩ | ⟨hE, msg, sigs, hm, hn⟩
    · rw [hE]; exact r1
    · exfalso
      rw [hm] at hm1
      exact hn ((logCodec_is codec msg).mp hm1)
  have hdec : (decision codec evt q ctx.checkRequest).isSome = true →
      (decision0 q ctx.checkRequest).isSome = true ∨
      ∃ x, ReplicatedLogServiceImplementation.fetchedDecision codec evt
        q.first.first = some x ∧ decision codec evt q ctx.checkRequest = some x := by
    intro hs
    by_cases h0 : (decision0 q ctx.checkRequest).isSome = true
    · exact Or.inl h0
    · right
      simp only [decision, h0, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
      exact ⟨x, hx, hx⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hs
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨hE, hlog⟩ := hsome r hr
    obtain ⟨msg, sigs, hm⟩ := commitAt_not_msg _ _ _ _ _ _ _ hs
    rw [hE] at hm
    rw [hm]
    exact hlog msg sigs hm
  · exact hd0
  · rintro ⟨hs, hn⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨hE, _⟩ := hsome r hr
    rw [hE] at hs hn
    exact n4 ⟨hidL.1, hidL.2, hs, by rw [hdoneL]; exact hn⟩
  · intro hs
    rcases hdec hs with h0 | ⟨x, hx, hdx⟩
    · have : decision codec evt q ctx.checkRequest =
          decision0 q ctx.checkRequest := by simp only [decision, h0, ↓reduceIte]
      rw [this]
      exact n3 h0
    · rw [hdx]
      obtain ⟨_, depoch, cert, hck⟩ :=
          fetchedDecision_facts codec evt q.first.first x hx
      have hsec := pSec x.1 depoch 1 cert (by rw [hck]; rfl)
      rw [hck] at hsec
      obtain ⟨hc1, _, _, _⟩ := hsec
      obtain ⟨a, b, _⟩ := pCert x.1 depoch _ (hc1 rfl)
      exact ⟨a, b⟩
  · intro hn
    have h0 : (decision0 q ctx.checkRequest).isSome = false := by
      cases h : (decision0 q ctx.checkRequest).isSome
      · rfl
      · obtain ⟨_, hm1⟩ := n1 h
        exfalso; apply hn
        cases evt with
        | message msg sigs => trivial
        | _ => exact hm1.elim
    simp only [decision, h0, Bool.false_eq_true, ↓reduceIte]
    cases hf : ReplicatedLogServiceImplementation.fetchedDecision codec evt
        q.first.first with
    | none => rfl
    | some x =>
      exfalso; apply hn
      obtain ⟨msg, sigs, rfl⟩ :=
          (fetchedDecision_facts codec evt q.first.first x hf).1
      trivial
  · intro num hnum
    have := pDone hidL num (by rw [hdoneL]; exact hnum)
    exact this
  · intro num hnum
    exact pReq num hnum

theorem decision_facts {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st) :
    match tr.base, qy with
    | .local_ id ctx _, some q =>
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      let L := st.extra.first.first
      let d0 := decision0 q ctx.checkRequest
      let d := ReplicatedLogServiceRestriction.decision codec evt q ctx.checkRequest
      let res := logRes wf pcall0 cparams crypto codec st tr qy
      let done := st.nodes[id]!.get!.first.first.done
      let xn := st.nodes[id]!.get!.first.second.first.ledger
      (res.isSome = true →
          match evt with | .message msg _ => IsLogMsg codec msg | _ => False) ∧
      (d0.isSome = true ∧ d0.get!.1 ≥ xn.low → res = d0) ∧
      (res.isSome = true ∧ res.get!.1 ≥ xn.low ∧ d0.isSome = true → res = d0) ∧
      (res.isSome = true ∧ res.get!.1 ≥ xn.low ∧ res.get!.1 ∉ done →
          d0.isSome = true) ∧
      (d.isSome = true ∧ d.get!.1 ≥ xn.low →
        Dafny.IMap.Mem L.log d.get!.1 ∧ d.get!.2 = (L.log d.get!.1).get!) ∧
      (¬ (match evt with | .message _ _ => True | _ => False) →
          d.isNone = true) ∧
      (∀ num, num ∈ done → Dafny.IMap.Mem L.log num) ∧
      (∀ num, Dafny.IMap.Mem L.log num ∧ (L.log num).get!.isSome = true →
        (L.log num).get!.get! ∈ L.vals)
    | _, _ => True := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨id, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  simp only at h1 h3 ⊢
  by_cases hret : RetiredMsg (pcall0.first.first (logCodec codec)) (lSt st) id
    (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l))
  swap
  · have hL := rls_c_decision_facts_live_aux wf pcall0 cparams crypto codec st
      ⟨.local_ id ctx l, abs⟩ (some q) h1 rfl h3 hret
    simp only at hL
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hL
    exact ⟨a1, fun h => a2 h.1, fun h => a2 h.2.2, fun h => a3 ⟨h.1, h.2.2⟩,
      fun h => a4 h.1, a5, a6, a7⟩
  have hRC := rls_c_retired_commit_aux wf pcall0 cparams crypto codec st id _
      q h3 h1 h4 hret
  have hCL := child_labels_le wf pcall0 cparams crypto codec st
    ⟨.local_ id ctx l, abs⟩ (some q) trivial h1 rfl
  have hCC := cCtx_shape wf crypto codec
    (⟨.local_ id ctx l, abs⟩ : Transition P1 P2 P4 Nonce) q trivial
  simp only at hCL hCC
  obtain ⟨hltr, _⟩ := hCL
  obtain ⟨hu, hc, hm, _⟩ := hCC
  obtain ⟨hNV, _, _, _, _, p5, _⟩ :=
      query_parts wf pcall0 cparams crypto codec st id _ q h3 h1
  obtain ⟨pDone, pReq, pCert, pSec, _⟩ := p5
  replace pDone := (AbstractLog.doneInLog_iff _ _).1 pDone
  obtain ⟨_, _, _, e1, _, _⟩ := hNV
  have hres : logRes wf pcall0 cparams crypto codec st
      ⟨.local_ id ctx l, abs⟩ (some q) =
      AbstractLog.commitAt (pcall0.first.first (logCodec codec))
        st.extra.first.first.priv id
        (EnumeratedNetwork.transitionEvent crypto
          (lTr wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
              (some q)).base)
        (edgeUnseal ctx.checkRequest) (edgeCheckW q) (edgeMergeW q) := by
    simp only [logRes]
    rw [hltr]
    simp only [AbstractLog.commitCtx, hu, hc, hm, stepCheck]
  have hEv := lTr_event wf pcall0 cparams crypto codec st id ctx l abs q h1
  generalize EnumeratedNetwork.transitionEvent crypto
    (lTr wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
        (some q)).base = evt' at hres hEv
  rw [hres]
  generalize EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ id ctx l) = evt at *
  have hdoneL :
      (lSt st).nodes[id]!.get!.done = st.nodes[id]!.get!.first.first.done := by
    rw [e1, Option.get!_some]
  have hidL : id < (lSt st).nodes.length ∧
      (lSt st).nodes[id]!.isSome = true := by
    obtain ⟨⟨hl, _, _⟩, _, _⟩ := nodes_honest st
    rw [e1, hl]; exact ⟨h1.1, rfl⟩
  rcases evt with _ | _ | ⟨msg, sigs⟩
  · exact hret.2.2.elim
  · exact hret.2.2.elim
  simp only at hRC
  obtain ⟨hlow, hlog, hnc, hca⟩ := hRC
  have hres1 : ∀ r, AbstractLog.commitAt (pcall0.first.first (logCodec codec))
      st.extra.first.first.priv id evt'
      (edgeUnseal ctx.checkRequest) (edgeCheckW q) (edgeMergeW q) = some r →
      r.1 = ((pcall0.first.first (logCodec codec)).slotx msg).get! := by
    intro r hr
    rcases hEv with ⟨hE, _⟩ | ⟨hE, _⟩
    · rw [hE] at hr
      have := hca _ _ _ (by rw [hr]; rfl)
      rw [hr] at this; exact this
    · rw [hE] at hr; simp [AbstractLog.commitAt] at hr
  have hd01 : (decision0 q ctx.checkRequest).isSome = true → (decision0 q ctx.checkRequest).get!.1 =
        ((pcall0.first.first (logCodec codec)).slotx msg).get! :=
    hnc _ _ _
  unfold SeqNum at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact hlog
  · rintro ⟨hs, hge⟩
    exfalso; rw [hd01 hs] at hge; omega
  · rintro ⟨hs, hge, _⟩
    exfalso
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
    rw [hr, Option.get!_some, hres1 r hr] at hge; omega
  · rintro ⟨hs, hge, _⟩
    exfalso
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
    rw [hr, Option.get!_some, hres1 r hr] at hge; omega
  · rintro ⟨hs, hge⟩
    by_cases h0 : (decision0 q ctx.checkRequest).isSome = true
    · exfalso
      have : ReplicatedLogServiceRestriction.decision codec (.message msg sigs)
          q ctx.checkRequest = decision0 q ctx.checkRequest := by
        simp only [ReplicatedLogServiceRestriction.decision, h0, ↓reduceIte]
      rw [this, hd01 h0] at hge; omega
    · simp only [ReplicatedLogServiceRestriction.decision, h0,
          Bool.false_eq_true, ↓reduceIte] at hs ⊢
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
      rw [hx]
      obtain ⟨_, depoch, cert, hck⟩ :=
          fetchedDecision_facts codec _ q.first.first x hx
      have hsec := pSec x.1 depoch 1 cert (by rw [hck]; rfl)
      rw [hck] at hsec
      obtain ⟨hc1, _, _, _⟩ := hsec
      obtain ⟨a, b, _⟩ := pCert x.1 depoch _ (hc1 rfl)
      exact ⟨a, b⟩
  · intro hn; exact absurd trivial hn
  · intro num hnum
    exact pDone hidL num (by rw [hdoneL]; exact hnum)
  · intro num hnum
    exact pReq num hnum

theorem log_local {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st) :
    match tr.base, qy with
    | .local_ dest _ _, some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let res := logRes wf pcall0 cparams crypto codec st tr qy
      let ltr := lTr wf pcall0 cparams crypto codec st tr qy
      let lpcall := pcall0.first.first (logCodec codec)
      let L := st.extra.first.first
      let L' := st'.extra.first.first
      LogExtends L.log L'.log ∧
      (∀ n, Dafny.IMap.Mem L'.log n ∧ ¬ Dafny.IMap.Mem L.log n →
        (L'.log n).get!.isSome = true → (L'.log n).get!.get! ∈ L'.vals) ∧
      (∀ n n', Dafny.IMap.Mem L'.log n ∧ ¬ Dafny.IMap.Mem L.log n ∧
        Dafny.IMap.Mem L'.log n' ∧ ¬ Dafny.IMap.Mem L.log n' → n = n') ∧
      (∀ n, Dafny.IMap.Mem L'.log n ∧ ¬ Dafny.IMap.Mem L.log n →
        tr.abs.first.first.decision.isSome = true ∧
          n = tr.abs.first.first.decision.get!.1) ∧
      L'.vals ⊆ L.vals ∪ {v | ∃ num e pf,
        AbstractLog.ValidContextPfAt lpcall L.priv ltr (num, e, pf, some v)} ∧
      st'.nodes.length = st.nodes.length ∧
      (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
        st'.nodes[i]!.isSome = true ∧
        let done :=
          if i = dest ∧ res.isSome = true then st.nodes[i]!.get!.first.first.done ∪ {res.get!.1}
          else st.nodes[i]!.get!.first.first.done
        st'.nodes[i]!.get!.first.first.done ⊆ done ∧
        (∀ n, n ∈ done ∧ n ≥ q.first.second.first.low () →
            n ∈ st'.nodes[i]!.get!.first.first.done))
    | _, _ => True := by
  have hctx := context_ok wf pcall0 cparams crypto codec st tr qy h1 h2 h3
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  simp only at h1 h3 ⊢
  have hCS := child_step_frame wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial
  have hCL := child_labels_le wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial h1 rfl
  have hCC := cCtx_shape wf crypto codec
    (⟨.local_ dest ctx l, abs⟩ : Transition P1 P2 P4 Nonce) q trivial
  obtain ⟨⟨hlenL, _, _⟩, hsomeN, hgetN⟩ := nodes_honest st
  simp only at hCS hCL hCC
  obtain ⟨_, _, _, hxv, _, _, hlen, hsome, hnode⟩ := hCS
  obtain ⟨hltr, _⟩ := hCL
  obtain ⟨_, _, _, _, _, _, _, _, hCClow⟩ := hCC
  have hL : dest < (lSt st).nodes.length ∧
      (lSt st).nodes[dest]!.isSome = true :=
    ⟨by rw [hlenL]; exact h1.1, by rw [(hsomeN dest h1.1).1]; exact h1.2⟩
  have hX :
      (nextState wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      (some q)).extra.first.first
      = AbstractLog.nextExtra (pcall0.first.first (logCodec codec)) crypto
          (logCodec codec) (lSt st)
          (lTr wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
              (some q)) := by
    rw [hxv]
    have hb := congrArg AbstractNetwork.Transition.base hltr
    simp only at hb
    rw [AbstractLog.nextBase_old]
    rw [hb]
    simp only []
    rw [LeafStep.ite_false_c (fun h => h hL)]
  generalize hT :
    lTr wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ (some q) =
    ltr at hX hctx hltr
  have habs : ltr.abs = abs.first.first := by rw [hltr]
  have hX1 :
      (nextState wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      (some q)).extra.first.first.log
      = AbstractLog.nextLog (pcall0.first.first (logCodec codec))
        (lSt st) ltr := by
    rw [hX]; rfl
  have hX2 :
      (nextState wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      (some q)).extra.first.first.vals
      = AbstractLog.propVals (AbstractLog.nextProps
        (pcall0.first.first (logCodec codec)) (lSt st) ltr) := by
    rw [hX]; rfl
  have hvals :
      (nextState wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      (some q)).extra.first.first.vals
      ⊆ st.extra.first.first.vals ∪ {v | ∃ num e pf,
          AbstractLog.ValidContextPfAt (pcall0.first.first (logCodec codec))
            st.extra.first.first.priv ltr (num, e, pf, some v)} := by
    intro v hv
    rw [hX2] at hv
    obtain ⟨n, e, hp⟩ := hv
    unfold AbstractLog.nextProps at hp
    rcases hp with hp | ⟨-, pf, hu⟩
    · left; exact ⟨n, e, by split_ifs at hp <;> [exact hp.1; exact hp]⟩
    · right; exact ⟨n, e, pf, hu⟩
  have hlog :
      (nextState wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      (some q)).extra.first.first.log = st.extra.first.first.log ∨
      (abs.first.first.decision.isSome = true ∧ ¬ Dafny.IMap.Mem
       st.extra.first.first.log abs.first.first.decision.get!.1 ∧
       (abs.first.first.decision.get!.2.2.isSome = true →
         abs.first.first.decision.get!.2.2.get! ∈
           (nextState wf pcall0 cparams crypto codec st
               ⟨.local_ dest ctx l, abs⟩ (some q)).extra.first.first.vals) ∧
       (nextState wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        (some q)).extra.first.first.log
        = Dafny.IMap.update st.extra.first.first.log
          abs.first.first.decision.get!.1
          abs.first.first.decision.get!.2.2) := by
    rw [hX1, hX2]
    unfold AbstractLog.nextLog
    rw [habs]
    by_cases hc : abs.first.first.decision.isSome = true ∧
        ¬ ((lSt st).extra.log abs.first.first.decision.get!.1).isSome = true ∧
        (pcall0.first.first (logCodec codec)).certified
          (AbstractLog.nextPriv (pcall0.first.first (logCodec codec)) (lSt st)
            ltr)
          abs.first.first.decision.get!.1 abs.first.first.decision.get!.2.1 =
          some abs.first.first.decision.get!.2.2 ∧
        (abs.first.first.decision.get!.2.2.isSome = true →
          abs.first.first.decision.get!.2.2.get! ∈ AbstractLog.propVals
            (AbstractLog.nextProps (pcall0.first.first (logCodec codec))
            (lSt st) ltr))
    · rw [LeafStep.ite_true_c hc]
      exact Or.inr ⟨hc.1, hc.2.1, hc.2.2.2, rfl⟩
    · rw [LeafStep.ite_false_c hc]
      exact Or.inl rfl
  have hb := congrArg AbstractNetwork.Transition.base hltr
  simp only at hb
  have hres : logRes wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ (some q) =
      AbstractLog.commitCtx (pcall0.first.first (logCodec codec))
        (lSt st).extra.priv (EnumeratedNetwork.transitionEvent crypto ltr.base) ltr := by
    simp only [logRes]; rw [hT]; rfl
  rw [hres]
  refine ⟨?_, ?_, ?_, ?_, ?_, hlen, ?_⟩
  · intro n hn
    rcases hlog with hl | ⟨_, hnm, _, hl⟩
    · rw [hl]; exact ⟨hn, rfl⟩
    · rw [hl]
      have hne : n ≠ abs.first.first.decision.get!.1 := fun h => hnm (h ▸ hn)
      refine ⟨(Dafny.IMap.mem_update _ _ _ _).mpr (Or.inr hn), ?_⟩
      rw [Dafny.IMap.update_ne _ _ _ _ hne]
  · rintro n ⟨hn1, hn2⟩ hs
    rcases hlog with hl | ⟨_, _, hv, hl⟩
    · rw [hl] at hn1; exact absurd hn1 hn2
    · rw [hl] at hn1 hs ⊢
      rcases (Dafny.IMap.mem_update _ _ _ _).mp hn1 with he | he
      · subst he
        rw [Dafny.IMap.update_same] at hs ⊢
        exact hv hs
      · exact absurd he hn2
  · rintro n n' ⟨hn1, hn2, hn3, hn4⟩
    rcases hlog with hl | ⟨_, _, _, hl⟩
    · rw [hl] at hn1; exact absurd hn1 hn2
    · rw [hl] at hn1 hn3
      rcases (Dafny.IMap.mem_update _ _ _ _).mp hn1 with he | he
      · rcases (Dafny.IMap.mem_update _ _ _ _).mp hn3 with he' | he'
        · rw [he, he']
        · exact absurd he' hn4
      · exact absurd he hn2
  · rintro n ⟨hn1, hn2⟩
    rcases hlog with hl | ⟨hd, _, _, hl⟩
    · rw [hl] at hn1; exact absurd hn1 hn2
    · rw [hl] at hn1
      rcases (Dafny.IMap.mem_update _ _ _ _).mp hn1 with he | he
      · exact ⟨hd, he⟩
      · exact absurd he hn2
  · exact hvals
  · intro i hi
    refine ⟨by rw [hsome i hi.1]; exact hi.2, ?_⟩
    have hv := (hnode i hi).1
    rw [hT] at hv
    rw [hv]
    have hg := (hgetN i hi).1
    rw [← hg]
    unfold AbstractLog.nextNode
    rw [hb]
    simp only
    by_cases hid : i = dest
    · subst hid
      simp only [↓reduceIte, true_and]
      unfold AbstractLog.nextNodeLocal
      simp only
      rw [hb]
      simp only
      refine ⟨fun n hn => hn.1, fun n hn => ⟨hn.1, Or.inl ?_⟩⟩
      intro hr
      simp only [AbstractLog.retired, AbstractLog.Retires, Set.mem_ofPred_eq]
          at hr
      rw [hb] at hr
      have hlow := hCClow
      simp only at hr
      have := hr.1
      rw [hlow] at this
      have := hn.2
      unfold SeqNum at *
      omega
    · simp only [hid, ↓reduceIte, false_and]
      exact ⟨le_refl _, fun n hn => hn.1⟩

theorem store_keeps (node : AbstractCore.Node) (f : Option
        (SeqNum × Nat × ValueCertificate)) :
    ∀ m, m ∈ node.fetched →
      m ∈ (AbstractCore.store node f).fetched ∧
        (AbstractCore.store node f).fetched.get! m =
        node.fetched.get! m := by
  intro m hm
  unfold AbstractCore.store
  rcases f with _ | fv
  · exact ⟨hm, rfl⟩
  simp only
  split_ifs with hc
  · have hne : m ≠ fv.1 := fun h => hc.2 (h ▸ hm)
    refine ⟨(Dafny.Map.mem_insert _ _ _ _).mpr (Or.inr hm), ?_⟩
    simp only [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ hne]
  · exact ⟨hm, rfl⟩

theorem mc_local {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true) :
    match tr.base with
    | .local_ _ _ _ =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let mpcall := mpc pcall0 codec
      st'.extra.first.second.second.params = st.extra.first.second.second.params ∧
      (∀ num cert, (mpcall.ckcheck st.extra.first.second.first.priv num cert).isSome =
        true → mpcall.ckcheck st'.extra.first.second.first.priv num cert =
          mpcall.ckcheck st.extra.first.second.first.priv num cert) ∧
      st'.nodes.length = st.nodes.length ∧
      (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
        st'.nodes[i]!.isSome = true)
    | .global _ => True := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  obtain ⟨-, -, -, -, -, -, hlen, hsome, -⟩ :=
    child_step_frame wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ (some q) trivial
  obtain ⟨S1, T1, S2, T2, e1, e2, -, -, -, -, hx⟩ :=
    core_extra_step wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ (some q) dest ctx l rfl
  simp only at h1 ⊢
  refine ⟨?_, ?_, hlen, ?_⟩
  · rw [hx, cr_nextBase_params, e2]
  · intro num cert hc
    rw [hx]
    have := lm_nextBase_ckcheck
      (pcall0.first.second.first (AbstractProtocol2Sum.codec1 (coreCodec codec))) crypto
      (AbstractProtocol2Sum.codec1 (coreCodec codec)) S1 T1 num cert (by rw [e1]; exact hc)
    rw [e1] at this
    exact this
  · intro i hi
    rw [hsome i hi.1]; exact hi.2

theorem issuers_next {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (dest : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P1 P2 P4)
    (q : Query)
    (h1 : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :
    issuers (nextState wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      (some q)) = issuers st := by
  have h := mc_local wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
    (some q) h1 rfl
  simp only at h
  unfold issuers
  rw [h.1]

theorem core_nextBase_params {P2 Nonce : Type} (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2) (mtr : AbstractCore.Transition P2 Nonce) :
    (AbstractCore.nextBase pcall crypto codec mst mtr).params = mst.extra.params := by
  unfold AbstractCore.nextBase
  split
  · rfl
  · split <;> rfl

theorem issuers_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) :
    issuers (nextState wf pcall0 cparams crypto codec st tr qy) = issuers st := by
  rcases tr with ⟨⟨g⟩ | ⟨dest, ctx, l⟩, abs⟩
  · have h := child_step_global wf pcall0 cparams crypto codec st ⟨.global g, abs⟩
      qy trivial
    unfold issuers
    rw [h.2.2.2.1]
  · obtain ⟨S1, T1, S2, T2, e1, e2, -, -, -, -, hx⟩ :=
      core_extra_step wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy dest ctx l rfl
    unfold issuers
    rw [hx, cr_nextBase_params, e2]

theorem issuers_next' {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true) :
    issuers (nextState wf pcall0 cparams crypto codec st tr qy) = issuers st := by
  have h := mc_local wf pcall0 cparams crypto codec st tr qy h1 h2
  rcases tr with ⟨⟨g⟩ | ⟨dest, ctx, l⟩, abs⟩
  · exact h1.elim
  · simp only at h
    unfold issuers
    rw [h.1]

theorem xc_local {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    match tr.base, qy with
    | .local_ dest ctx _, some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      st'.nodes.length = st.nodes.length ∧
      (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
        st'.nodes[i]!.isSome = true ∧
        st'.nodes[i]!.get!.first.second.first.ledger =
          (if i = dest ∧
              ¬ (match evt with | .timeout _ => True | _ => False) then
            stepLedger wf pcall0 codec st dest evt q ctx.checkRequest
          else st.nodes[i]!.get!.first.second.first.ledger))
    | _, _ => True := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  have hCS := child_step_local (hcore := hcore) wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial
  have hCL := child_labels wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial h1 rfl
  have hCC := cCtx_shape wf crypto codec
    (⟨.local_ dest ctx l, abs⟩ : Transition P1 P2 P4 Nonce) q trivial
  obtain ⟨⟨_, hlenM, _⟩, _, _⟩ := nodes_honest st
  simp only at hCS hCL hCC h1 ⊢
  obtain ⟨_, _, _, _, _, _, hlen, hsome, hnode⟩ := hCS
  obtain ⟨_, hmtr, _⟩ := hCL
  obtain ⟨_, _, _, hrec, hrun, hwf, _, hstab, _⟩ := hCC
  refine ⟨hlen, fun i hi => ⟨by rw [hsome i hi.1]; exact hi.2, ?_⟩⟩
  rw [← CoreView.mergeNode_ledger, (hnode i hi).2.1, hmtr]
  simp only [AbstractCore.nextNode]
  by_cases hid : i = dest
  · subst hid
    simp only [↓reduceIte, true_and]
    rw [rls_cmc_ledger_at, hrec, hrun, hwf, hstab]
    simp only [stepCheck]
    cases l with
    | timeout t =>
      rw [coreLabel_timeout, LeafStep.ite_true_c trivial]
      simp [EnumeratedNetwork.transitionEvent]
    | interrupt =>
      rw [coreLabel_interrupt, LeafStep.ite_false_c (fun h => h)]
      simp [EnumeratedNetwork.transitionEvent, stepLedger, stepLedger0, period]
      rfl
    | message created src msg presigs =>
      rw [ite_eq_right_of_eq_false _ _ (by
        rcases coreLabel_message codec created src msg presigs with h | h <;> rw [h])]
      simp [EnumeratedNetwork.transitionEvent, stepLedger, stepLedger0, period]
      rfl
  · simp only [hid, ↓reduceIte, false_and]; rfl

theorem wm_local {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    match tr.base, qy with
    | .local_ dest ctx _, some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      ∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
        st'.nodes[i]!.get!.first.second.second.wm =
          (if i = dest ∧ ¬ (match evt with | .timeout _ => True | _ => False) then
            (AbstractCore.raise (CoreView.mergeNode st.nodes[i]!.get!.first.second)
              (stepCertified codec evt q ctx.checkRequest)).wm
          else st.nodes[i]!.get!.first.second.second.wm) ∧
        st'.nodes[i]!.get!.first.second.second.wmcert =
          (if i = dest ∧ ¬ (match evt with | .timeout _ => True | _ => False) then
            (AbstractCore.raise (CoreView.mergeNode st.nodes[i]!.get!.first.second)
              (stepCertified codec evt q ctx.checkRequest)).wmcert
          else st.nodes[i]!.get!.first.second.second.wmcert)
    | _, _ => True := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  have hCS := child_step_local (hcore := hcore) wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial
  have hCL := child_labels wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial h1 rfl
  have hCC := cCtx_certified wf crypto codec
    (⟨.local_ dest ctx l, abs⟩ : Transition P1 P2 P4 Nonce) q trivial
  simp only at hCS hCL hCC h1 ⊢
  obtain ⟨_, _, _, _, _, _, _, _, hnode⟩ := hCS
  obtain ⟨_, hmtr, _⟩ := hCL
  intro i hi
  rw [← CoreView.mergeNode_wm, ← CoreView.mergeNode_wmcert, (hnode i hi).2.1, hmtr]
  simp only [AbstractCore.nextNode]
  by_cases hid : i = dest
  · subst hid
    simp only [↓reduceIte, true_and]
    obtain ⟨w1, w2⟩ := mc_wm (mpc pcall0 codec) crypto (coreCodec codec)
      (mSt st) i (cCtx wf crypto codec ⟨.local_ i ctx l, abs⟩ q).first.second
      (coreLabel codec l) (mergeT abs.first.second)
      (CoreView.mergeNode st.nodes[i]!.get!.first.second)
    rw [hCC] at w1 w2
    simp only [stepCheck] at w1 w2
    cases l with
    | timeout t =>
      simp only [coreLabel_timeout, ↓reduceIte] at w1 w2 ⊢
      simp only [EnumeratedNetwork.transitionEvent, not_true_eq_false, ↓reduceIte]
      exact ⟨w1, w2⟩
    | interrupt =>
      simp only [coreLabel_interrupt] at w1 w2 ⊢
      rw [LeafStep.ite_false_c (fun h => h)] at w1 w2
      simp only [EnumeratedNetwork.transitionEvent, not_false_eq_true, ↓reduceIte] at w1 w2 ⊢
      exact ⟨w1, w2⟩
    | message created src msg presigs =>
      simp only [EnumeratedNetwork.transitionEvent] at w1 w2 ⊢
      rcases coreLabel_message codec created src msg presigs with h | h <;>
        rw [h] at w1 w2 ⊢ <;>
        rw [LeafStep.ite_false_c (fun h => h)] at w1 w2 <;>
        simp only [not_false_eq_true, ↓reduceIte] <;>
        exact ⟨w1, w2⟩
  · simp only [hid, ↓reduceIte, false_and]; exact ⟨rfl, rfl⟩

theorem wrap_local {Nonce C S N : Type} (c0 : C)
    (st : ProofBuilder.AbstractState S N)
    (dest : Nat) (c : C) (l : EnumeratedNetwork.LocalTransition Nonce) :
    ∃ c', AbstractProtocol2OptionalBroadcast.wrapTransition c0 st
      (.local_ dest c l) = .local_ dest c' l := by
  simp only [AbstractProtocol2OptionalBroadcast.wrapTransition]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem child_dests {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (dest : Nat) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P1 P2 P4) (qy : Option Query) :
    (∃ c l', (lTr wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy).base = .local_ dest c l') ∧
    (∃ c l', (mTr wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy).base = .local_ dest c l') ∧
    (∃ c l', (eTr wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy).base = .local_ dest c l') := by
  have hR : ∃ c,
      (rTr wf pcall0 cparams crypto codec ⟨.local_ dest ctx l, abs⟩ qy).base =
      .local_ dest c l := by
    simp only [rTr, ProofBuilder.restrictTransition]
    exact ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := hR
  refine ⟨?_, ⟨_, _, rfl⟩, ?_⟩ <;>
  simp only [lTr, eTr, oTr, AbstractProtocol2OptionalBroadcast.transition1,
    AbstractProtocol2OptionalBroadcast.transition2] <;>
  rw [hc] <;>
  obtain ⟨c1, e1⟩ := wrap_local
      (cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).ctx0
        st
      dest c l
  · obtain ⟨l1, f1⟩ : ∃ l1, AbstractProtocol2OptionalBroadcast.lockstep1 codec
        (.local_ dest c1 l) =
        .local_ dest c1.first l1 := ⟨_, lockstep1_local _ _ _ _⟩
    rw [e1, f1]
    obtain ⟨c2, e2⟩ := wrap_local
      (cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M)
          (Nonce := Nonce) wf).ctx0.first
      (AbstractProtocol2OptionalBroadcast.state1 st) dest c1.first l1
    rw [e2, lockstep1_local]
    exact ⟨_, _, rfl⟩
  · rw [e1, lockstep2_local]
    exact ⟨_, _, rfl⟩

theorem byzantine_local {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ =>
          ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
      | .global _ => False) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.extra.first.first = st.extra.first.first ∧
    st'.extra.first.second = st.extra.first.second ∧
    st'.extra.second = st.extra.second ∧
    st'.nodes = st.nodes := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  simp only at h1
  have hCS := child_step_frame wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy trivial
  obtain ⟨⟨hlenL, -, hlenE⟩, hsomeN, hgetN⟩ := nodes_honest st
  obtain ⟨⟨cL, lL, hL⟩, ⟨cM, lM, hM⟩, ⟨cE, lE, hE⟩⟩ :=
    child_dests wf pcall0 cparams crypto codec st dest ctx l abs qy
  have nh : ∀ (n : Nat) (f : Nat → Bool), n = st.nodes.length →
      (∀ i, i < st.nodes.length → f i = st.nodes[i]!.isSome) →
      ¬ (dest < n ∧ f dest = true) := by
    intro n f hn hf hc
    subst hn
    exact h1 ⟨hc.1, by rw [← hf dest hc.1]; exact hc.2⟩
  have nL := nh _ _ hlenL (fun i hi => (hsomeN i hi).1)
  have nE := nh _ _ hlenE (fun i hi => (hsomeN i hi).2.2)
  simp only at hCS ⊢
  obtain ⟨_, _, _, hxv, -, hxe, hlen, hsome, hnode⟩ := hCS
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hxv]; simp only [AbstractLog.nextBase_old, hL, nL, not_false_eq_true,
        ↓reduceIte]; rfl
  · obtain ⟨S1, T1, S2, T2, e1, e2, ⟨c1, l1, hT1⟩, ⟨c2, l2, hT2⟩, ⟨n1, s1⟩, ⟨n2, s2⟩, hx⟩ :=
      core_extra_step wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy dest ctx l rfl
    have g1 : ¬ ∃ node, HonestNode S1.nodes dest node := by
      rw [honestNode_iff_guard, n1, s1]; exact h1
    have g2 : ¬ ∃ node, HonestNode S2.nodes dest node := by
      rw [honestNode_iff_guard, n2, s2]; exact h1
    rw [hx]
    simp only [AbstractLogManager.nextBase, AbstractCoreReq.nextBase, hT1, hT2, g1, g2,
      not_false_eq_true, ↓reduceIte, e1, e2]
  · rw [hxe]; simp only [AbstractEpochs.nextBase_old, hE, nE, not_false_eq_true,
        ↓reduceIte]; rfl
  · apply List.ext_getElem hlen
    intro i hi1 hi2
    have e1 := getElem!_pos (nextState wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy).nodes i hi1
    have e2 := getElem!_pos st.nodes i hi2
    rw [← e1, ← e2]
    cases hs : st.nodes[i]! with
    | none =>
      have := hsome i hi2
      rw [hs] at this
      cases hs' : (nextState wf pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ qy).nodes[i]!
      · rfl
      · rw [hs'] at this; simp at this
    | some n =>
      have hi : i < st.nodes.length ∧ st.nodes[i]!.isSome = true :=
          ⟨hi2, by rw [hs]; rfl⟩
      have hne : i ≠ dest := fun h => h1 (h ▸ hi)
      obtain ⟨hv, -, he⟩ := hnode i hi
      have hc := childStepOtherCore wf pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy dest ctx l rfl i hi hne
      have := hsome i hi2
      rw [hs] at this
      obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp this
      rw [hn'] at hv hc he ⊢
      rw [hs] at hv hc he
      simp only [Option.get!_some] at hv hc he
      simp only [AbstractLog.nextNode, AbstractEpochs.nextNode, hL, hE, hne, ↓reduceIte] at hv hc he
      congr 1
      rcases n' with ⟨⟨a, b⟩, c⟩
      rcases n with ⟨⟨a', b'⟩, c'⟩
      simp only at hv hc he
      rw [hv, hc, he]

theorem authentic_of_vouched {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (x : ProtocolDefinitions.Value) (hx : x ∈ vouchedValsOf st) :
    Authentic st x :=
  fun cv hcv => ⟨x, hx, hcv⟩

theorem batchUnseal_vouchedF (V : Set (ViewProof × ProtocolDefinitions.Value))
    (hF : ∀ P v v', (P, v) ∈ V → (P, v') ∈ V → v = v')
    (u : ViewProof → Option ProtocolDefinitions.Value) (P : ViewProof)
    (v : ProtocolDefinitions.Value)
    (hu : ReplicatedLogServiceImplementation.batchUnseal u P = some v)
    (hp : ∀ x ∈ piecesOf P v, x ∈ V) :
    ReplicatedLogServiceImplementation.batchUnseal
      (fun q => vouchedCheck V q ()) P = some v := by
  have hvc : ∀ q w, (q, w) ∈ V → vouchedCheck V q () = some w := by
    intro q w h
    have he : ∃ w', (q, w') ∈ V := ⟨w, h⟩
    unfold vouchedCheck
    rw [dite_eq_left he]
    exact congrArg some (hF _ _ _ (Classical.choose_spec he) h)
  have hmap : ∀ (ps : List ViewProof) (vs : List ProtocolDefinitions.Value),
      ps.mapM u = some vs → (∀ x ∈ ps.zip vs, x ∈ V) →
      ps.mapM (fun q => vouchedCheck V q ()) = some vs := by
    intro ps
    induction ps with
    | nil => intro vs h _; simpa using h
    | cons p ps ih =>
      intro vs h hz
      rcases hp1 : u p with _ | a
      · simp [hp1] at h
      rcases hps : ps.mapM u with _ | bs
      · simp [hp1, hps] at h
      have h' : a :: bs = vs := by simpa [hp1, hps] using h
      subst h'
      have ha := hvc p a (hz (p, a) (by simp))
      have hb := ih bs hps (fun x hx => hz x (by simp [hx]))
      simp [ha, hb]
  unfold ReplicatedLogServiceImplementation.batchUnseal at hu ⊢
  unfold piecesOf at hp
  by_cases hb : ClientValueCodec.isBatch P = true
  · rw [ite_eq_left hb] at hu hp ⊢
    obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.1 hu
    rw [ClientValueCodec.batchValues_encodeBatch] at hp
    rw [hmap _ _ hvs hp]
    rfl
  · rw [ite_eq_right hb] at hu hp ⊢
    exact hvc P v (hp _ (List.mem_singleton_self _))

theorem new_logAuthentic {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    LogExtends st.extra.first.first.log st'.extra.first.first.log ∧
    LogBounded st'.extra.first.first.log ∧
    ValsAuthentic st' st'.extra.first.first.vals ∧
    LogAuthentic st' st'.extra.first.first.log := by
  have hLL := log_local wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  simp only at hLL ⊢
  obtain ⟨hext, _, huniq, _, _, _, _⟩ := hLL
  obtain ⟨⟨b, hb⟩, _⟩ := h4
  refine ⟨hext, ?_, fun v hv => authentic_of_vouched _ v (Or.inl hv),
    fun n hn => authentic_of_vouched _ _ (Or.inr ⟨n, ?_⟩)⟩
  · by_cases hex :
        ∃ k, Dafny.IMap.Mem (nextState wf pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ (some q)).extra.first.first.log k ∧
          ¬ Dafny.IMap.Mem st.extra.first.first.log k
    · obtain ⟨k, hk⟩ := hex
      refine ⟨max b (k + 1), fun n hn => ?_⟩
      by_cases hold : Dafny.IMap.Mem st.extra.first.first.log n
      · exact lt_of_lt_of_le (hb n hold) (le_max_left _ _)
      · have := huniq n k ⟨hn, hold, hk.1, hk.2⟩
        subst this
        exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    · refine ⟨b, fun n hn => ?_⟩
      by_cases hold : Dafny.IMap.Mem st.extra.first.first.log n
      · exact hb n hold
      · exact absurd ⟨n, hn, hold⟩ hex
  · obtain ⟨hm, hs⟩ := hn
    unfold Dafny.IMap.Mem at hm
    revert hm hs
    generalize (nextState wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ (some q)).extra.first.first.log n = o
    intro hm hs
    rcases o with _ | (_ | x)
    · simp at hm
    · simp at hs
    · rfl

theorem mc_decompose2 {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
    let node4 := mcNode4 pcall crypto mst mtr node
    n'.top = node4.top ∧ n'.sent = node4.sent ∧
    n'.epoch = node4.epoch ∧
    (match mtr.base with
     | .local_ _ ctx _ =>
       (¬ MCStabilizes pcall mst.extra.priv node.ledger.low (ctx.stable) →
         n'.held = node4.held ∧ n'.load = node4.load ∧
           n'.allocation = node4.allocation ∧
         n'.fetched = node4.fetched ∧
         n'.arrivals = node4.arrivals ∧ n'.inflight = node4.inflight ∧
           n'.since = node4.since)
     | .global _ => True) := by
  rcases mtr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  have hP := mc_post pcall crypto codec mst ⟨.local_ dest ctx l, abs⟩ node h1
  have hL :=
    LeafStep.step_low ctx.wellformed mst.extra.params.issuers mst.extra.params.period node.ledger
    (ctx.record) (ctx.run)
  dsimp only at hP ⊢
  obtain ⟨_, hl5, _, se, ep, _, tp, _, _, hif, _⟩ := hP
  have h54 : (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).top =
        (mcNode4 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).top ∧
      (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).sent =
        (mcNode4 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).sent ∧
      (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).epoch =
        (mcNode4 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).epoch ∧
      (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).held =
        (mcNode4 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).held ∧
      (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).load =
        (mcNode4 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).load ∧
      (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).allocation =
        (mcNode4 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).allocation ∧
      (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).fetched =
        (mcNode4 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).fetched ∧
      (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).arrivals =
        (mcNode4 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).arrivals ∧
      (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).inflight =
        (mcNode4 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).inflight ∧
      (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).since =
        (mcNode4 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).since :=
    ⟨AbstractCore.raise_top _ _, AbstractCore.raise_sent _ _, AbstractCore.raise_epoch _ _,
      AbstractCore.raise_held _ _, AbstractCore.raise_load _ _,
      AbstractCore.raise_allocation _ _, AbstractCore.raise_fetched _ _,
      AbstractCore.raise_arrivals _ _, AbstractCore.raise_inflight _ _,
      AbstractCore.raise_since _ _⟩
  obtain ⟨a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h54
  rw [hl5, hL] at hif
  refine ⟨tp.trans a2, se.trans a3, ep.trans a4, fun hc => ?_⟩
  rw [LeafStep.ite_false_c hc] at hif
  have e := fun {α : Type} (f : AbstractCore.Node → α) => congrArg f hif
  exact ⟨(e AbstractCore.Node.held).trans a5,
    (e AbstractCore.Node.load).trans a6,
    (e AbstractCore.Node.allocation).trans a7,
      (e AbstractCore.Node.fetched).trans a8,
    (e AbstractCore.Node.arrivals).trans a9,
      (e AbstractCore.Node.inflight).trans a10,
    (e AbstractCore.Node.since).trans a11⟩

theorem log_rule_clauses {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st) :
    (match tr.base with
     | .local_ dest _ _ =>
       let st' := nextState wf pcall0 cparams crypto codec st tr qy
       let ltr := lTr wf pcall0 cparams crypto codec st tr qy
       ∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true ∧
           i < st'.nodes.length ∧ st'.nodes[i]!.isSome = true →
         flags st'.nodes[i]!.get!.first.first ⊆
           flags st.nodes[i]!.get!.first.first ∪
             (if i = dest then
               {f | match ltr.base with
                    | .local_ _ lctx _ => ¬ lctx.stop f.2.1 = true
                    | .global _ => False}
             else ∅)
     | .global _ => True) ∧
    (match tr.base, qy with
     | .local_ dest ctx _, some q =>
       let ltr := lTr wf pcall0 cparams crypto codec st tr qy
       let lpcall := pcall0.first.first (logCodec codec)
       let levt := EnumeratedNetwork.transitionEvent crypto ltr.base
       match ltr.base with
       | .local_ _ lctx (.message _ _ _ _) =>
         match levt with
         | .message msg sigs =>
           lpcall.entered lctx.unseal_ lctx.checkEpoch lctx.merge
             st.extra.first.first.priv dest msg sigs =
             q.first.first.nowEntered (edgeUnseal ctx.checkRequest)
               (edgeCheckW q) (edgeMergeW q)
         | _ => False
       | _ => True
     | _, _ => True) := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
    simp only at h1 h3 ⊢
    set tr : Transition P1 P2 P4 Nonce := ⟨.local_ dest ctx l, abs⟩ with htr
    have hb : tr.base = .local_ dest ctx l := rfl
    obtain ⟨-, -, -, -, -, hnodes⟩ :=
      childStepLocalAuxF wf pcall0 cparams crypto codec st tr
        (some q) dest ctx l hb
    have hlb := ltrBase wf pcall0 cparams crypto codec st tr q dest ctx l hb h1
    obtain ⟨-, -, hg⟩ := nodes_honest st
    refine ⟨fun i ⟨hi, his, _, _⟩ => ?_, ?_⟩
    · rw [(hnodes i ⟨hi, his⟩).1, ← (hg i ⟨hi, his⟩).1]
      intro f hf
      simp only [flags] at hf ⊢
      unfold AbstractLog.nextNode at hf
      rw [hlb] at hf ⊢
      by_cases hid : i = dest
      · subst hid
        simp only [↓reduceIte] at hf ⊢
        unfold AbstractLog.nextNodeLocal at hf
        rw [hlb] at hf
        simp only at hf
        rcases nextFlagsSub _ _ _ _ _ _ f hlb hf with h | h
        · exact Or.inl h
        · exact Or.inr h.2
      · simp only [hid, ↓reduceIte] at hf ⊢
        exact Or.inl hf
    · obtain ⟨-, hp, -⟩ :=
          query_parts wf pcall0 cparams crypto codec st dest _ q h3 h1
      have hent := hp.2.2.2.2.1 (edgeUnseal ctx.checkRequest) (edgeCheckW q) (edgeMergeW q)
      obtain ⟨hcu, hcc, hcm, -⟩ := cCtx_shape wf crypto codec tr q trivial
      rw [hlb]
      cases l with
      | message c s m p =>
        rcases hd : codec.dec m with _ | ((v | v) | v)
        · simp only [hd]
        · simp only [hd, EnumeratedNetwork.transitionEvent]
          rw [hent]
          simp only [EnumeratedNetwork.transitionEvent, hcu, hcc, hcm, stepCheck]
          rfl
        · simp only [hd]
        · simp only [hd]
      | interrupt => trivial
      | timeout t => trivial

theorem active_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st) :
    match tr.base, qy with
    | .local_ id _ _, some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let c := cCtx wf crypto codec tr q
      let marks := c.first.second.proposed
      let ent := c.first.second.entered
      st'.nodes.length = st.nodes.length ∧
      (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
          st.nodes[i]!.isSome) ∧
      (∀ n, n ∈ st'.nodes[id]!.get!.first.first.active →
        n ∈ st.nodes[id]!.get!.first.first.active ∨
        (∃ k : Nat, k < marks.length ∧ (marks[k]!).1 = n) ∨
        (ent.isSome = true ∧ ent.get!.1 = n)) ∧
      (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true ∧ i ≠ id →
        st'.nodes[i]!.get!.first.first.active =
          st.nodes[i]!.get!.first.first.active)
    | _, _ => True := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => trivial
  | local_ id ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
    simp only at h1 h3 ⊢
    obtain ⟨-, -, -, hlen, hsome, hnodes⟩ :=
      childStepLocalAuxF wf pcall0 cparams crypto codec st
        ⟨.local_ id ctx l, abs⟩ (some q) id ctx l rfl
    have hlb :=
        ltrBase wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩ q
        id ctx l rfl h1
    obtain ⟨-, -, hent, -, -, -⟩ :=
        cCtx_shape2 wf crypto codec ⟨.local_ id ctx l, abs⟩ q trivial
    have hmk := cCtx_marks wf crypto codec ⟨.local_ id ctx l, abs⟩ q trivial
    obtain ⟨-, -, hslotx⟩ :=
        logNode_clauses wf pcall0 cparams crypto codec st id _ q h3 h1
    obtain ⟨-, hp, -⟩ :=
        query_parts wf pcall0 cparams crypto codec st id _ q h3 h1
    obtain ⟨hcu, hcc, hcm, -⟩ :=
        cCtx_shape wf crypto codec ⟨.local_ id ctx l, abs⟩ q trivial
    simp only at hent hmk hcu hcc hcm
    refine ⟨hlen, hsome, fun n hn => ?_, fun i ⟨hi, his, hne⟩ => ?_⟩
    · rw [(hnodes id h1).1] at hn
      unfold AbstractLog.nextNode at hn
      rw [hlb] at hn
      simp only [↓reduceIte] at hn
      unfold AbstractLog.nextNodeLocal at hn
      rw [hlb] at hn
      simp only [Set.mem_ofPred_eq] at hn
      replace hn := hn.1
      simp only [Set.mem_union] at hn
      rcases hn with (hn | hn) | hn
      · exact Or.inl hn
      · right; left
        rw [hmk]
        apply marks_cover_append
        apply marks_cover
        unfold AbstractLog.proposed at hn
        rw [hlb] at hn
        cases l with
        | interrupt =>
          simp only at hn
          split at hn
          · simp at hn
          · exact ⟨hn.1, by simp [ReplicatedLogServiceImplementation.slotOf,
              EnumeratedNetwork.transitionEvent]⟩
        | timeout t => simp at hn
        | message c s m p =>
          have hcases : codec.dec m = none ∨
              (∃ v, codec.dec m = some (.view (.view v))) ∨
              (∃ v, codec.dec m = some (.view (.client v))) ∨
              (∃ x, codec.dec m = some (.client x)) := by
            cases codec.dec m with
            | none => exact Or.inl rfl
            | some u => cases u with
              | first v => cases v with
                | first w => exact Or.inr (Or.inl ⟨w, rfl⟩)
                | second w => exact Or.inr (Or.inr (Or.inl ⟨w, rfl⟩))
              | second x => exact Or.inr (Or.inr (Or.inr ⟨x, rfl⟩))
          have hsl : ∀ u, codec.dec m = some u → (∀ v, u ≠ .view (.view v)) →
              ReplicatedLogServiceImplementation.slotOf codec
                (EnumeratedNetwork.transitionEvent crypto
                  (EnumeratedNetwork.Transition.local_ id ctx
                  (EnumeratedNetwork.LocalTransition.message c s m p))) ≠ some n := by
            intro u hu hne
            simp only [EnumeratedNetwork.transitionEvent,
                ReplicatedLogServiceImplementation.slotOf, hu]
            cases u with
            | first v => cases v with
              | first w => exact absurd rfl (hne w)
              | second w => simp
            | second x => simp
          rcases hcases with hd | ⟨v, hd⟩ | ⟨v, hd⟩ | ⟨v, hd⟩
          · simp only [hd] at hn
            split at hn
            · simp at hn
            · refine ⟨hn.1, ?_⟩
              simp [EnumeratedNetwork.transitionEvent,
                  ReplicatedLogServiceImplementation.slotOf, hd]
          · simp only [hd] at hn
            split at hn
            · simp at hn
            · obtain ⟨hn1, hn2⟩ := hn
              refine ⟨hn1, ?_⟩
              rw [hslotx m] at hn2
              have := logKey_is_slotOf codec
                  (Runtime.Event.message m (EnumeratedNetwork.signMessages crypto p s))
                trivial
              simp only at this
              simp only [EnumeratedNetwork.transitionEvent]
              rw [← this]; exact hn2
          · simp only [hd] at hn
            split at hn
            · simp at hn
            · exact ⟨hn.1, hsl _ hd (fun w h => by cases h)⟩
          · simp only [hd] at hn
            split at hn
            · simp at hn
            · exact ⟨hn.1, hsl _ hd (fun w h => by cases h)⟩
      · right; right
        have hent2 := hp.2.2.2.2.1
          (edgeUnseal (stepCheck (⟨.local_ id ctx l, abs⟩ :
            Transition P1 P2 P4 Nonce))) (edgeCheckW q) (edgeMergeW q)
        rw [hent]
        unfold stepEnt
        rw [hent2]
        cases l with
        | interrupt => simp at hn
        | timeout t => simp at hn
        | message c s m p =>
          have hcases : codec.dec m = none ∨
              (∃ v, codec.dec m = some (.view (.view v))) ∨
              (∃ v, codec.dec m = some (.view (.client v))) ∨
              (∃ x, codec.dec m = some (.client x)) := by
            cases codec.dec m with
            | none => exact Or.inl rfl
            | some u => cases u with
              | first v => cases v with
                | first w => exact Or.inr (Or.inl ⟨w, rfl⟩)
                | second w => exact Or.inr (Or.inr (Or.inl ⟨w, rfl⟩))
              | second x => exact Or.inr (Or.inr (Or.inr ⟨x, rfl⟩))
          rcases hcases with hd | ⟨v, hd⟩ | ⟨v, hd⟩ | ⟨v, hd⟩
          · simp only [hd] at hn; simp at hn
          · simp only [hd, EnumeratedNetwork.transitionEvent, hcu, hcc, hcm] at hn ⊢
            split at hn
            next hc =>
              rw [Set.mem_singleton_iff] at hn
              subst hn
              obtain ⟨-, hc1, hc2⟩ := hc
              simp only [hc1, ↓reduceIte, Option.isSome_some,
                  Option.get!_some, true_and]
              exact hc2
            · simp at hn
          · simp only [hd] at hn; simp at hn
          · simp only [hd] at hn; simp at hn
    · rw [(hnodes i ⟨hi, his⟩).1]
      unfold AbstractLog.nextNode
      rw [hlb]
      simp only [hne, ↓reduceIte]

theorem castCovers_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st) :
    CastCoversJ (nextState wf pcall0 cparams crypto codec st tr qy) := by
  obtain ⟨-, htop, hcv, hslots, hcj⟩ := h4.2.2.2.2.1
  have hRB : RetiredBelow st := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1
  have hep := ep_step wf pcall0 cparams crypto codec st tr qy h1 h2 h3
  have hlr :=
      (log_rule_clauses wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4).1
  have hsc :=
      stop_covers_voted wf pcall0 cparams crypto codec st tr qy h1 h2 h3 htop
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ id ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
    simp only at h1 h3 hep hlr hsc
    obtain ⟨hlen, hsome, hoth, hvot, -, -, hcast⟩ := hep
    have hlb :=
        ltrBase wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩ q
        id ctx l rfl h1
    rw [hlb] at hlr hsc
    simp only at hlr hsc
    obtain ⟨hfa, hscov, -⟩ :=
        logNode_clauses wf pcall0 cparams crypto codec st id _ q h3 h1
    obtain ⟨-, -, -, -, -, -, hqv, -⟩ :=
        query_parts_m wf pcall0 cparams crypto codec st id _ q h3 h1
    have hsl : q.first.second.second.slots () =
        st.nodes[id]!.get!.first.second.second.slots := hqv.2.2.2.2.1
    have hwmq :
        q.first.second.second.wm () = st.nodes[id]!.get!.first.second.second.wm :=
      (query_ck_wm wf pcall0 cparams crypto codec st id _ q h3 h1).2.1
    have hWin : WinInvar st := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨hstop, -, -, -, -, -⟩ :=
        cCtx_shape2 wf crypto codec ⟨.local_ id ctx l, abs⟩ q trivial
    simp only at hstop
    intro e h ⟨hh, hhs, hin⟩
    have hh0 : h < st.nodes.length := hlen ▸ hh
    have hhs0 : st.nodes[h]!.isSome = true := (hsome h hh0) ▸ hhs
    have hsub := hlr h ⟨hh0, hhs0, hh, hhs⟩
    rw [hcast e] at hin ⊢
    by_cases hid : h = id
    · subst hid
      simp only [↓reduceIte] at hsub
      by_cases hev : e ∈ st.nodes[h]!.get!.second.voted
      · have hc : ¬ (e ∈ st.nodes[h]!.get!.second.voted ∪
            (if (voting codec (EnumeratedNetwork.transitionEvent crypto
              (EnumeratedNetwork.Transition.local_ h ctx l)) q).isSome = true then
              {(voting codec (EnumeratedNetwork.transitionEvent crypto
                  (EnumeratedNetwork.Transition.local_ h ctx l))
                q).get!} else ∅) ∧ e ∉ st.nodes[h]!.get!.second.voted) :=
                  fun hc => hc.2 hev
        rw [ite_eq_right hc] at hin ⊢
        exact castCovers_kept _ _ _ e _ (hcj e h ⟨hh0, hhs0, hin⟩) hsub
          (fun w hw => hsc e w ⟨hev, hw⟩)
      · by_cases hc : e ∈ st.nodes[h]!.get!.second.voted ∪
            (if (voting codec (EnumeratedNetwork.transitionEvent crypto
              (EnumeratedNetwork.Transition.local_ h ctx l)) q).isSome = true then
              {(voting codec (EnumeratedNetwork.transitionEvent crypto
                  (EnumeratedNetwork.Transition.local_ h ctx l))
                q).get!} else ∅) ∧ e ∉ st.nodes[h]!.get!.second.voted
        · rw [ite_eq_left hc]
          have hvt : (voting codec
              (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ h
              ctx l))
              q).isSome = true ∧
                e = (voting codec (EnumeratedNetwork.transitionEvent crypto
                (EnumeratedNetwork.Transition.local_ h ctx l)) q).get! := by
            rcases hc.1 with h' | h'
            · exact absurd h' hev
            · split at h'
              · rename_i hs; exact ⟨hs, h'⟩
              · exact h'.elim
          refine castCovers_new _ _ _ e _
            { ckpt := q.first.second.second.wm (), ckcert :=
                q.first.second.second.wmCert (),
              entries := q.first.first.summary (q.first.second.second.wm ())
                (q.first.second.second.slots ()) e } (q.first.second.second.slots ())
            st.nodes[h]!.get!.first.first.active
              st.nodes[h]!.get!.first.first.retired ?_ hsub ?_ hfa ?_ ?_ ?_
          · rw [Dafny.Map.get!_insert, ite_eq_left rfl]; rfl
          · intro w hw
            rw [hstop]
            simp only [ReplicatedLogServiceImplementation.stop, Bool.or_eq_true,
              Bool.and_eq_true, decide_eq_true_eq]
            right; exact ⟨hvt.1, hvt.2 ▸ hw⟩
          · intro n hn
            show n < q.first.second.second.wm ()
            rw [hwmq]
            exact lt_of_lt_of_le (hRB h n ⟨h1.1, h1.2, hn⟩) (hWin h ⟨h1.1, h1.2⟩).2.2
          · intro n hn
            rw [hsl]; exact hslots h ⟨h1.1, h1.2⟩ n hn
          · intro f ⟨hf, hf1, hf2, hf3⟩
            have hnr : f.1 ∉ st.nodes[h]!.get!.first.first.retired := fun hr => by
              have := hRB h f.1 ⟨h1.1, h1.2, hr⟩
              have := (hWin h ⟨h1.1, h1.2⟩).2.2
              have hf1' : f.1 ≥ q.first.second.second.wm () := hf1
              rw [hwmq] at hf1'
              unfold SeqNum at *; omega
            exact hscov (q.first.second.second.wm ()) (q.first.second.second.slots ()) e f
                ⟨hf, ⟨hf1, hf2⟩, hf3, hnr⟩
        · rw [ite_eq_right hc] at hin
          exact absurd ((hcv h e ⟨hh0, hhs0⟩).1 hin) hev
    · simp only [hid, ↓reduceIte, Set.union_empty] at hsub
      have hne : h ≠ id := hid
      by_cases hc : e ∈ st.nodes[id]!.get!.second.voted ∪
          (if (voting codec (EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ id ctx l)) q).isSome = true then
            {(voting codec (EnumeratedNetwork.transitionEvent crypto
                (EnumeratedNetwork.Transition.local_ id ctx l))
              q).get!} else ∅) ∧ e ∉ st.nodes[id]!.get!.second.voted
      · rw [ite_eq_left hc] at hin ⊢
        rw [Dafny.Map.mem_insert] at hin
        have hin' := hin.resolve_left hne
        rw [Dafny.Map.get!_insert, ite_eq_right hne]
        exact castCoversAtMono _ _ _ _ (hcj e h ⟨hh0, hhs0, hin'⟩) hsub
      · rw [ite_eq_right hc] at hin ⊢
        exact castCoversAtMono _ _ _ _ (hcj e h ⟨hh0, hhs0, hin⟩) hsub

theorem ixInvar_local {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st) :
    IXInvar (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨hsup, htop, hcv, hslots, hcj⟩ := h4.2.2.2.2.1
  have hep := ep_step wf pcall0 cparams crypto codec st tr qy h1 h2 h3
  have hact := active_step wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hccs :=
      castCovers_step wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ id ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
    simp only at h1 h3 hep hact
    obtain ⟨hlen, hsome, hoth, hvot, -, htmo, hcast⟩ := hep
    obtain ⟨-, -, hactv, hacto⟩ := hact
    obtain ⟨-, -, -, -, -, hnodes⟩ :=
      childStepLocalAux wf pcall0 cparams crypto codec st
        ⟨.local_ id ctx l, abs⟩ (some q) id ctx l rfl hcore
    have hmb :=
        mtrBase wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩ q
        id ctx l rfl h1
    obtain ⟨-, -, hg⟩ := nodes_honest st
    obtain ⟨-, hvt, hent, -, -, -⟩ :=
        cCtx_shape2 wf crypto codec ⟨.local_ id ctx l, abs⟩ q trivial
    simp only at hvt hent
    obtain ⟨-, hp, -⟩ :=
        query_parts wf pcall0 cparams crypto codec st id _ q h3 h1
    set st' := nextState wf pcall0 cparams crypto codec st
      ⟨.local_ id ctx l, abs⟩ (some q)
      with hst'
    have hmc : CoreView.mergeNode st'.nodes[id]!.get!.first.second =
        AbstractCore.nextNodeLocal
        (mpc pcall0 codec) crypto
          (coreCodec codec) (mSt st)
        (mTr wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩ (some q))
        (CoreView.mergeNode st.nodes[id]!.get!.first.second) := by
      rw [(hnodes id h1).2.1]; unfold AbstractCore.nextNode; rw [hmb];
          simp
    have hmo : ∀ i, i < st.nodes.length ∧ st.nodes[i]!.isSome = true ∧ i ≠ id →
        st'.nodes[i]!.get!.first.second = st.nodes[i]!.get!.first.second := by
      intro i ⟨hi, his, hne⟩
      exact childStepOtherCore wf pcall0 cparams crypto codec st
        ⟨.local_ id ctx l, abs⟩ (some q) id ctx l rfl i ⟨hi, his⟩ hne
    obtain ⟨L, hmb2, hLt⟩ :
        ∃ L, (mTr wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
        (some q)).base = .local_ id
          (cCtx wf crypto codec ⟨.local_ id ctx l, abs⟩ q).first.second L ∧
        ∀ t, L = .timeout t → l = .timeout t := by
      refine ⟨_, hmb, fun t ht => ?_⟩
      cases l with
      | timeout t' => simp only at ht; rw [ht]
      | interrupt => simp at ht
      | message c s m p =>
        simp only at ht
        split at ht <;> simp at ht
    obtain ⟨b1, b2, b3, b4⟩ :=
      mc_node_bounds (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      (mTr wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩ (some q))
      (CoreView.mergeNode st.nodes[id]!.get!.first.second) (by rw [hmb2]; trivial)
    rw [hmb2] at b4
    simp only at b1 b2 b3 b4
    rw [← hmc] at b1 b2 b3 b4
    leaf_norm at b1 b2 b3 b4
    refine ⟨?_, fun h ⟨hh, hhs⟩ => ?_, fun h e ⟨hh, hhs⟩ => ?_,
      fun h ⟨hh, hhs⟩ n hn => ?_, hccs⟩
    · unfold HonestSuper
      rw [honestPartEq st'.nodes st.nodes hlen hsome, hlen]
      exact hsup
    · have hh0 : h < st.nodes.length := hlen ▸ hh
      have hhs0 : st.nodes[h]!.isSome = true := (hsome h hh0) ▸ hhs
      by_cases hid : h = id
      · subst hid
        obtain ⟨ot1, ot2⟩ := htop h h1
        refine ⟨b3 ot1, fun e he => ?_⟩
        rw [hvot] at he
        rcases he with he | he
        · have := ot2 e he; omega
        · split at he
          next hs =>
            rw [Set.mem_singleton_iff] at he
            subst he
            by_cases hl : ∃ t, l = .timeout t
            · obtain ⟨t, rfl⟩ := hl
              have := htmo trivial
              rw [Option.isNone_iff_eq_none] at this
              rw [this] at hs; simp at hs
            · have := (b4 (by
                cases L with
                | timeout t => exact absurd (hLt t rfl) (fun h' => hl ⟨t, h'⟩)
                | interrupt => exact not_false
                | message c s m p => exact not_false)).1
              rw [hvt] at this
              exact this hs
          · exact he.elim
      · rw [hmo h ⟨hh0, hhs0, hid⟩, hoth h ⟨hh0, hhs0, hid⟩]
        exact htop h ⟨hh0, hhs0⟩
    · have hh0 : h < st.nodes.length := hlen ▸ hh
      have hhs0 : st.nodes[h]!.isSome = true := (hsome h hh0) ▸ hhs
      rw [hcast e]
      by_cases hid : h = id
      · subst hid
        rw [hvot]
        by_cases hc : e ∈ st.nodes[h]!.get!.second.voted ∪
            (if (voting codec (EnumeratedNetwork.transitionEvent crypto
              (EnumeratedNetwork.Transition.local_ h ctx l)) q).isSome = true then
              {(voting codec (EnumeratedNetwork.transitionEvent crypto
                  (EnumeratedNetwork.Transition.local_ h ctx l))
                q).get!} else ∅) ∧ e ∉ st.nodes[h]!.get!.second.voted
        · rw [ite_eq_left hc]
          simp only [Dafny.Map.mem_insert, true_or, true_iff]
          exact hc.1
        · rw [ite_eq_right hc, hcv h e ⟨hh0, hhs0⟩]
          constructor
          · exact Or.inl
          · intro he
            rcases he with he | he
            · exact he
            · by_contra hn; exact hc ⟨Or.inr he, hn⟩
      · rw [hoth h ⟨hh0, hhs0, hid⟩, ← hcv h e ⟨hh0, hhs0⟩]
        by_cases hc : e ∈ st.nodes[id]!.get!.second.voted ∪
            (if (voting codec (EnumeratedNetwork.transitionEvent crypto
              (EnumeratedNetwork.Transition.local_ id ctx l)) q).isSome = true then
              {(voting codec (EnumeratedNetwork.transitionEvent crypto
                  (EnumeratedNetwork.Transition.local_ id ctx l))
                q).get!} else ∅) ∧ e ∉ st.nodes[id]!.get!.second.voted
        · rw [ite_eq_left hc]
          simp only [Dafny.Map.mem_insert, hid, false_or]
        · rw [ite_eq_right hc]
    · have hh0 : h < st.nodes.length := hlen ▸ hh
      have hhs0 : st.nodes[h]!.isSome = true := (hsome h hh0) ▸ hhs
      by_cases hid : h = id
      · subst hid
        rcases hactv n hn with hn' | ⟨k, hk, hkn⟩ | ⟨hes, hen⟩
        · have := hslots h ⟨hh0, hhs0⟩ n hn'
          exact lt_of_lt_of_le this b2
        · by_cases hl : ∃ t, l = .timeout t
          · obtain ⟨t, rfl⟩ := hl
            rw [cctxTimeoutMarks wf crypto codec
              ⟨.local_ h ctx (.timeout t), abs⟩ q h ctx t rfl] at hk
            simp at hk
          · have := (b4 (by
                cases L with
                | timeout t => exact absurd (hLt t rfl) (fun h' => hl ⟨t, h'⟩)
                | interrupt => exact not_false
                | message c s m p => exact not_false)).2.1 k hk
            rw [hkn] at this; exact this
        · by_cases hl : ∃ t, l = .timeout t
          · obtain ⟨t, rfl⟩ := hl
            rw [hent] at hes
            unfold stepEnt at hes
            rw [hp.2.2.2.2.1] at hes
            simp [EnumeratedNetwork.transitionEvent] at hes
          · have := (b4 (by
                cases L with
                | timeout t => exact absurd (hLt t rfl) (fun h' => hl ⟨t, h'⟩)
                | interrupt => exact not_false
                | message c s m p => exact not_false)).2.2 hes
            rw [hen] at this; exact this
      · rw [hacto h ⟨hh0, hhs0, hid⟩] at hn
        rw [hmo h ⟨hh0, hhs0, hid⟩]
        exact hslots h ⟨hh0, hhs0⟩ n hn

end ReplicatedLogServiceRestriction
