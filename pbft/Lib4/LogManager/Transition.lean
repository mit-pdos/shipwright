import Lib4.LogManager.Step
import Framework.Link.AbstractProof

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace LogManagerRemoveNetwork

variable {NonceC : Type} {crypto : EnumeratedNetwork.Cryptosystem NonceC}

noncomputable def aState {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) : AbstractLogManager.State Private :=
  ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto) (interpretNode crypto) st

noncomputable def aTrans {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce) :
    AbstractLogManager.Transition Private Nonce :=
  { base := NetworkAbstraction.filterTransition st tr,
    abs := interpretTransition crypto addr codec cparams st tr }

theorem mc_a_nodes_getElem!
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (i : Nat) :
    (aState crypto codec cparams st).nodes[i]! =
      (st.nodes[i]!).map (interpretNodeHelper crypto codec) := by
  simp only [aState, ProofBuilder.interpretStateExtra]
  by_cases hi : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.interpretNodes] using hi),
      getElem!_pos _ i hi]
    simp only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all [interpretNode]
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.interpretNodes] using hi),
      getElem!_neg _ i hi]
    rfl

theorem mc_a_nodes_length
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) :
    (aState crypto codec cparams st).nodes.length = st.nodes.length := by
  simp [aState, ProofBuilder.interpretStateExtra, ProofBuilder.interpretNodes]

theorem a_nodeAt (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State)
    (id : Nat) : (aState crypto codec cparams st).nodes.length = st.nodes.length ∧
    (id < st.nodes.length →
      (aState crypto codec cparams st).nodes[id]!.isSome = st.nodes[id]!.isSome) ∧
    (id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
      (aState crypto codec cparams st).nodes[id]!.get! =
        interpretNodeHelper crypto codec st.nodes[id]!.get!) := by
  refine ⟨mc_a_nodes_length codec cparams st, fun _ => ?_, fun ⟨_, h⟩ => ?_⟩
  · rw [mc_a_nodes_getElem!]; cases st.nodes[id]! <;> rfl
  · rw [mc_a_nodes_getElem!]; cases hc : st.nodes[id]! <;> simp_all

theorem mc_aTrans_base {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (dest : Nat) (ctx : LogManagerAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    (aTrans crypto addr codec cparams st (.local_ dest ctx l)).base =
      .local_ dest ctx l := by
  simp [aTrans, NetworkAbstraction.filterTransition]

theorem mc_nodeInvarAt {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    {codec : Codec.Bytes LogManagerImplementation.Message}
    {cparams : List (Option CoreAPI.Parameters)}
    {st : LogManagerNetwork.State}
    (h : InvarHelper crypto addr codec cparams st) (id : Nat)
    (h1 : id < st.nodes.length)
    (h2 : st.nodes[id]!.isSome = true) : NodeInvar st st.nodes[id]!.get! id :=
  h.nodes id ⟨h1, h2⟩

theorem tr_idle_iff
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (ctx : LogManagerAPI.Context) :
    Idle node ctx ↔
      ¬ AbstractLogManager.Ticks (interpretNodeHelper crypto codec node) ctx := by
  have hi := initial_iff (crypto := crypto) codec node
  have e1 : (interpretNodeHelper crypto codec node).awake = node.awake := rfl
  have e3 : (interpretNodeHelper crypto codec node).snaps = node.snaps := rfl
  simp only [Idle, LogManagerImplementation.idle, AbstractLogManager.Ticks, hi,
    e1, e3]
  generalize LogManagerImplementation.initLike node = b
  cases node.awake <;> cases b <;> cases ctx.holding () <;>
    cases ctx.peerInitial () <;> cases ctx.behind <;>
    by_cases h5 : node.snaps.size = 0 <;> simp_all

theorem tr_dueAt_iff (codec : Codec.Bytes LogManagerImplementation.Message)
    {st : LogManagerNetwork.State} {n : LogManagerImplementation.Node} {id : Nat}
    (hinv : NodeInvar st n id) (t : Time) :
    LogManagerImplementation.dueAt n t = true ↔
      AbstractLogManager.DueAt (interpretParams st.nodes)
        (interpretNodeHelper crypto codec n) t := by
  simp only [LogManagerImplementation.dueAt, AbstractLogManager.DueAt,
    interpretNodeHelper, hinv.duration, decide_eq_true_eq]
  exact Iff.rfl

theorem node_next_timeout {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (h1 : InvarHelper crypto addr codec cparams st)
    (h2 : (match tr with | .local_ _ _ (.timeout _) => True | _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr) :
    let ast := aState crypto codec cparams st
    let atr := aTrans crypto addr codec cparams st tr
    match tr with
    | .local_ dest _ _ =>
      interpretNodeHelper crypto codec (stepHandle crypto codec st tr).1 =
        AbstractLogManager.nextNodeLocal (privateCall crypto codec)
          crypto codec ast atr (interpretNodeHelper crypto codec st.nodes[dest]!.get!)
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h2.1.elim
  cases l with
  | timeout ltime =>
    obtain ⟨-, hd, hs, hle⟩ := h2
    simp only
    have hinv := mc_nodeInvarAt h1 dest hd hs
    have hb := mc_aTrans_base (addr := addr) crypto codec cparams st dest ctx (.timeout ltime)
    have hnet := stepInput_netSys crypto st (.local_ dest ctx (.timeout ltime))
    have hT := handle_timeout_below codec st.nodes[dest]!.get!
      (stepInput crypto st (.local_ dest ctx (.timeout ltime))) rfl hnet
      hinv.size
    simp only [stepInput, EnumeratedNetwork.transitionEvent] at hT
    simp only [stepHandle, stepInput, EnumeratedNetwork.transitionEvent]
    simp only [AbstractLogManager.nextNodeLocal, hb]
    have hidle := tr_idle_iff (crypto := crypto) codec st.nodes[dest]!.get! ctx
    by_cases hI : Idle st.nodes[dest]!.get! ctx
    · simp only [hI, ↓reduceIte] at hT
      rw [hT, ite_eq_left (Or.inl (hidle.1 hI))]
    · simp only [hI, ↓reduceIte] at hT
      have hc : ¬ (¬ AbstractLogManager.Ticks
          (interpretNodeHelper crypto codec st.nodes[dest]!.get!) ctx ∨
          ltime > (aState crypto codec cparams st).time) := by
        rintro (hc | hc)
        · exact hI (hidle.2 hc)
        · simp only [aState, ProofBuilder.interpretStateExtra] at hc
          exact absurd hle (Nat.not_le.mpr hc)
      rw [hT, ite_eq_right hc]
      have hdur : (aState crypto codec cparams st).extra.params.duration =
          st.nodes[dest]!.get!.params.duration := by
        rw [hinv.duration]; rfl
      simp only [tickNode, interpretNodeHelper, LogManagerImplementation.dueAt,
        hdur]
      congr 2
  | _ => exact h2.1.elim

def TxKinds (codec : Codec.Bytes LogManagerImplementation.Message)
    (txs : Finset Tx) (ck fe de sb : Bool) : Prop :=
  ∀ tx, tx ∈ txs → (ck = false → (voteKeyOf codec tx.msg).isNone = true) ∧
    (fe = false → (AbstractLogManager.fetchOf codec tx.msg).isNone = true) ∧
    (de = false → (AbstractLogManager.decisionOf codec tx.msg).isNone = true) ∧
    (sb = false → ((AbstractLogManager.stableOf codec tx.msg).isNone = true ∨
      (AbstractLogManager.stableOf codec tx.msg).get!.1 = 0))

def MsgKinds (codec : Codec.Bytes LogManagerImplementation.Message)
    (msg : Runtime.Message) (ck fe de sb : Bool) : Prop :=
  (ck = false → (voteKeyOf codec msg).isNone = true) ∧
  (fe = false → (AbstractLogManager.fetchOf codec msg).isNone = true) ∧
  (de = false → (AbstractLogManager.decisionOf codec msg).isNone = true) ∧
  (sb = false → ((AbstractLogManager.stableOf codec msg).isNone = true ∨
    (AbstractLogManager.stableOf codec msg).get!.1 = 0))

private theorem tr_kinds_weaken
    {codec : Codec.Bytes LogManagerImplementation.Message}
    {txs : Finset Tx} {ck fe de sb ck' fe' de' sb' : Bool}
    (h : TxKinds codec txs ck fe de sb) (h1 : ck = true → ck' = true)
    (h2 : fe = true → fe' = true) (h3 : de = true → de' = true)
    (h4 : sb = true → sb' = true) : TxKinds codec txs ck' fe' de' sb' := by
  intro tx htx
  obtain ⟨a, b, c, d⟩ := h tx htx
  refine ⟨fun e => a ?_, fun e => b ?_, fun e => c ?_, fun e => d ?_⟩ <;>
    (subst e; revert h1 h2 h3 h4; cases ck <;> cases fe <;> cases de <;>
        cases sb <;> simp)

private theorem tr_kinds_empty
    {codec : Codec.Bytes LogManagerImplementation.Message}
    {ck fe de sb : Bool} : TxKinds codec ∅ ck fe de sb := by
  intro tx htx; simp at htx

private theorem tr_kinds_ite
    {codec : Codec.Bytes LogManagerImplementation.Message}
    {c : Prop} [Decidable c] {a : Finset Tx}
    {ck fe de sb : Bool} (ha : TxKinds codec a ck fe de sb) :
    TxKinds codec (if c then a else ∅) ck fe de sb := by
  split
  · exact ha
  · exact tr_kinds_empty

private theorem tr_kinds_single
    {codec : Codec.Bytes LogManagerImplementation.Message}
    {tx : Tx} {ck fe de sb : Bool}
    (h : MsgKinds codec tx.msg ck fe de sb) :
      TxKinds codec {tx} ck fe de sb := by
  intro t ht
  simp only [Finset.mem_singleton] at ht
  subst ht; exact h

theorem kinds_msg (codec : Codec.Bytes LogManagerImplementation.Message)
    (m : LogManagerImplementation.Message) (h : Codec.Invertible codec) :
    MsgKinds codec (codec.enc m)
      (match m with | .checkpoint _ _ => true | _ => false)
      (match m with | .fetch _ _ => true | _ => false)
      (match m with | .decision _ _ _ => true | _ => false)
      (match m with | .stable snum _ => decide (snum ≠ 0) | _ => false) := by
  unfold MsgKinds voteKeyOf AbstractLogManager.fetchOf
    AbstractLogManager.decisionOf AbstractLogManager.stableOf
  rw [decodes codec m h]
  cases m <;> simp
  all_goals (intro h0; rcases RuntimeLibrary.unpackPair _ with _ | _ <;> simp [h0])

theorem kinds_votes (codec : Codec.Bytes LogManagerImplementation.Message)
    (id : NodeID) (size : Nat) (num : SeqNum)
    (state : Runtime.Message) (h : Codec.Invertible codec) :
    TxKinds codec (voteTxs codec id size num state) true false false false ∧
    voteKeyOf codec (voteMsg codec id num state) = some (id, num) ∧
    (match codec.dec (voteMsg codec id num state) with
      | some (.checkpoint _ _) => True
      | _ => False) ∧
    (match codec.dec (voteMsg codec id num state) with
      | some (.checkpoint _ craw) => craw = voteRaw codec num state
      | _ => True) := by
  have hd := decodes codec (.checkpoint id (voteRaw codec num state)) h
  have hr := decodes codec (.rawCheckpoint num state) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro tx htx
    simp only [voteTxs, Dafny.Set.mem_ofFn] at htx
    obtain ⟨d, _, rfl⟩ := htx
    exact kinds_msg codec (.checkpoint id (voteRaw codec num state)) h
  · simp only [voteKeyOf, voteMsg, hd]
    simp only [voteRaw, hr]
  · simp only [voteMsg, hd]
  · simp only [voteMsg, hd]

theorem kinds_retx (codec : Codec.Bytes LogManagerImplementation.Message)
    (hash : Runtime.Hasher)
    (node : LogManagerImplementation.Node) (num : SeqNum)
    (h : Codec.Invertible codec) :
    TxKinds codec (retxTxs codec hash node num) true false false false ∧
    (∀ tx, tx ∈ retxTxs codec hash node num →
      ∃ n, n ∈ node.snaps ∧ node.ledger.low < n ∧ n ≤ num ∧
        tx.msg = voteMsg codec node.params.id n (hash (node.snaps.get! n)) ∧
        tx.sigs = [voteRaw codec n (hash (node.snaps.get! n))]) := by
  induction num using Nat.strong_induction_on with
  | _ num ih =>
    constructor
    · intro tx htx
      rw [retxTxs] at htx
      by_cases hl : num ≤ node.ledger.low
      · simp [hl] at htx
      · simp only [hl, ↓reduceDIte, Finset.mem_union] at htx
        rcases htx with htx | htx
        · split_ifs at htx
          · exact (kinds_votes codec _ _ _ _ h).1 tx htx
          · simp at htx
        · exact (ih (num - 1) (by unfold SeqNum at *; omega)).1 tx htx
    · intro tx htx
      rw [retxTxs] at htx
      by_cases hl : num ≤ node.ledger.low
      · simp [hl] at htx
      · simp only [hl, ↓reduceDIte, Finset.mem_union] at htx
        rcases htx with htx | htx
        · split_ifs at htx with hs
          · simp only [voteTxs, Dafny.Set.mem_ofFn] at htx
            obtain ⟨d, _, rfl⟩ := htx
            exact ⟨num, hs, by unfold SeqNum at *; omega, le_refl _, rfl, rfl⟩
          · simp at htx
        · obtain ⟨n, h1, h2, h3, h4, h5⟩ :=
            (ih (num - 1) (by unfold SeqNum at *; omega)).2 tx htx
          exact ⟨n, h1, h2, by unfold SeqNum at *; omega, h4, h5⟩

theorem kinds_stable (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (dest : NodeID) (full : Bool)
    (now : Time) (h : Codec.Invertible codec) :
    TxKinds codec (stableTxs codec node dest full now) false false false true := by
  intro tx htx
  simp only [stableTxs] at htx
  split at htx
  · simp only [Finset.mem_singleton] at htx
    subst htx
    have := kinds_msg codec (.stable node.ledger.low
      (RuntimeLibrary.packPair node.scert
        (if full then node.sstate else ByteArray.empty))) h
    simp only [MsgKinds] at this ⊢
    exact ⟨fun _ => this.1 trivial, fun _ => this.2.1 trivial,
      fun _ => this.2.2.1 trivial, fun h => nomatch h⟩
  · simp at htx

theorem kinds_answer (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (ctx : LogManagerAPI.Context)
    (evt : Event) (now : Time) (h : Codec.Invertible codec) :
    TxKinds codec (answerTxs codec node ctx evt now) false false true true := by
  unfold answerTxs
  split
  next msg _ =>
    dsimp only
    split
    next asker num _ =>
      split
      · exact tr_kinds_weaken (kinds_stable codec node asker _ now h) id id
            (fun _ => rfl) id
      · split
        · apply tr_kinds_ite
          exact tr_kinds_weaken
            (tr_kinds_single (kinds_msg codec (.decision num _ _) h)) id id id
            (fun _ => rfl)
        · exact tr_kinds_empty
    · exact tr_kinds_empty
  · exact tr_kinds_empty

theorem kinds_stale (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (now : Time) (h : Codec.Invertible codec) :
    TxKinds codec (staleTxs codec node rt now) false false false true := by
  unfold staleTxs
  apply tr_kinds_ite
  split
  · split
    · exact kinds_stable codec node _ _ now h
    · exact tr_kinds_empty
  · exact tr_kinds_empty

theorem kinds_voter_fetch
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) (h : Codec.Invertible codec) :
    TxKinds codec (voterFetchTxs codec node rt) false true false false := by
  unfold voterFetchTxs
  apply tr_kinds_ite
  split
  · split
    · apply tr_kinds_single
      exact kinds_msg codec (.fetch _ _) h
    · exact tr_kinds_empty
  · exact tr_kinds_empty

theorem kinds_nudge (codec : Codec.Bytes LogManagerImplementation.Message)
    (verify : NodeRuntime.Verifier)
    (node : LogManagerImplementation.Node) (num : SeqNum) (cert : Runtime.Message)
    (h : Codec.Invertible codec) :
    TxKinds codec (nudgeTxs codec verify node num cert) false false false true := by
  intro tx htx
  unfold nudgeTxs at htx
  split at htx
  · simp at htx
  · split_ifs at htx
    · simp only [Finset.mem_image] at htx
      obtain ⟨d, -, rfl⟩ := htx
      have := kinds_msg codec (.stable num
        (RuntimeLibrary.packPair cert ByteArray.empty)) h
      simp only [MsgKinds] at this ⊢
      exact ⟨fun _ => this.1 trivial, fun _ => this.2.1 trivial,
        fun _ => this.2.2.1 trivial, fun h => nomatch h⟩
    · simp at htx

theorem kinds_other (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) (h : Codec.Invertible codec) :
    let now := LogManagerRemoveNetwork.now node rt
    TxKinds codec (answerTxs codec (preM codec node rt) rt.ctx rt.evt now)
      false false true true ∧
    TxKinds codec (staleTxs codec (preK codec node rt) rt now) false
      false false true ∧
    TxKinds codec (voterFetchTxs codec node rt) false true false false := by
  intro now
  exact ⟨kinds_answer codec _ _ _ _ h, kinds_stale codec _ _ _ h,
    kinds_voter_fetch codec _ _ h⟩

theorem step_txs_split {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (h1 : (match tr with | .local_ _ _ _ => True | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr)
    (hD : NodesAtDir crypto addr st) :
    match tr with
    | .local_ dest ctx l =>
      let n := st.nodes[dest]!.get!
      let h := stepHandle crypto codec st tr
      match l with
      | .timeout t =>
        h.2 = (if Idle n ctx then ∅ else timeoutTxs codec crypto.hash
          (verifier crypto (Private.mk st.nodes st.sched.signed)) n ctx t)
      | _ =>
        let rt := stepInput crypto st tr
        h.2 = otherTxs codec n rt ∪
          castTxs codec crypto.hash n rt.ctx
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h1.1.elim
  have hnet :=
    (procedures_netSys crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
    (stepTime st dest) (fun _ _ _ => { force := fun _ => true })).1
  have hn := nodesAtDir_size hD h1.2.1 h1.2.2.1
  cases l with
  | timeout ltime =>
    have hT := handle_timeout_below codec st.nodes[dest]!.get!
      (stepInput crypto st (.local_ dest ctx (.timeout ltime))) rfl hnet hn
    simp only [stepInput, EnumeratedNetwork.transitionEvent] at hT
    simp only [stepHandle, stepInput, EnumeratedNetwork.transitionEvent]
    by_cases hI : Idle st.nodes[dest]!.get! ctx
    · simp only [hI, ↓reduceIte] at hT ⊢
      rw [hT]
    · simp only [hI, ↓reduceIte] at hT ⊢
      rw [hT, Finset.empty_union]
      rfl
  | interrupt =>
    have hO := (handle_other_below codec st.nodes[dest]!.get!
      (stepInput crypto st (.local_ dest ctx .interrupt)) (by simp [stepInput,
        EnumeratedNetwork.transitionEvent]) hnet hn).2
    simp only [stepHandle]
    rw [hO]
    simp only [stepInput, Finset.empty_union]
    rfl
  | message c s m p =>
    have hO := (handle_other_below codec st.nodes[dest]!.get!
      (stepInput crypto st (.local_ dest ctx (.message c s m p))) (by simp
                                                                       [stepInput,
        EnumeratedNetwork.transitionEvent]) hnet hn).2
    simp only [stepHandle]
    rw [hO]
    simp only [stepInput, Finset.empty_union]
    rfl

def CkSendC {Nonce : Type} (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (num : SeqNum) : Prop :=
  match tr with
  | .local_ dest ctx l =>
    let n := st.nodes[dest]!.get!
    match l with
    | .timeout t =>
      ¬ Idle n ctx ∧ LogManagerImplementation.dueAt n t = true ∧
      num ∈ n.snaps ∧ n.ledger.low < num ∧ num ≤ n.ledger.exec
    | _ => (castOf n ctx).isSome = true ∧ (castOf n ctx).get!.1 = num
  | .global _ => False

def FetchSendC {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (holder : NodeID)
    (num : SeqNum) : Prop :=
  match tr with
  | .local_ dest ctx l =>
    let n := st.nodes[dest]!.get!
    num = ctx.base ∧
    match l with
    | .timeout t =>
      ¬ Idle n ctx ∧ LogManagerImplementation.dueAt n t = true ∧
      (ctx.behind = true ∨ ctx.holding () = true) ∧ holder < st.nodes.length
    | _ =>
      let rt := stepInput crypto st tr
      VoterFetchAt codec n rt ∧
      match rt.evt with
      | .message msg _ =>
        match codec.dec msg with
        | some (.checkpoint voter _) => holder = voter
        | _ => False
      | _ => False
  | .global _ => False

def DecSendC {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (asker : NodeID)
    (num : SeqNum) (epoch : Nat) (cert : ValueCertificate) : Prop :=
  match tr with
  | .local_ dest ctx l =>
    let n := st.nodes[dest]!.get!
    let rt := stepInput crypto st tr
    (match l with | .message _ _ _ _ => True | _ => False) ∧
    match rt.evt with
    | .message msg _ =>
      let omsg := codec.dec msg
      match omsg with
      | some (.fetch a k) =>
        a = asker ∧ k = num ∧
        asker < n.params.size ∧ num ≥ n.ledger.low ∧
        answerOf (preM codec n rt) ctx num = some (epoch, cert)
      | _ => False
    | _ => False
  | .global _ => False

def StaleVoteCore (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) : Prop :=
  match rt.evt with
  | .message msg sigs =>
    sigs.length = 1 ∧ node.ledger.low ≠ 0 ∧
    let omsg := codec.dec msg
    match omsg with
    | some (.checkpoint voter craw) =>
      voter < node.params.size ∧ voter ≠ node.params.id ∧
      let oraw := codec.dec craw
      match oraw with
      | some (.rawCheckpoint cnum _) =>
        0 < cnum ∧ cnum ≤ node.ledger.low ∧
        rt.sys.verify voter craw sigs[0]! () = true
      | _ => False
    | _ => False
  | _ => False

noncomputable def staleAskerC
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) : Option NodeID :=
  match rt.evt with
  | .message msg _ =>
    let omsg := codec.dec msg
    if (match omsg with
        | some (.fetch asker num) => asker < node.params.size ∧
            num < node.ledger.low
        | _ => False) then
      match omsg with
      | some (.fetch asker _) => some asker
      | _ => none
    else if StaleVoteCore codec node rt then
      match omsg with
      | some (.checkpoint voter _) => some voter
      | _ => none
    else
      none
  | _ => none

def StabSendC {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (dest : NodeID)
    (num : SeqNum) : Prop :=
  match tr with
  | .local_ id _ l =>
    let n := st.nodes[id]!.get!
    let rt := stepInput crypto st tr
    (match l with | .message _ _ _ _ => True | _ => False) ∧
    num = n.ledger.low ∧
    staleAskerC codec n rt = some dest ∧
    LogManagerImplementation.mayAnswer n dest (now n rt) = true
  | .global _ => False

def NudgeSendC {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (dest : NodeID)
    (num : SeqNum) : Prop :=
  match tr with
  | .local_ id ctx l =>
    let n := st.nodes[id]!.get!
    (∃ t, l = .timeout t ∧ LogManagerImplementation.dueAt n t = true) ∧
    ¬ Idle n ctx ∧ n.ledger.low < ctx.wm () ∧
    num = ctx.wm () ∧
    ∃ recs, CheckpointCodec.decodeRecords (ctx.wmCert ()) = some recs ∧
      (LogManagerImplementation.checkStable codec
        (verifier crypto (Private.mk st.nodes st.sched.signed)) n.params.size num
        (ctx.wmCert ()) ()).isSome = true ∧
      dest ∈ LogManagerImplementation.nudgeDests n num recs
  | .global _ => False

def CkTxTo (codec : Codec.Bytes LogManagerImplementation.Message)
    (txs : TxBuf) (d : NodeID) (voter : NodeID) (num : SeqNum) : Prop :=
  ∃ tx, tx ∈ txs ∧ tx.dest = d ∧ voteKeyOf codec tx.msg = some (voter, num)

private theorem tr_retx_has
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (hash : Runtime.Hasher)
    (node : LogManagerImplementation.Node) (top : SeqNum)
    (num : SeqNum) (d : Nat)
    (h : num ∈ node.snaps ∧ node.ledger.low < num ∧ num ≤ top ∧
        d < node.params.size) :
    ({ dest := d,
       msg := voteMsg codec node.params.id num (hash (node.snaps.get! num)),
       sigs := [voteRaw codec num (hash (node.snaps.get! num))] } :
         Tx) ∈
      retxTxs codec hash node top := by
  induction top using Nat.strong_induction_on with
  | _ top ih =>
    rw [retxTxs]
    have hl : ¬ top ≤ node.ledger.low := by unfold SeqNum at *; omega
    simp only [hl, ↓reduceDIte, Finset.mem_union]
    by_cases ht : num = top
    · subst ht
      left
      simp only [h.1, ↓reduceIte, voteTxs, Dafny.Set.mem_ofFn]
      exact ⟨d, h.2.2.2, rfl⟩
    · right
      exact ih (top - 1) (by unfold SeqNum at *; omega)
        ⟨h.1, h.2.1, by unfold SeqNum at *; omega, h.2.2.2⟩

private theorem tr_timeout_split
    (codec : Codec.Bytes LogManagerImplementation.Message) (hash : Runtime.Hasher)
    (verify : NodeRuntime.Verifier) (n : LogManagerImplementation.Node)
    (ctx : LogManagerAPI.Context) (t : Time)
    (tx : Tx) (htx : tx ∈ timeoutTxs codec hash verify n ctx t) :
    (LogManagerImplementation.dueAt n t = true ∧
      tx ∈ retxTxs codec hash n n.ledger.exec) ∨
    (LogManagerImplementation.dueAt n t = true ∧
      (ctx.behind = true ∨ ctx.holding () = true) ∧
      tx ∈ fetchTxs codec n (ctx.base)) ∨
    (LogManagerImplementation.dueAt n t = true ∧ n.ledger.low < ctx.wm () ∧
      tx ∈ nudgeTxs codec verify n (ctx.wm ()) (ctx.wmCert ())) := by
  simp only [timeoutTxs, Finset.mem_union] at htx
  rcases htx with (h1 | h1) | h1
  · split_ifs at h1 with hc
    · exact Or.inr (Or.inl ⟨hc.1, hc.2, h1⟩)
    · simp at h1
  · split_ifs at h1 with hc
    · exact Or.inr (Or.inr ⟨hc.1, hc.2, h1⟩)
    · simp at h1
  · split_ifs at h1 with hc
    · exact Or.inl ⟨hc, h1⟩
    · simp at h1

private theorem tr_other_split
    (codec : Codec.Bytes LogManagerImplementation.Message) (hash : Runtime.Hasher)
    (h : Codec.Invertible codec) (n : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature)
    (tx : Tx)
    (htx : tx ∈ otherTxs codec n rt ∪ castTxs codec hash n rt.ctx) :
    (tx ∈ answerTxs codec (preM codec n rt) rt.ctx rt.evt (now n rt) ∧
      MsgKinds codec tx.msg false false true true) ∨
    (tx ∈ staleTxs codec (preK codec n rt) rt (now n rt) ∧
      MsgKinds codec tx.msg false false false true) ∨
    (tx ∈ voterFetchTxs codec n rt ∧ MsgKinds codec tx.msg false
        true false false) ∨
    (tx ∈ castTxs codec hash n rt.ctx ∧ MsgKinds codec tx.msg true
        false false false) ∨ MsgKinds codec tx.msg false false false false := by
  have hK := kinds_other codec n rt h
  simp only [otherTxs, Finset.mem_union] at htx
  rcases htx with (((htx | htx) | htx) | htx)
  · exact Or.inl ⟨htx, hK.1 tx htx⟩
  · exact Or.inr (Or.inl ⟨htx, hK.2.1 tx htx⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨htx, hK.2.2 tx htx⟩))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨htx, ?_⟩)))
    unfold castTxs at htx
    dsimp only at htx
    split at htx
    · exact (kinds_votes codec _ _ _ _ h).1 tx htx
    · simp at htx

private theorem tr_castOf (node : LogManagerImplementation.Node)
    (ctx : LogManagerAPI.Context) (h : (castOf node ctx).isSome = true) :
    node.params.period > 0 ∧
      (castOf node ctx).get!.1 % node.params.period = 0 := by
  unfold castOf at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with hc
  · simp only [ExecutionLedger.reaches, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hc
    exact ⟨hc.1.1.1, hc.1.2⟩
  · simp at h

private theorem tr_castTxs_mem
    (codec : Codec.Bytes LogManagerImplementation.Message) (hash : Runtime.Hasher)
    (node : LogManagerImplementation.Node) (ctx : LogManagerAPI.Context)
    (tx : Tx) : tx ∈ castTxs codec hash node ctx ↔
      (castOf node ctx).isSome = true ∧ tx.dest < node.params.size ∧
      tx.msg = voteMsg codec node.params.id (castOf node ctx).get!.1
        (hash (castOf node ctx).get!.2) ∧ tx.sigs =
        [voteRaw codec (castOf node ctx).get!.1
          (hash (castOf node ctx).get!.2)] := by
  unfold castTxs
  dsimp only
  split_ifs with hc
  · simp only [voteTxs, Dafny.Set.mem_ofFn, hc, true_and]
    constructor
    · rintro ⟨d, hd, rfl⟩; exact ⟨hd, rfl, rfl⟩
    · rintro ⟨hd, hm, hs⟩; exact ⟨tx.dest, hd, by cases tx; simp_all⟩
  · simp [hc]

theorem step_ck_forms {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : (match tr with | .local_ _ _ _ => True | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr) :
    match tr with
    | .local_ dest _ _ =>
      (let h := stepHandle crypto codec st tr
        ∀ tx, tx ∈ h.2 ∧ (voteKeyOf codec tx.msg).isSome = true →
          (voteKeyOf codec tx.msg).get!.1 = dest ∧
          CkSendC st tr (voteKeyOf codec tx.msg).get!.2 ∧
          (match codec.dec tx.msg with
            | some (.checkpoint _ craw) => tx.sigs = [craw]
            | _ => False) ∧
          st.nodes[dest]!.get!.params.period > 0 ∧
          (voteKeyOf codec tx.msg).get!.2 % st.nodes[dest]!.get!.params.period =
              0) ∧
      (let h := stepHandle crypto codec st tr
        ∀ (num : SeqNum) (d : Nat), CkSendC st tr num ∧
          d < st.nodes.length → CkTxTo codec h.2 d dest num)
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.1.elim
  obtain ⟨hd, hs, -⟩ := h3.2
  have hinv := mc_nodeInvarAt h2 dest hd hs
  have hS := step_txs_split crypto (addr := addr) codec st (.local_ dest ctx l) h3
    h2.dir
  simp only at hS ⊢
  cases l with
  | timeout ltime =>
    simp only [CkSendC] at hS ⊢
    generalize st.nodes[dest]!.get! = n at hS hinv ⊢
    generalize
        (stepHandle crypto codec st (.local_ dest ctx (.timeout ltime))).2 =
        H at hS ⊢
    subst hS
    by_cases hI : Idle n ctx
    · rw [ite_eq_left hI]
      exact ⟨fun tx htx => by simp at htx, fun num d hc => (hc.1.1 hI).elim⟩
    rw [ite_eq_right hI]
    refine
        ⟨fun tx ⟨htx, hk⟩ => ?_, fun num d ⟨⟨_, hdue, hm, hlo, hhi⟩, hdl⟩ => ?_⟩
    · rcases tr_timeout_split codec _ _ n ctx ltime tx
          htx with ⟨hdue, hr⟩ | ⟨-, -, hf⟩ | ⟨-, -, hN⟩
      · obtain ⟨m, hm, hlo, hhi, hmsg, hsig⟩ :=
            (kinds_retx codec _ n _ h1).2 tx hr
        have hV :=
            kinds_votes codec n.params.id n.params.size m
              (crypto.hash (n.snaps.get! m)) h1
        have hck := hinv.ck.snaps m hm
        rw [hmsg, hV.2.1, hsig]
        simp only [Option.get!_some]
        refine ⟨hinv.id, ⟨hI, hdue, hm, hlo, hhi⟩, ?_, hck.2.2.1, hck.2.2.2⟩
        have hd := decodes codec
            (.checkpoint n.params.id
              (voteRaw codec m (crypto.hash (n.snaps.get! m)))) h1
        simp only [voteMsg, hd]
      · simp only [fetchTxs, allTxs, Dafny.Set.mem_ofFn] at hf
        obtain ⟨_, _, rfl⟩ := hf
        have := (kinds_msg codec (.fetch n.params.id (ctx.base)) h1).1 rfl
        simp [Option.isNone_iff_eq_none.1 this] at hk
      · simp [Option.isNone_iff_eq_none.1 ((kinds_nudge codec _ n _ _ h1 tx hN).1 rfl)] at hk
    · refine ⟨(⟨d, voteMsg codec n.params.id num (crypto.hash (n.snaps.get! num)),
          [voteRaw codec num (crypto.hash (n.snaps.get! num))]⟩ :
            Tx), ?_, rfl, ?_⟩
      · rw [timeoutTxs]
        simp only [Finset.mem_union]
        right
        rw [ite_eq_left hdue]
        exact tr_retx_has codec _ n n.ledger.exec num d
            ⟨hm, hlo, hhi, by rw [hinv.size]; exact hdl⟩
      · rw [(kinds_votes codec n.params.id n.params.size num
            (crypto.hash (n.snaps.get! num)) h1).2.1, hinv.id]
  | _ =>
    simp only [CkSendC] at hS ⊢
    generalize (stepHandle crypto codec st _).2 = H at hS ⊢
    subst hS
    generalize st.nodes[dest]!.get! = n at hinv ⊢
    refine ⟨fun tx ⟨htx, hk⟩ => ?_, fun num d ⟨⟨hc, hnum⟩, hdl⟩ => ?_⟩
    · rcases tr_other_split codec _ h1 _ _ tx
            htx with ⟨-, hK⟩ | ⟨-, hK⟩ | ⟨-, hK⟩ |
          ⟨hc, -⟩ | hK
      · simp [Option.isNone_iff_eq_none.1 (hK.1 rfl)] at hk
      · simp [Option.isNone_iff_eq_none.1 (hK.1 rfl)] at hk
      · simp [Option.isNone_iff_eq_none.1 (hK.1 rfl)] at hk
      · obtain ⟨hcs, -, hmsg, hsig⟩ := (tr_castTxs_mem codec _ _ _ tx).1 hc
        simp only [stepInput] at hcs hmsg hsig
        have hV :=
          kinds_votes codec n.params.id n.params.size (castOf n ctx).get!.1
          (crypto.hash (castOf n ctx).get!.2) h1
        have hP := tr_castOf n ctx hcs
        rw [hmsg, hV.2.1, hsig]
        simp only [Option.get!_some]
        refine ⟨hinv.id, ⟨hcs, trivial⟩, ?_, hP.1, hP.2⟩
        have hd := decodes codec (.checkpoint n.params.id
          (voteRaw codec (castOf n ctx).get!.1
            (crypto.hash (castOf n ctx).get!.2))) h1
        simp only [voteMsg, hd]
      · simp [Option.isNone_iff_eq_none.1 (hK.1 rfl)] at hk
    · refine ⟨(⟨d, voteMsg codec n.params.id num (crypto.hash (castOf n ctx).get!.2),
          [voteRaw codec num (crypto.hash (castOf n ctx).get!.2)]⟩ :
            Tx), ?_, rfl, ?_⟩
      · simp only [Finset.mem_union]
        right
        rw [tr_castTxs_mem]
        subst hnum
        exact ⟨hc, by rw [hinv.size]; exact hdl, rfl, rfl⟩
      · rw [(kinds_votes codec n.params.id n.params.size num
          (crypto.hash (castOf n ctx).get!.2) h1).2.1, hinv.id]

private theorem tr_voter_fetchMsg
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (msg : Runtime.Message) (sigs : List Signature)
    (hev : rt.evt = .message msg sigs) (tx : Tx) :
    tx ∈ voterFetchTxs codec node rt ↔
      VoterFetchAt codec node rt ∧ ∃ voter craw, codec.dec msg =
        some (.checkpoint voter craw) ∧ tx =
          ⟨voter, codec.enc (.fetch node.params.id (rt.ctx.base)), []⟩ := by
  unfold voterFetchTxs
  by_cases hv : VoterFetchAt codec node rt
  · rw [ite_eq_left hv]
    simp only [hev, hv, true_and]
    rcases hd : codec.dec msg with _ | m
    · simp
    · cases m <;> simp [eq_comm]
  · rw [ite_eq_right hv]
    simp [hv]

private theorem tr_voter_fetch_not
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (hev : rt.evt = .interrupt) : voterFetchTxs codec node rt = ∅ := by
  unfold voterFetchTxs
  split_ifs with hv
  · simp only [hev]
  · rfl

theorem step_fetch_forms {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : (match tr with | .local_ _ _ _ => True | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr) :
    match tr with
    | .local_ dest _ _ =>
      (let h := stepHandle crypto codec st tr
        ∀ tx, tx ∈ h.2 ∧
          (AbstractLogManager.fetchOf codec tx.msg).isSome = true →
          (AbstractLogManager.fetchOf codec tx.msg).get!.1 = dest ∧
          FetchSendC crypto codec st tr tx.dest
            (AbstractLogManager.fetchOf codec tx.msg).get!.2) ∧
      (let h := stepHandle crypto codec st tr
        ∀ (holder : NodeID) (num : SeqNum),
          FetchSendC crypto codec st tr holder num →
            ({ dest := holder, msg := fetchMsg codec dest num, sigs := [] } :
              Tx) ∈ h.2)
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.1.elim
  obtain ⟨hd, hs, -⟩ := h3.2
  have hinv := mc_nodeInvarAt h2 dest hd hs
  have hS := step_txs_split crypto (addr := addr) codec st (.local_ dest ctx l) h3
    h2.dir
  simp only at hS ⊢
  have hF := decodes codec (.fetch dest (ctx.base)) h1
  cases l with
  | timeout ltime =>
    simp only [FetchSendC] at hS ⊢
    generalize st.nodes[dest]!.get! = n at hS hinv ⊢
    generalize
        (stepHandle crypto codec st (.local_ dest ctx (.timeout ltime))).2 =
        H at hS ⊢
    subst hS
    by_cases hI : Idle n ctx
    · rw [ite_eq_left hI]
      exact
          ⟨fun tx htx => by simp at htx, fun holder num hc => (hc.2.1 hI).elim⟩
    rw [ite_eq_right hI]
    refine
        ⟨fun tx ⟨htx, hk⟩ => ?_, fun holder num ⟨hnum, _, hdue, hc, hhl⟩ => ?_⟩
    · rcases tr_timeout_split codec _ _ n ctx ltime tx
          htx with ⟨-, hr⟩ | ⟨hdue, hc, hf⟩ | ⟨-, -, hN⟩
      · simp [Option.isNone_iff_eq_none.1
            (((kinds_retx codec _ n _ h1).1 tx hr).2.1 rfl)] at hk
      · simp only [fetchTxs, allTxs, Dafny.Set.mem_ofFn] at hf
        obtain ⟨d, hdl, rfl⟩ := hf
        simp only [hinv.id] at hF ⊢
        simp only [AbstractLogManager.fetchOf, hF, Option.get!_some]
        exact
            ⟨by trivial, by trivial, hI, hdue, hc, by rw [← hinv.size]; exact hdl⟩
      · simp [Option.isNone_iff_eq_none.1 ((kinds_nudge codec _ n _ _ h1 tx hN).2.1 rfl)] at hk
    · rw [timeoutTxs]
      simp only [Finset.mem_union]
      left; left
      rw [ite_eq_left ⟨hdue, hc⟩]
      simp only [fetchTxs, allTxs, Dafny.Set.mem_ofFn, fetchMsg, hinv.id, hnum]
      exact ⟨holder, by rw [hinv.size]; exact hhl, rfl⟩
  | interrupt =>
    simp only [FetchSendC, stepInput, EnumeratedNetwork.transitionEvent,
      and_false, false_imp_iff, implies_true, and_true] at hS ⊢
    generalize st.nodes[dest]!.get! = n at hS hinv ⊢
    generalize (stepHandle crypto codec st (.local_ dest ctx .interrupt)).2 =
        H at hS ⊢
    subst hS
    intro tx ⟨htx, hk⟩
    rcases tr_other_split codec _ h1 _ _
        tx htx with
      ⟨-, hK⟩ | ⟨-, hK⟩ | ⟨hv, -⟩ | ⟨-, hK⟩ | hK
    · simp [Option.isNone_iff_eq_none.1 (hK.2.1 rfl)] at hk
    · simp [Option.isNone_iff_eq_none.1 (hK.2.1 rfl)] at hk
    · rw [tr_voter_fetch_not codec n _ rfl] at hv; simp at hv
    · simp [Option.isNone_iff_eq_none.1 (hK.2.1 rfl)] at hk
    · simp [Option.isNone_iff_eq_none.1 (hK.2.1 rfl)] at hk
  | message c src m p =>
    simp only [FetchSendC, stepInput, EnumeratedNetwork.transitionEvent] at hS ⊢
    generalize st.nodes[dest]!.get! = n at hS hinv ⊢
    generalize
        (stepHandle crypto codec st (.local_ dest ctx (.message c src m p))).2 =
        H at hS ⊢
    subst hS
    refine ⟨fun tx ⟨htx, hk⟩ => ?_, fun holder num ⟨hnum, hv, hm⟩ => ?_⟩
    · rcases tr_other_split codec _ h1 _ _
          tx htx with
        ⟨-, hK⟩ | ⟨-, hK⟩ | ⟨hv, -⟩ | ⟨-, hK⟩ | hK
      · simp [Option.isNone_iff_eq_none.1 (hK.2.1 rfl)] at hk
      · simp [Option.isNone_iff_eq_none.1 (hK.2.1 rfl)] at hk
      · obtain ⟨hva, voter, craw, hdc, rfl⟩ :=
            (tr_voter_fetchMsg codec n _ _ _ rfl tx).1 hv
        simp only [hinv.id] at hF ⊢
        simp only [AbstractLogManager.fetchOf, hF, Option.get!_some, hdc]
        exact ⟨by trivial, by trivial, hva, by trivial⟩
      · simp [Option.isNone_iff_eq_none.1 (hK.2.1 rfl)] at hk
      · simp [Option.isNone_iff_eq_none.1 (hK.2.1 rfl)] at hk
    · simp only [Finset.mem_union]
      left
      rcases hdc : codec.dec m with _ | mm
      · rw [hdc] at hm; exact hm.elim
      cases mm with
      | checkpoint voter craw =>
        rw [hdc] at hm
        simp only at hm
        subst hm hnum
        simp only [otherTxs, Finset.mem_union]
        right
        rw [tr_voter_fetchMsg codec n _ _ _ rfl]
        exact ⟨hv, holder, craw, hdc, by simp [fetchMsg, hinv.id]⟩
      | _ => rw [hdc] at hm; exact hm.elim

theorem preM_fetched (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (h1 : match rt.evt with | .timeout _ => False | _ => True)
    {ρ : NodeID → Option NodeID} (h2 : NetSys ρ rt.sys) :
    (preM codec node rt).fetched =
      (LogManagerImplementation.store node (rt.ctx.fetched)).fetched ∧
    (preM codec node rt).ledger = node.ledger ∧
      (preM codec node rt).params = node.params := by
  unfold preM
  rw [mc_count_shape]
  show (pre3 node rt.ctx).fetched = _ ∧ (pre3 node rt.ctx).ledger = _ ∧
    (pre3 node rt.ctx).params = _
  unfold pre3 LogManagerImplementation.store
  dsimp only
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private theorem tr_voters_round_trip_step (src : NodeID)
    (sig : Signature) (tail : Codec.BytesT) :
    let data := [(1 : StreamCodec.Byte)].toByteArray ++
      StreamCodec.encodeNat src ++ StreamCodec.encodeNat sig.size ++ sig ++ tail
    ProtocolDefinitions.decodeVoters data =
      ([(src, sig)] ++ (ProtocolDefinitions.decodeVoters tail).1,
        (ProtocolDefinitions.decodeVoters tail).2) := by
  intro data
  simp only [data]
  rw [ProtocolDefinitions.decodeVoters]
  simp

private theorem tr_voters_round_trip
    (voters : List (NodeID × Signature)) (rest : Codec.BytesT) :
    ProtocolDefinitions.decodeVoters
      (ProtocolDefinitions.encodeVoters voters ++ rest) = (voters, rest) := by
  induction voters with
  | nil =>
    rw [ProtocolDefinitions.encodeVoters, ProtocolDefinitions.decodeVoters]
    simp
  | cons v vs ih =>
    have he : ProtocolDefinitions.encodeVoters (v :: vs) ++ rest =
        [(1 : StreamCodec.Byte)].toByteArray ++ StreamCodec.encodeNat v.1 ++
          StreamCodec.encodeNat v.2.size ++ v.2 ++
            (ProtocolDefinitions.encodeVoters vs ++ rest) := by
      rw [ProtocolDefinitions.encodeVoters]
      simp
    rw [he, tr_voters_round_trip_step, ih]
    simp

private theorem tr_cert_round_trip (c : ValueCertificate) :
    ProtocolDefinitions.decodeValueCertificate
      (ProtocolDefinitions.encodeValueCertificate c) = some c := by
  simp [ProtocolDefinitions.decodeValueCertificate,
    ProtocolDefinitions.encodeValueCertificate, tr_voters_round_trip]

theorem step_dec_forms {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : (match tr with | .local_ _ _ _ => True | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr) :
    (let h := stepHandle crypto codec st tr
      ∀ tx, tx ∈ h.2 ∧
        (AbstractLogManager.decisionOf codec tx.msg).isSome = true →
        let d := (AbstractLogManager.decisionOf codec tx.msg).get!
        DecSendC crypto codec st tr tx.dest d.1 d.2.1 d.2.2) ∧
    (let h := stepHandle crypto codec st tr
      ∀ (asker : NodeID) (num : SeqNum) (epoch : Nat) (cert : ValueCertificate),
        DecSendC crypto codec st tr asker num epoch cert →
          ∃ tx, tx ∈ h.2 ∧ tx.dest = asker ∧
            AbstractLogManager.decisionOf codec tx.msg =
              some (num, epoch, cert)) := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.1.elim
  have hS := step_txs_split crypto (addr := addr) codec st (.local_ dest ctx l) h3
    h2.dir
  simp only at hS
  have hnet :=
    (procedures_netSys crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
    (stepTime st dest) (fun _ _ _ => { force := fun _ => true })).1
  cases l with
  | timeout ltime =>
    simp only [DecSendC] at hS ⊢
    generalize st.nodes[dest]!.get! = n at hS ⊢
    generalize
        (stepHandle crypto codec st (.local_ dest ctx (.timeout ltime))).2 =
        H at hS ⊢
    subst hS
    refine ⟨fun tx ⟨htx, hk⟩ => ?_, fun _ _ _ _ hc => hc.1.elim⟩
    by_cases hI : Idle n ctx
    · rw [ite_eq_left hI] at htx; simp at htx
    rw [ite_eq_right hI] at htx
    rcases tr_timeout_split codec _ _ n ctx ltime tx
        htx with ⟨-, hr⟩ | ⟨-, -, hf⟩ | ⟨-, -, hN⟩
    · simp [Option.isNone_iff_eq_none.1
          (((kinds_retx codec _ n _ h1).1 tx hr).2.2.1 rfl)] at hk
    · simp only [fetchTxs, allTxs, Dafny.Set.mem_ofFn] at hf
      obtain ⟨_, _, rfl⟩ := hf
      have := (kinds_msg codec (.fetch n.params.id (ctx.base)) h1).2.2.1 rfl
      simp [Option.isNone_iff_eq_none.1 this] at hk
    · simp [Option.isNone_iff_eq_none.1 ((kinds_nudge codec _ n _ _ h1 tx hN).2.2.1 rfl)] at hk
  | interrupt =>
    simp only [DecSendC, stepInput, EnumeratedNetwork.transitionEvent] at hS ⊢
    generalize st.nodes[dest]!.get! = n at hS ⊢
    generalize (stepHandle crypto codec st (.local_ dest ctx .interrupt)).2 =
        H at hS ⊢
    subst hS
    refine ⟨fun tx ⟨htx, hk⟩ => ?_, fun _ _ _ _ hc => hc.1.elim⟩
    rcases tr_other_split codec _ h1 _ _
        tx htx with
      ⟨ha, -⟩ | ⟨-, hK⟩ | ⟨-, hK⟩ | ⟨-, hK⟩ | hK
    · simp [answerTxs] at ha
    · simp [Option.isNone_iff_eq_none.1 (hK.2.2.1 rfl)] at hk
    · simp [Option.isNone_iff_eq_none.1 (hK.2.2.1 rfl)] at hk
    · simp [Option.isNone_iff_eq_none.1 (hK.2.2.1 rfl)] at hk
    · simp [Option.isNone_iff_eq_none.1 (hK.2.2.1 rfl)] at hk
  | message c src m p =>
    simp only [DecSendC] at hS ⊢
    generalize hn : st.nodes[dest]!.get! = n at hS ⊢
    have hM := preM_fetched codec n
      (stepInput crypto st (.local_ dest ctx (.message c src m p)))
      (by simp [stepInput, EnumeratedNetwork.transitionEvent]) hnet
    generalize
        (stepHandle crypto codec st (.local_ dest ctx (.message c src m p))).2 =
        H at hS ⊢
    generalize hrt :
        stepInput crypto st (.local_ dest ctx (.message c src m p)) =
        rt at hM hS ⊢
    subst hS
    have hev : rt.evt = .message m (EnumeratedNetwork.signMessages crypto p src) := by
      rw [← hrt]; rfl
    have hctx : rt.ctx = ctx := by rw [← hrt]; rfl
    obtain ⟨-, hML, hMP⟩ := hM
    simp only [hev] at ⊢
    refine ⟨fun tx ⟨htx, hk⟩ => ?_, fun asker num epoch cert hc => ?_⟩
    · rcases tr_other_split codec _ h1 _ _
          tx htx with
        ⟨ha, -⟩ | ⟨-, hK⟩ | ⟨-, hK⟩ | ⟨-, hK⟩ | hK
      · refine ⟨trivial, ?_⟩
        simp only [answerTxs, hev, hctx] at ha ⊢
        revert ha
        rcases hdc : codec.dec m with _ | mm
        · simp
        cases mm with
        | fetch asker num =>
          simp only
          intro ha
          rw [hML, hMP] at ha
          by_cases hlo : asker < n.params.size ∧ num < n.ledger.low
          · rw [ite_eq_left hlo] at ha
            simp [Option.isNone_iff_eq_none.1
              ((kinds_stable codec _ asker _ _ h1 tx ha).2.2.1 rfl)] at hk
          rw [ite_eq_right hlo] at ha
          by_cases has : asker < n.params.size
          · rw [ite_eq_left has] at ha
            by_cases hd : (answerOf (preM codec n rt) ctx num).isSome = true
            · rw [ite_eq_left hd] at ha
              simp only [Finset.mem_singleton] at ha
              subst ha
              have hD := decodes codec
                (.decision num (answerOf (preM codec n rt) ctx num).get!.1
                (ProtocolDefinitions.encodeValueCertificate
                  (answerOf (preM codec n rt) ctx num).get!.2)) h1
              simp only [AbstractLogManager.decisionOf, hD, tr_cert_round_trip,
                  Option.get!_some]
              refine ⟨trivial, trivial, has, Nat.le_of_not_lt
                  (fun h => hlo ⟨has, h⟩), ?_⟩
              rcases hA : answerOf (preM codec n rt) ctx num with _ | v
              · rw [hA] at hd; simp at hd
              · simp
            · rw [ite_eq_right hd] at ha; simp at ha
          · rw [ite_eq_right has] at ha; simp at ha
        | _ => simp
      · simp [Option.isNone_iff_eq_none.1 (hK.2.2.1 rfl)] at hk
      · simp [Option.isNone_iff_eq_none.1 (hK.2.2.1 rfl)] at hk
      · simp [Option.isNone_iff_eq_none.1 (hK.2.2.1 rfl)] at hk
      · simp [Option.isNone_iff_eq_none.1 (hK.2.2.1 rfl)] at hk
    · obtain ⟨-, hc⟩ := hc
      rcases hdc : codec.dec m with _ | mm
      · rw [hdc] at hc; exact hc.elim
      cases mm with
      | fetch a k =>
        rw [hdc] at hc
        obtain ⟨rfl, rfl, has, hlo, hans⟩ := hc
        refine ⟨⟨a, decMsg codec k (epoch, cert), []⟩, ?_, rfl, ?_⟩
        · simp only [Finset.mem_union, otherTxs]
          left; left; left
          simp only [answerTxs, hev, hctx, hdc]
          rw [hML, hMP, ite_eq_right (by unfold SeqNum at *; omega),
              ite_eq_left has]
          rw [hans]
          simp [decMsg]
        · have hD := decodes codec (.decision k epoch
            (ProtocolDefinitions.encodeValueCertificate cert)) h1
          simp only [AbstractLogManager.decisionOf, decMsg, hD,
              tr_cert_round_trip]
      | _ => rw [hdc] at hc; exact hc.elim

private def TrKeeps (a b : LogManagerImplementation.Node) : Prop :=
  a.ledger = b.ledger ∧ a.params = b.params ∧ a.scert = b.scert ∧
    a.answered = b.answered

private theorem trKeeps_trans {a b c : LogManagerImplementation.Node}
    (h1 : TrKeeps a b) (h2 : TrKeeps b c) : TrKeeps a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
      h1.2.2.2.trans h2.2.2.2⟩

private theorem trKeeps_preM
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) : TrKeeps (preM codec node rt) node := by
  unfold preM
  rw [mc_count_shape]
  show TrKeeps (pre3 node rt.ctx) node
  unfold pre3 LogManagerImplementation.store
  dsimp only
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem tr_preK_not_fetch
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (m : Runtime.Message) (sigs : List Signature)
    (hev : rt.evt = .message m sigs)
    (hf : ∀ a k, codec.dec m ≠ some (.fetch a k)) :
    preK codec node rt = preM codec node rt := by
  unfold preK LogManagerImplementation.answer
  split
  next emsg _ he =>
    rw [hev] at he
    cases he
    dsimp only
    split
    next a k hd => exact (hf a k hd).elim
    · rfl
  · rfl

private theorem tr_mayAnswer_keeps {a b : LogManagerImplementation.Node}
    (h : TrKeeps a b) (d : NodeID) (now : Time) :
    LogManagerImplementation.mayAnswer a d now =
      LogManagerImplementation.mayAnswer b d now := by
  simp only [LogManagerImplementation.mayAnswer, h.1, h.2.1, h.2.2.2]

private theorem tr_stable_mem
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (dest : NodeID) (full : Bool)
    (now : Time) (tx : Tx) : tx ∈ stableTxs codec node dest full now ↔
      LogManagerImplementation.mayAnswer node dest now = true ∧
      tx = ⟨dest, stableMsg codec node.ledger.low
        (RuntimeLibrary.packPair node.scert
          (if full then node.sstate else ByteArray.empty)), []⟩ := by
  unfold stableTxs
  by_cases h : LogManagerImplementation.mayAnswer node dest now = true <;>
    simp [h]

private theorem tr_staleVoteAt_iff
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (now : Time) (m : Runtime.Message) (sigs : List Signature)
    (hev : rt.evt = .message m sigs) (v : NodeID)
    (craw : Runtime.Message) (hdc : codec.dec m = some (.checkpoint v craw)) :
    StaleVoteAt codec node rt now ↔ StaleVoteCore codec node rt ∧
        LogManagerImplementation.mayAnswer node v now = true := by
  unfold StaleVoteAt StaleVoteCore
  rw [hev]
  simp only [hdc]
  rcases hr : codec.dec craw with _ | r
  · simp
  · cases r <;> (simp; try tauto)

private theorem tr_staleTxs_ck
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (now : Time) (m : Runtime.Message) (sigs : List Signature)
    (hev : rt.evt = .message m sigs) (v : NodeID)
    (craw : Runtime.Message) (hdc : codec.dec m = some (.checkpoint v craw))
    (tx : Tx) : tx ∈ staleTxs codec node rt now ↔
      StaleVoteAt codec node rt now ∧
        tx ∈ stableTxs codec node v (staleFull codec node craw) now := by
  unfold staleTxs
  split_ifs with h
  · rw [hev]; simp only [hdc, h, true_and]
  · simp [h]

private theorem tr_staleTxs_not_ck
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) (now : Time)
    (h : ∀ m sigs v craw, rt.evt = .message m sigs → codec.dec m ≠ some
        (.checkpoint v craw)) : staleTxs codec node rt now = ∅ := by
  unfold staleTxs
  split_ifs
  · split
    next m sigs he =>
      split
      next v craw hd => exact (h m sigs v craw he hd).elim
      · rfl
    · rfl
  · rfl

private theorem tr_staleAsker_fetch
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (m : Runtime.Message) (sigs : List Signature)
    (hev : rt.evt = .message m sigs) (a : NodeID) (k : SeqNum)
    (hdc : codec.dec m = some (.fetch a k)) : staleAskerC codec node rt =
      if a < node.params.size ∧ k < node.ledger.low then some a else none := by
  unfold staleAskerC StaleVoteCore
  rw [hev]
  simp only [hdc]
  split_ifs <;> simp_all

private theorem tr_staleAsker_ck
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (m : Runtime.Message) (sigs : List Signature)
    (hev : rt.evt = .message m sigs) (v : NodeID)
    (craw : Runtime.Message) (hdc : codec.dec m = some (.checkpoint v craw)) :
    staleAskerC codec node rt =
      if StaleVoteCore codec node rt then some v else none := by
  unfold staleAskerC
  rw [hev]
  simp only [hdc]
  rfl

private theorem tr_staleAsker_other
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (m : Runtime.Message) (sigs : List Signature)
    (hev : rt.evt = .message m sigs)
    (hf : ∀ a k, codec.dec m ≠ some (.fetch a k))
    (hc : ∀ v craw, codec.dec m ≠ some (.checkpoint v craw)) :
    staleAskerC codec node rt = none := by
  unfold staleAskerC StaleVoteCore
  rw [hev]
  rcases hd : codec.dec m with _ | mm
  · simp
  · cases mm <;> simp_all

private theorem tr_dec_cases (o : Option LogManagerImplementation.Message) :
    (∃ a k, o = some (.fetch a k)) ∨ (∃ v c, o = some (.checkpoint v c)) ∨
    ((∀ a k, o ≠ some (.fetch a k)) ∧ ∀ v c, o ≠ some (.checkpoint v c)) := by
  rcases o with _ | m
  · simp
  · cases m <;> simp

private theorem tr_no_stab
    {codec : Codec.Bytes LogManagerImplementation.Message}
    {msg : Runtime.Message} {ck fe de : Bool}
    (hK : MsgKinds codec msg ck fe de false)
    (hs : (AbstractLogManager.stableOf codec msg).isSome = true ∧
      (AbstractLogManager.stableOf codec msg).get!.1 ≠ 0) : False := by
  rcases hK.2.2.2 rfl with h | h
  · simp [Option.isNone_iff_eq_none.1 h] at hs
  · exact hs.2 h

private theorem tr_staleVoteCore_keeps
    (codec : Codec.Bytes LogManagerImplementation.Message)
    {a b : LogManagerImplementation.Node} (h : TrKeeps a b)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature) :
    StaleVoteCore codec a rt ↔ StaleVoteCore codec b rt := by
  simp only [StaleVoteCore, h.1, h.2.1]

private theorem trKeeps_preM_sstate
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) : (preM codec node rt).sstate = node.sstate := by
  unfold preM
  rw [mc_count_shape]
  show (pre3 node rt.ctx).sstate = node.sstate
  unfold pre3 LogManagerImplementation.store
  dsimp only
  split_ifs <;> rfl

private theorem tr_staleFull_keeps
    (codec : Codec.Bytes LogManagerImplementation.Message)
    {a b : LogManagerImplementation.Node} (h : TrKeeps a b)
    (craw : Runtime.Message) : staleFull codec a craw = staleFull codec b craw := by
  simp only [staleFull, h.1]

private theorem tr_verifier_signed {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : LogManagerNetwork.State) (src : NodeID)
    (raw : Runtime.Message) (sig : Signature)
    (h1 : src < st.nodes.length ∧ st.nodes[src]!.isSome = true)
    (h2 : verifier crypto (Private.mk st.nodes st.sched.signed) src raw
        sig () = true) : EnumeratedNetwork.Envelope.mk src raw ∈ st.sched.signed := by
  simp only [verifier, EnumeratedNetwork.nodeVerify_eq_true_iff, EnumeratedNetwork.verify,
    decide_eq_true_eq] at h2
  apply h2.2.2
  have hl : src < (EnumeratedNetwork.honestNodes st.nodes).length := by
    simpa [EnumeratedNetwork.honestNodes, Dafny.Seq.length_gen] using h1.1
  refine ⟨hl, ?_⟩
  rw [getElem!_pos _ src hl]
  simp only [EnumeratedNetwork.honestNodes, List.getElem_map]
  have := h1.2
  rw [getElem!_pos st.nodes src h1.1] at this
  simpa using this

theorem tr_stale_signed {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (h1 : Codec.Invertible codec)
    (hSI : SignedInvar crypto codec st)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (hv : ∀ a b c, rt.sys.verify a b c () =
      verifier crypto (Private.mk st.nodes st.sched.signed) a b c ())
    (m : Runtime.Message) (sigs : List Signature)
    (hev : rt.evt = .message m sigs) (v : NodeID) (craw : Runtime.Message)
    (hdc : codec.dec m = some (.checkpoint v craw))
    (hcore : StaleVoteCore codec node rt)
    (hfull : staleFull codec node craw = false) (hh : HonestAt st.nodes v) :
    ∃ s, SignedCk crypto codec st.sched.signed v node.ledger.low s := by
  unfold StaleVoteCore at hcore
  rw [hev] at hcore
  simp only [hdc] at hcore
  obtain ⟨-, -, -, -, hr⟩ := hcore
  unfold staleFull at hfull
  rcases hd : codec.dec craw with _ | r
  · simp only [hd] at hr
  cases r with
  | rawCheckpoint cnum dg =>
    simp only [hd] at hr hfull
    obtain ⟨-, hle, hver⟩ := hr
    rw [hv] at hver
    have hin := tr_verifier_signed crypto st v craw _ hh hver
    obtain ⟨n', s, hs, -⟩ := hSI _ ⟨hin, hh.1, hh.2⟩
    simp only at hs
    have hd2 := hd
    rw [hs] at hd2
    simp only [voteRaw, decodes codec _ h1, Option.some.injEq,
      LogManagerAPI.Message.rawCheckpoint.injEq] at hd2
    simp only [decide_eq_false_iff_not, Nat.not_lt] at hfull
    have hc : cnum = node.ledger.low := by unfold SeqNum at *; omega
    refine ⟨s, ?_⟩
    unfold SignedCk
    rw [← hc, ← hd2.1]
    rw [hs] at hin
    exact hin
  | _ => simp only [hd] at hr

theorem step_stab_forms {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : (match tr with | .local_ _ _ _ => True | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr)
    (hnt : ∀ (d : NodeID) (c : LogManagerAPI.Context) (t : Time),
      tr ≠ .local_ d c (.timeout t)) :
    match tr with
    | .local_ id _ _ =>
      (let h := stepHandle crypto codec st tr
        let n := st.nodes[id]!.get!
        ∀ tx, tx ∈ h.2 ∧
            (AbstractLogManager.stableOf codec tx.msg).isSome = true ∧
            (AbstractLogManager.stableOf codec tx.msg).get!.1 ≠ 0 →
          (∃ full : Bool, tx.msg = stableMsg codec n.ledger.low
              (RuntimeLibrary.packPair n.scert
                (if full then n.sstate else ByteArray.empty)) ∧
            (full = false → HonestAt st.nodes tx.dest →
              ∃ s, SignedCk crypto codec st.sched.signed tx.dest
                n.ledger.low s)) ∧
          StabSendC crypto codec st tr tx.dest n.ledger.low) ∧
      (let h := stepHandle crypto codec st tr
        let n := st.nodes[id]!.get!
        ∀ (dest : NodeID) (num : SeqNum),
          StabSendC crypto codec st tr dest num →
            ∃ full : Bool,
            ({ dest := dest, msg := stableMsg codec n.ledger.low
                (RuntimeLibrary.packPair n.scert
                  (if full then n.sstate else ByteArray.empty)), sigs := [] } :
              Tx) ∈ h.2)
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.1.elim
  have hS := step_txs_split crypto (addr := addr) codec st (.local_ dest ctx l) h3
    h2.dir
  simp only at hS ⊢
  cases l with
  | timeout ltime => exact absurd rfl (hnt dest ctx ltime)
  | interrupt =>
    simp only [StabSendC] at hS ⊢
    generalize st.nodes[dest]!.get! = n at hS ⊢
    generalize (stepHandle crypto codec st (.local_ dest ctx .interrupt)).2 =
        H at hS ⊢
    generalize hrt :
        stepInput crypto st (.local_ dest ctx .interrupt) = rt at hS ⊢
    subst hS
    have hev : rt.evt = .interrupt := by rw [← hrt]; rfl
    refine ⟨fun tx ⟨htx, hk⟩ => ?_, fun _ _ hc => hc.1.elim⟩
    exfalso
    rcases tr_other_split codec _ h1 _ _
        tx htx with
      ⟨ha, -⟩ | ⟨hs, -⟩ | ⟨-, hK⟩ | ⟨-, hK⟩ | hK
    · simp [answerTxs, hev] at ha
    · rw [tr_staleTxs_not_ck codec _ rt _
        (fun m sigs v craw he => by rw [hev] at he; cases he)] at hs
      simp at hs
    · exact tr_no_stab hK hk
    · exact tr_no_stab hK hk
    · exact tr_no_stab hK hk
  | message c src m p =>
    simp only [StabSendC] at hS ⊢
    generalize st.nodes[dest]!.get! = n at hS ⊢
    generalize
        (stepHandle crypto codec st (.local_ dest ctx (.message c src m p))).2 =
        H at hS ⊢
    generalize hrt :
        stepInput crypto st (.local_ dest ctx (.message c src m p)) = rt at hS ⊢
    subst hS
    have hev : rt.evt = .message m (EnumeratedNetwork.signMessages crypto p src) := by
      rw [← hrt]; rfl
    have hrv : ∀ a b c, rt.sys.verify a b c () =
        verifier crypto (Private.mk st.nodes st.sched.signed) a b c () := by
      intro a b c; rw [← hrt]; rfl
    have hKp := trKeeps_preM codec n rt
    have hSs := trKeeps_preM_sstate codec n rt
    refine ⟨fun tx ⟨htx, hk⟩ => ?_, fun d num ⟨_, hnum, ha, hmay⟩ => ?_⟩
    · rcases tr_other_split codec _ h1 _ _
          tx htx with
        ⟨ha, -⟩ | ⟨hs, -⟩ | ⟨-, hK⟩ | ⟨-, hK⟩ | hK
      · unfold answerTxs at ha
        rw [hev] at ha
        rcases tr_dec_cases
            (codec.dec m) with ⟨a, k, hdc⟩ | ⟨v, cr, hdc⟩ | ⟨hf, hc⟩
        · simp only [hdc] at ha
          rw [hKp.1, hKp.2.1] at ha
          by_cases hcond : a < n.params.size ∧ k < n.ledger.low
          · rw [ite_eq_left hcond, tr_stable_mem] at ha
            obtain ⟨hm, rfl⟩ := ha
            rw [tr_mayAnswer_keeps hKp] at hm
            refine ⟨⟨true, by rw [hKp.1, hKp.2.2.1, hSs], fun hf => by cases hf⟩,
              trivial, by trivial, ?_, hm⟩
            rw [tr_staleAsker_fetch codec n rt m _ hev a k hdc,
                ite_eq_left hcond]
          · exfalso
            rw [ite_eq_right hcond] at ha
            split_ifs at ha
            · simp only [Finset.mem_singleton] at ha
              subst ha
              exact tr_no_stab (kinds_msg codec (.decision _ _ _) h1) hk
            · simp at ha
            · simp at ha
        · simp [hdc] at ha
        · exfalso
          revert ha
          rcases hd : codec.dec m with _ | mm
          · simp
          · cases mm with
            | fetch a k => exact (hf a k hd).elim
            | _ => simp
      · rcases tr_dec_cases
            (codec.dec m) with ⟨a, k, hdc⟩ | ⟨v, cr, hdc⟩ | ⟨hf, hc⟩
        · exfalso
          rw [tr_staleTxs_not_ck codec _ rt _ (fun m' sigs v craw he => by
            rw [hev] at he; cases he; rw [hdc]; simp)] at hs
          simp at hs
        · have hpk := tr_preK_not_fetch codec n rt m _ hev
              (fun a k => by rw [hdc]; simp)
          rw [tr_staleTxs_ck codec _ rt _ m _ hev v cr hdc, hpk,
            tr_staleVoteAt_iff codec _ rt _ m _ hev v cr hdc,
              tr_stable_mem] at hs
          obtain ⟨⟨hcore, -⟩, hm, rfl⟩ := hs
          rw [tr_mayAnswer_keeps hKp] at hm
          rw [tr_staleVoteCore_keeps codec hKp] at hcore
          refine ⟨⟨staleFull codec n cr, by
              rw [hKp.1, hKp.2.2.1, hSs, tr_staleFull_keeps codec hKp],
              fun hf hh => tr_stale_signed crypto codec st h1 h2.signed n rt
                hrv m _ hev v cr hdc hcore hf hh⟩,
            trivial, by trivial, ?_, hm⟩
          rw [tr_staleAsker_ck codec n rt m _ hev v cr hdc, ite_eq_left hcore]
        · exfalso
          rw [tr_staleTxs_not_ck codec _ rt _ (fun m' sigs v craw he => by
            rw [hev] at he; cases he; exact hc v craw)] at hs
          simp at hs
      · exact (tr_no_stab hK hk).elim
      · exact (tr_no_stab hK hk).elim
      · exact (tr_no_stab hK hk).elim
    · rcases tr_dec_cases
          (codec.dec m) with ⟨a, k, hdc⟩ | ⟨v, cr, hdc⟩ | ⟨hf, hc⟩
      · rw [tr_staleAsker_fetch codec n rt m _ hev a k hdc] at ha
        by_cases hcond : a < n.params.size ∧ k < n.ledger.low
        · rw [ite_eq_left hcond] at ha
          cases ha
          refine ⟨true, ?_⟩
          have hmem : (⟨d, stableMsg codec n.ledger.low
              (RuntimeLibrary.packPair n.scert
                (if true then n.sstate else ByteArray.empty)), []⟩ :
              Tx) ∈
              answerTxs codec (preM codec n rt) rt.ctx rt.evt (now n rt) := by
            unfold answerTxs
            rw [hev]
            simp only [hdc]
            rw [hKp.1, hKp.2.1, ite_eq_left hcond, tr_stable_mem,
                tr_mayAnswer_keeps hKp, hKp.1, hKp.2.2.1, hSs]
            exact ⟨hmay, rfl⟩
          refine Finset.mem_union_left _ ?_
          unfold otherTxs
          exact Finset.mem_union_left _
              (Finset.mem_union_left _ hmem)
        · rw [ite_eq_right hcond] at ha; cases ha
      · rw [tr_staleAsker_ck codec n rt m _ hev v cr hdc] at ha
        by_cases hcore : StaleVoteCore codec n rt
        · rw [ite_eq_left hcore] at ha
          cases ha
          refine ⟨staleFull codec n cr, ?_⟩
          have hpk := tr_preK_not_fetch codec n rt m _ hev
              (fun a k => by rw [hdc]; simp)
          have hmem : (⟨d, stableMsg codec n.ledger.low
              (RuntimeLibrary.packPair n.scert
                (if staleFull codec n cr then n.sstate else ByteArray.empty)),
                []⟩ :
              Tx) ∈
              staleTxs codec (preK codec n rt) rt (now n rt) := by
            rw [tr_staleTxs_ck codec _ rt _ m _ hev d cr hdc, hpk,
              tr_staleVoteAt_iff codec _ rt _ m _ hev d cr hdc, tr_stable_mem,
              tr_staleVoteCore_keeps codec hKp, tr_mayAnswer_keeps hKp,
                hKp.1, hKp.2.2.1, hSs, tr_staleFull_keeps codec hKp]
            exact ⟨⟨hcore, hmay⟩, hmay, rfl⟩
          refine Finset.mem_union_left _ ?_
          unfold otherTxs
          exact Finset.mem_union_left _
              (Finset.mem_union_right _ hmem)
        · rw [ite_eq_right hcore] at ha; cases ha
      · rw [tr_staleAsker_other codec n rt m _ hev hf hc] at ha; cases ha

theorem step_nudge_forms {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : (match tr with | .local_ _ _ _ => True | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr) :
    match tr with
    | .local_ _ ctx (.timeout _) =>
      (let h := stepHandle crypto codec st tr
        ∀ tx, tx ∈ h.2 ∧
            (AbstractLogManager.stableOf codec tx.msg).isSome = true ∧
            (AbstractLogManager.stableOf codec tx.msg).get!.1 ≠ 0 →
          tx.msg = nudgeMsg codec (ctx.wm ()) (ctx.wmCert ()) ∧
          NudgeSendC crypto codec st tr tx.dest (ctx.wm ())) ∧
      (let h := stepHandle crypto codec st tr
        ∀ (dest : NodeID) (num : SeqNum),
          NudgeSendC crypto codec st tr dest num →
            ({ dest := dest, msg := nudgeMsg codec num (ctx.wmCert ()), sigs := [] } :
              Tx) ∈ h.2)
    | _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.1.elim
  cases l with
  | timeout ltime =>
    have hS := step_txs_split crypto (addr := addr) codec st
      (.local_ dest ctx (.timeout ltime)) h3 h2.dir
    simp only [NudgeSendC] at hS ⊢
    generalize st.nodes[dest]!.get! = n at hS ⊢
    generalize
        (stepHandle crypto codec st (.local_ dest ctx (.timeout ltime))).2 =
        H at hS ⊢
    subst hS
    refine ⟨fun tx ⟨htx, hk, hk0⟩ => ?_, fun d num hc => ?_⟩
    · by_cases hI : Idle n ctx
      · rw [ite_eq_left hI] at htx; simp at htx
      rw [ite_eq_right hI] at htx
      rcases tr_timeout_split codec _ _ n ctx ltime tx
          htx with ⟨-, hr⟩ | ⟨-, -, hf⟩ | ⟨hdue, hlow, hN⟩
      · exact (tr_no_stab ((kinds_retx codec _ n _ h1).1 tx hr) ⟨hk, hk0⟩).elim
      · simp only [fetchTxs, allTxs, Dafny.Set.mem_ofFn] at hf
        obtain ⟨_, _, rfl⟩ := hf
        exact (tr_no_stab (kinds_msg codec (.fetch n.params.id (ctx.base)) h1)
          ⟨hk, hk0⟩).elim
      · obtain ⟨recs, hrec, hck, d, hd, rfl⟩ := (nudgeTxs_mem codec _ n _ _ tx).1 hN
        exact ⟨rfl, ⟨ltime, rfl, hdue⟩, hI, hlow, trivial, recs, hrec, hck, hd⟩
    · obtain ⟨⟨t, ht, hdue⟩, hI, hlow, rfl, recs, hrec, hck, hd⟩ := hc
      cases ht
      rw [ite_eq_right hI, timeoutTxs]
      simp only [Finset.mem_union]
      left; right
      rw [ite_eq_left ⟨hdue, hlow⟩]
      exact (nudgeTxs_mem codec _ n _ _ _).2 ⟨recs, hrec, hck, d, hd, rfl⟩
  | _ => trivial

private theorem tr_castAt
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (n : LogManagerImplementation.Node)
    (dest : Nat) (hinv : NodeInvar st n dest) (ctx : LogManagerAPI.Context) :
    stepLedger n ctx = (ExecutionLedger.step ctx.wellformed
      (interpretParams st.nodes).issuers
      (interpretParams st.nodes).period (interpretNodeHelper crypto codec n).ledger
        (ctx.record)
      (ctx.run)).1 ∧ n.params.period = (interpretParams st.nodes).period ∧
      n.params.size = st.nodes.length ∧
      n.params.issuers = (interpretParams st.nodes).issuers := by
  refine ⟨?_, hinv.period, hinv.size, hinv.issuers⟩
  simp only [stepLedger, hinv.issuers,
    hinv.period]
  rfl

theorem sendsVote_is {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : (match tr with | .local_ _ _ _ => True | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr) :
    (aTrans crypto addr codec cparams st tr).base = tr ∧
    match tr with
    | .local_ dest _ _ =>
      (dest < (aState crypto codec cparams st).nodes.length ∧
        (aState crypto codec cparams st).nodes[dest]!.isSome = true) ∧
      (∀ k : NodeID × NodeID × SeqNum,
        AbstractLogManager.SendsVote (aState crypto codec cparams st)
          (aTrans crypto addr codec cparams st tr) k ↔
        (k.1 = dest ∧ CkSendC st tr k.2.2))
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.1.elim
  obtain ⟨hd, hs, hle⟩ := h3.2
  have hinv := mc_nodeInvarAt h2 dest hd hs
  have hb := mc_aTrans_base (addr := addr) crypto codec cparams st dest ctx l
  have hA := a_nodeAt (crypto := crypto) codec cparams st dest
  refine ⟨hb, ?_⟩
  simp only
  refine ⟨⟨by rw [hA.1]; exact hd, by rw [hA.2.1 hd]; exact hs⟩, ?_⟩
  intro k
  have hn := hA.2.2 ⟨hd, hs⟩
  have hpar : (aState crypto codec cparams st).extra.params =
      interpretParams st.nodes := rfl
  have htime : (aState crypto codec cparams st).time = st.sched.time := rfl
  simp only [AbstractLogManager.SendsVote, hb, hn, CkSendC, hpar]
  have hidle := tr_idle_iff (crypto := crypto) codec st.nodes[dest]!.get! ctx
  have hC := tr_castAt (crypto := crypto) codec st _ dest hinv ctx
  generalize st.nodes[dest]!.get! = n at hinv hidle hC ⊢
  cases l with
  | timeout ltime =>
    simp only [AbstractLogManager.castAt, AbstractLogManager.TicksDue,
        hb, htime]
    simp only at hle
    have e3 : (interpretNodeHelper crypto codec n).snaps = n.snaps := rfl
    have e4 : (interpretNodeHelper crypto codec n).ledger = n.ledger := rfl
    have hI' : AbstractLogManager.Ticks (interpretNodeHelper crypto codec n) ctx ↔
        ¬ Idle n ctx := by rw [hidle]; tauto
    have hdu := tr_dueAt_iff (crypto := crypto) codec hinv ltime
    simp only [e3, e4, hI', Option.isSome_none, Bool.false_eq_true, false_and,
        false_or, hle, true_and]
    tauto
  | _ =>
    simp only [AbstractLogManager.castAt, AbstractLogManager.TicksDue, hb,
      castOf, ← hC.1, hC.2.1, hC.2.2.2]
    have e4 : (interpretNodeHelper crypto codec n).ledger = n.ledger := rfl
    simp only [e4, false_and, or_false]

private theorem tr_voterAsked_is {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message) (priv : Private)
    (params : AbstractLogManager.Parameters) (size : Nat)
    (n : LogManagerImplementation.Node) (id : NodeID)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (m : Runtime.Message) (sigs : List Signature)
    (hev : rt.evt = .message m sigs)
    (hsz : n.params.size = size) (hid : n.params.id = id)
    (hw : n.params.window = params.window)
    (hv : ∀ a b c, rt.sys.verify a b c () = verifier crypto priv a b c ())
    (holder : Nat) :
    AbstractLogManager.voterAsked (privateCall crypto codec) priv params size
        (interpretNodeHelper crypto codec n) id (.message m sigs) = some holder ↔
      VoterFetchAt codec n rt ∧
        ∃ craw, codec.dec m = some (.checkpoint holder craw) := by
  simp only [AbstractLogManager.voterAsked, privateCall, ckVote,
      VoterFetchAt, hev]
  have e4 : (interpretNodeHelper crypto codec n).ledger = n.ledger := rfl
  rw [e4]
  rcases hd : codec.dec m with _ | mm
  · simp
  cases mm with
  | checkpoint voter craw =>
    simp only
    by_cases hl : sigs.length = 1
    · rw [ite_eq_left hl]
      rcases hr : codec.dec craw with _ | r
      · simp
      cases r with
      | rawCheckpoint cnum state =>
        simp only
        rw [← verifier, ← hv]
        by_cases hver : rt.sys.verify voter craw sigs[0]! () = true
        · rw [ite_eq_left hver]
          have hV := (votes_at (crypto := crypto) codec n cnum).2
          simp only [Option.isSome_some, Option.get!_some, true_and, ← hV,
            Dafny.Map.mem_keys,
            hsz, hid, hw, hl, hver, and_true, Option.some.injEq, true_and]
          constructor
          · intro h
            split_ifs at h with hc
            · cases h; exact ⟨hc, craw, rfl⟩
          · rintro ⟨hc, craw', he⟩
            cases he
            rw [ite_eq_left hc]
        · rw [ite_eq_right hver]
          refine ⟨fun h => by simp at h, fun ⟨hh, _⟩ => ?_⟩
          exact (hver hh.2.2.2.2.2).elim
      | _ => simp
    · rw [ite_eq_right hl]; simp [hl]
  | _ => simp

theorem sendsFetch_is {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : (match tr with | .local_ _ _ _ => True | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr) :
    (aTrans crypto addr codec cparams st tr).base = tr ∧
    match tr with
    | .local_ dest _ _ =>
      (dest < (aState crypto codec cparams st).nodes.length ∧
        (aState crypto codec cparams st).nodes[dest]!.isSome = true) ∧
      (∀ k : NodeID × NodeID × SeqNum, k.2.1 < st.nodes.length →
          (AbstractLogManager.SendsFetch (privateCall crypto codec) crypto
            (aState crypto codec cparams st) (aTrans crypto addr codec cparams st tr) k ↔
          (k.1 = dest ∧ FetchSendC crypto codec st tr k.2.1 k.2.2)))
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.1.elim
  obtain ⟨hd, hs, hle⟩ := h3.2
  have hinv := mc_nodeInvarAt h2 dest hd hs
  have hb := mc_aTrans_base (addr := addr) crypto codec cparams st dest ctx l
  have hA := a_nodeAt (crypto := crypto) codec cparams st dest
  refine ⟨hb, ?_⟩
  simp only
  refine ⟨⟨by rw [hA.1]; exact hd, by rw [hA.2.1 hd]; exact hs⟩, ?_⟩
  intro k hk
  have hn := hA.2.2 ⟨hd, hs⟩
  have hpar : (aState crypto codec cparams st).extra.params =
      interpretParams st.nodes := rfl
  have hpriv : (aState crypto codec cparams st).extra.priv =
      Private.mk st.nodes st.sched.signed := rfl
  have htime : (aState crypto codec cparams st).time = st.sched.time := rfl
  simp only [AbstractLogManager.SendsFetch, hb, hn, FetchSendC, hpar, hpriv,
      mc_a_nodes_length]
  have hidle := tr_idle_iff (crypto := crypto) codec st.nodes[dest]!.get! ctx
  have hVA := fun m sigs hev => tr_voterAsked_is crypto codec
    (Private.mk st.nodes st.sched.signed)
    (interpretParams st.nodes) st.nodes.length st.nodes[dest]!.get! dest
    (stepInput crypto st (.local_ dest ctx l)) m sigs hev hinv.size hinv.id
    hinv.window (fun _ _ _ => rfl) k.2.1
  generalize st.nodes[dest]!.get! = n at hinv hidle hVA ⊢
  cases l with
  | timeout ltime =>
    simp only [AbstractLogManager.TicksDue, AbstractLogManager.voterAsked,
      hb, htime, EnumeratedNetwork.transitionEvent]
    simp only at hle
    have hI' : AbstractLogManager.Ticks (interpretNodeHelper crypto codec n) ctx ↔
        ¬ Idle n ctx := by rw [hidle]; tauto
    have hdu := tr_dueAt_iff (crypto := crypto) codec hinv ltime
    simp only [hI', hle, true_and, reduceCtorEq, or_false, hk, and_true, hpar,
      ← hdu]
    simp only [and_assoc]
  | interrupt =>
    simp only [AbstractLogManager.TicksDue, AbstractLogManager.voterAsked, hb,
      EnumeratedNetwork.transitionEvent, stepInput, VoterFetchAt]
    simp
  | message c src m p =>
    have hV := hVA m (EnumeratedNetwork.signMessages crypto p src) rfl
    simp only [AbstractLogManager.TicksDue, hb, EnumeratedNetwork.transitionEvent, hV]
    simp only [stepInput, EnumeratedNetwork.transitionEvent]
    simp only [false_and, false_or]
    constructor
    · rintro ⟨h1, h2, h3, craw, h4⟩
      refine ⟨h1, h2, h3, ?_⟩
      rw [h4]
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, ?_⟩
      revert h4
      rcases hdc : codec.dec m with _ | mm
      · simp
      · cases mm with
        | checkpoint v cr => rintro rfl; exact ⟨cr, rfl⟩
        | _ => simp

private theorem tr_dite_get {K V : Type} [DecidableEq K] [Inhabited V]
    (m : Dafny.Map K V) (k : K) (x : Option V) :
    (if h : k ∈ m then some (m.get k h) else x) =
      (if k ∈ m then some (m.get! k) else x) := by
  by_cases h : k ∈ m
  · simp only [h, ↓reduceDIte, ↓reduceIte, Dafny.Map.get!,
      Dafny.Map.get_eq_get? m k h, Option.get!_some]
  · simp only [h, ↓reduceDIte, ↓reduceIte]

theorem sends_dec_is {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : (match tr with | .local_ _ _ _ => True | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr) :
    (aTrans crypto addr codec cparams st tr).base = tr ∧
    match tr with
    | .local_ dest _ _ =>
      (dest < (aState crypto codec cparams st).nodes.length ∧
        (aState crypto codec cparams st).nodes[dest]!.isSome = true) ∧
      (∀ k : NodeID × SeqNum × Nat × ValueCertificate,
        AbstractLogManager.SendsDecision (privateCall crypto codec) crypto
          (aState crypto codec cparams st) (aTrans crypto addr codec cparams st tr) k ↔
        DecSendC crypto codec st tr k.1 k.2.1 k.2.2.1 k.2.2.2)
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.1.elim
  obtain ⟨hd, hs, hle⟩ := h3.2
  have hinv := mc_nodeInvarAt h2 dest hd hs
  have hb := mc_aTrans_base (addr := addr) crypto codec cparams st dest ctx l
  have hA := a_nodeAt (crypto := crypto) codec cparams st dest
  refine ⟨hb, ?_⟩
  simp only
  refine ⟨⟨by rw [hA.1]; exact hd, by rw [hA.2.1 hd]; exact hs⟩, ?_⟩
  intro k
  have hn := hA.2.2 ⟨hd, hs⟩
  have hnet :=
    (procedures_netSys crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
    (stepTime st dest) (fun _ _ _ => { force := fun _ => true })).1
  simp only [AbstractLogManager.SendsDecision, hb, hn, DecSendC,
      mc_a_nodes_length]
  cases l with
  | timeout ltime => simp [EnumeratedNetwork.transitionEvent]
  | interrupt => simp [EnumeratedNetwork.transitionEvent]
  | message c src m p =>
    have hM := preM_fetched codec st.nodes[dest]!.get!
      (stepInput crypto st (.local_ dest ctx (.message c src m p)))
      (by simp [stepInput, EnumeratedNetwork.transitionEvent]) hnet
    have hSt := (interp_store (crypto := crypto) codec st.nodes[dest]!.get! (ctx.fetched)).1
    simp only [AbstractLogManager.answeredDecision, hb, hn,
      EnumeratedNetwork.transitionEvent, privateCall, tr_dite_get]
    generalize hrt :
        stepInput crypto st (.local_ dest ctx (.message c src m p)) = rt at hM ⊢
    have hev : rt.evt = .message m (EnumeratedNetwork.signMessages crypto p src) := by
      rw [← hrt]; rfl
    have hctx : rt.ctx = ctx := by rw [← hrt]; rfl
    rw [hev]
    rw [hctx] at hM
    generalize st.nodes[dest]!.get! = n at hinv hM hSt ⊢
    have hF : (AbstractLogManager.store (interpretNodeHelper crypto codec n)
        (ctx.fetched)).fetched = (preM codec n rt).fetched := by
      rw [hM.1, ← hSt]; rfl
    have e4 : (interpretNodeHelper crypto codec n).ledger = n.ledger := rfl
    rw [hF, e4, ← hinv.size]
    simp only [AbstractLogManager.fetchOf, true_and]
    rcases hdc : codec.dec m with _ | mm
    · simp
    · cases mm with
      | fetch a b =>
        simp only [Option.some.injEq, Prod.mk.injEq, answerOf]
        constructor
        · rintro ⟨⟨rfl, rfl⟩, h⟩; exact ⟨rfl, rfl, h⟩
        · rintro ⟨rfl, rfl, h⟩; exact ⟨⟨rfl, rfl⟩, h⟩
      | _ => simp

private theorem tr_staleAsker_is {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message) (priv : Private)
    (node : LogManagerImplementation.Node) (id : NodeID)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (h1 : node.params.size = priv.nodes.length ∧ node.params.id = id)
    (h2 : ∀ a b c, rt.sys.verify a b c () = verifier crypto priv a b c ()) :
    AbstractLogManager.staleAsker (privateCall crypto codec) priv
      priv.nodes.length (interpretNodeHelper crypto codec node) id rt.evt =
        staleAskerC codec node rt := by
  have e4 : (interpretNodeHelper crypto codec node).ledger = node.ledger := rfl
  rcases hev : rt.evt with _ | _ | ⟨m, sigs⟩
  · simp only [AbstractLogManager.staleAsker, staleAskerC, hev]
  · simp only [AbstractLogManager.staleAsker, staleAskerC, hev]
  simp only [AbstractLogManager.staleAsker, privateCall, e4]
  rcases tr_dec_cases (codec.dec m) with ⟨a, k, hdc⟩ | ⟨v, cr, hdc⟩ | ⟨hf, hc⟩
  · rw [tr_staleAsker_fetch codec node rt m sigs hev a k hdc]
    simp only [AbstractLogManager.fetchOf, hdc, ckVote, Option.isSome_some,
      Option.get!_some,
      true_and, Option.isSome_none, Bool.false_eq_true, false_and,
        ↓reduceIte, h1.1]
  · rw [tr_staleAsker_ck codec node rt m sigs hev v cr hdc]
    simp only [AbstractLogManager.fetchOf, hdc, ckVote, Option.isSome_none,
      Bool.false_eq_true, false_and, ↓reduceIte]
    simp only [StaleVoteCore, hev, hdc]
    by_cases hl : sigs.length = 1
    · rw [ite_eq_left hl]
      rcases hr : codec.dec cr with _ | r
      · simp [hl]
      cases r with
      | rawCheckpoint cnum state =>
        simp only
        rw [← verifier, ← h2]
        by_cases hver : rt.sys.verify v cr sigs[0]! () = true
        · rw [ite_eq_left hver]
          simp only [Option.isSome_some, Option.get!_some, true_and, hl,
            hver, h1.1, h1.2, and_true]
          simp only [gt_iff_lt, Nat.pos_iff_ne_zero]
        · rw [ite_eq_right hver]
          simp only [Option.isSome_none, Bool.false_eq_true,
              false_and, ↓reduceIte]
          split_ifs with hh
          · exact absurd hh.2.2.2.2.2.2 hver
          · rfl
      | _ => simp [hl]
    · rw [ite_eq_right hl]
      simp [hl]
  · rw [tr_staleAsker_other codec node rt m sigs hev hf hc]
    rcases hd : codec.dec m with _ | mm
    · simp [AbstractLogManager.fetchOf, ckVote, hd]
    · cases mm with
      | fetch a k => exact (hf a k hd).elim
      | checkpoint v cr => exact (hc v cr hd).elim
      | _ => simp [AbstractLogManager.fetchOf, ckVote, hd]

private theorem tr_clockAt
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (id : Nat) (h : HonestAt st.nodes id) :
    AbstractLogManager.clockAt (aState crypto codec cparams st) id =
      stepTime st id := by
  have hc : (aState crypto codec cparams st).extra.clocks = clocksOf st := rfl
  unfold AbstractLogManager.clockAt stepTime
  rw [hc]
  by_cases hm : id ∈ st.sched.donet
  · have hm' : id ∈ clocksOf st := by simp [clocksOf, hm, h]
    simp only [hm', ↓reduceDIte, ite_eq_left hm, Dafny.Map.get_eq_get!]
    simp [Dafny.Map.get!, clocksOf, Dafny.Map.get?_filter, h]
  · have hm' : id ∉ clocksOf st := by simp [clocksOf, hm]
    simp only [hm', ↓reduceDIte, ite_eq_right hm]

private theorem tr_max (a b : Nat) (h : b ≤ a) :
    (if a > b then a else b) = a := by
  split <;> omega

private theorem tr_le_ite (s t : Nat) : s ≤ (if s < t then t else s) := by
  split <;> omega

private theorem tr_max_clamp (a b c : Nat) (hab : b ≤ a) (hac : a ≤ c) :
    (if (if a > b then a else b) > c then c else (if a > b then a else b)) =
      a := by
  rw [tr_max a b hab]; split <;> omega

theorem tr_stepNow {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State)
    (h : InvarHelper crypto addr codec cparams st) (dest : Nat)
    (hd : dest < st.nodes.length) (hs : st.nodes[dest]!.isSome = true)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) (hclk : rt.sys.clock () = stepTime st dest) :
    AbstractLogManager.stepNow (aState crypto codec cparams st) dest
        st.nodes[dest]!.get!.time = now st.nodes[dest]!.get! rt := by
  have hTle : stepTime st dest ≤ st.sched.time := by
    unfold stepTime; split
    · exact h.net.1 dest (by assumption)
    · exact Nat.zero_le _
  have hnt := (mc_nodeInvarAt h dest hd hs).time
  have htime : (aState crypto codec cparams st).time = st.sched.time := rfl
  simp only [AbstractLogManager.stepNow, tr_clockAt codec cparams st dest
      ⟨hd, hs⟩, htime, now, hclk]
  split_ifs <;> (unfold Time at *; omega)

theorem sends_stab_is {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : (match tr with | .local_ _ _ _ => True | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr) :
    (aTrans crypto addr codec cparams st tr).base = tr ∧
    match tr with
    | .local_ dest _ _ =>
      (dest < (aState crypto codec cparams st).nodes.length ∧
        (aState crypto codec cparams st).nodes[dest]!.isSome = true) ∧
      (∀ k : NodeID × SeqNum,
        AbstractLogManager.SendsStableAns (privateCall crypto codec) crypto
          (aState crypto codec cparams st) (aTrans crypto addr codec cparams st tr) k ↔
        StabSendC crypto codec st tr k.1 k.2)
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.1.elim
  obtain ⟨hd, hs, hle⟩ := h3.2
  have hinv := mc_nodeInvarAt h2 dest hd hs
  have hb := mc_aTrans_base (addr := addr) crypto codec cparams st dest ctx l
  have hA := a_nodeAt (crypto := crypto) codec cparams st dest
  refine ⟨hb, ?_⟩
  simp only
  refine ⟨⟨by rw [hA.1]; exact hd, by rw [hA.2.1 hd]; exact hs⟩, ?_⟩
  intro k
  have hn := hA.2.2 ⟨hd, hs⟩
  have hpar : (aState crypto codec cparams st).extra.params =
      interpretParams st.nodes := rfl
  have hpriv : (aState crypto codec cparams st).extra.priv =
      Private.mk st.nodes st.sched.signed := rfl
  have hNow := tr_stepNow crypto (addr := addr) codec cparams st h2 dest hd hs
    (stepInput crypto st (.local_ dest ctx l)) rfl
  have hSA :=
    tr_staleAsker_is crypto codec (Private.mk st.nodes st.sched.signed)
    st.nodes[dest]!.get!
    dest (stepInput crypto st (.local_ dest ctx l)) ⟨hinv.size, hinv.id⟩
      (fun _ _ _ => rfl)
  have e6 : (interpretNodeHelper crypto codec st.nodes[dest]!.get!).time =
    st.nodes[dest]!.get!.time := rfl
  simp only [AbstractLogManager.SendsStableAns, hb, hn, StabSendC, hpar, hpriv,
    mc_a_nodes_length, e6, hNow]
  have e4 : (interpretNodeHelper crypto codec st.nodes[dest]!.get!).ledger =
    st.nodes[dest]!.get!.ledger := rfl
  have e5 : (interpretNodeHelper crypto codec st.nodes[dest]!.get!).answered =
    st.nodes[dest]!.get!.answered := rfl
  have hdur : (interpretParams st.nodes).duration =
      st.nodes[dest]!.get!.params.duration := hinv.duration.symm
  generalize st.nodes[dest]!.get! = n at hSA e4 e5 hdur ⊢
  have hMay : ∀ d t, AbstractLogManager.MayAnswer (interpretNodeHelper crypto codec n)
      (interpretParams st.nodes) d t ↔
      LogManagerImplementation.mayAnswer n d t = true := by
    intro d t
    simp only [AbstractLogManager.MayAnswer,
      LogManagerImplementation.mayAnswer, e4, e5, hdur,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Dafny.Map.contains]
    rw [Dafny.Map.mem_iff_get?_isSome]
    simp only [or_assoc, Bool.not_eq_true]
  cases l with
  | timeout ltime =>
    simp [AbstractLogManager.staleAsker, EnumeratedNetwork.transitionEvent]
  | interrupt => simp [AbstractLogManager.staleAsker, EnumeratedNetwork.transitionEvent]
  | message c src m p =>
    have hev :
      (stepInput crypto st (.local_ dest ctx (.message c src m p))).evt =
      EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx (.message c src m p)) :=
        rfl
    rw [← hev, hSA, hMay, e4]
    simp only [true_and]
    tauto

private theorem tr_answerStable {Env LazySig : Type}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (x : LogManagerImplementation.Node)
    (sys : NodeRuntime.Procedures Env LazySig)
    (env : Env) (d : NodeID) (full : Bool) (now : Time) :
    (LogManagerImplementation.answerStable codec x sys env d full now).1.answered =
      (if LogManagerImplementation.mayAnswer x d now = true then
        x.answered.insert d (x.ledger.low, now) else x.answered) := by
  unfold LogManagerImplementation.answerStable
  split <;> rfl

private theorem tr_stale_vote_answered
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (x : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) (env : TxBuf) (now : Time) :
    (LogManagerImplementation.answerStaleVote codec x rt env now).1.answered =
      (match rt.evt with
        | .message m _ =>
          match codec.dec m with
          | some (.checkpoint v _) =>
            if StaleVoteCore codec x rt ∧
                LogManagerImplementation.mayAnswer x v now = true then
              x.answered.insert v (x.ledger.low, now) else x.answered
          | _ => x.answered
        | _ => x.answered) := by
  rcases hev : rt.evt with _ | _ | ⟨m, sigs⟩
  · unfold LogManagerImplementation.answerStaleVote; rw [hev]
  · unfold LogManagerImplementation.answerStaleVote; rw [hev]
  simp only
  rcases hd : codec.dec m with _ | mm
  · unfold LogManagerImplementation.answerStaleVote; rw [hev]; simp
        only [hd]; split <;> rfl
  cases mm with
  | checkpoint v cr =>
    simp only
    have hcore : StaleVoteCore codec x rt ↔ sigs.length = 1 ∧ x.ledger.low ≠ 0 ∧
        v < x.params.size ∧ v ≠ x.params.id ∧
        (∃ cnum state, codec.dec cr = some (.rawCheckpoint cnum state) ∧
          0 < cnum ∧
          cnum ≤ x.ledger.low ∧ rt.sys.verify v cr sigs[0]! () = true) := by
      unfold StaleVoteCore; rw [hev]; simp only [hd]
      rcases hr : codec.dec cr with _ | r
      · simp
      · cases r <;> simp
    unfold LogManagerImplementation.answerStaleVote; rw [hev]
    simp only [hd]
    by_cases hl : (sigs.length ≠ 1 || x.ledger.low == 0) = true
    · rw [ite_eq_left hl, ite_eq_right]
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
      rw [hcore]
      rintro ⟨⟨h1, h2, _⟩, _⟩
      rcases hl with hl | hl
      · exact hl h1
      · exact h2 hl
    rw [ite_eq_right hl]
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_not]
        at hl
    by_cases hc : (decide (v ≥ x.params.size) || v == x.params.id ||
        !LogManagerImplementation.mayAnswer x v now) = true
    · rw [ite_eq_left hc, ite_eq_right]
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
          Bool.not_eq_true'] at hc
      rw [hcore]
      rintro ⟨⟨_, _, h3, h4, _⟩, h5⟩
      rcases hc with (hc | hc) | hc
      · exact absurd h3 (Nat.not_lt.2 hc)
      · exact h4 hc
      · rw [hc] at h5; cases h5
    rw [ite_eq_right hc]
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
    rcases hr : codec.dec cr with _ | r
    · simp only
      refine (ite_eq_right ?_).symm
      rw [hcore]
      rintro ⟨⟨_, _, _, _, cnum, state, hh, _⟩, _⟩
      rw [hr] at hh; cases hh
    cases r with
    | rawCheckpoint cnum state =>
      simp only
      by_cases hv : (decide (0 < cnum) && decide (cnum ≤ x.ledger.low) &&
          rt.sys.verify v cr sigs[0]! ()) = true
      · rw [ite_eq_left hv, tr_answerStable]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
        rw [ite_eq_left hc.2, ite_eq_left (by
          rw [hcore]
          exact ⟨⟨hl.1, hl.2, Nat.lt_of_not_le hc.1.1, hc.1.2, cnum, state, hr,
            hv.1.1, hv.1.2, hv.2⟩, hc.2⟩)]
      · rw [ite_eq_right hv, ite_eq_right]
        rw [hcore]
        rintro ⟨⟨_, _, _, _, cnum', state', hh, h5, h6, h7⟩, _⟩
        rw [hr] at hh; cases hh
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hv
        exact hv ⟨h5, h6⟩ h7
    | _ =>
      simp only
      refine (ite_eq_right ?_).symm
      rw [hcore]
      rintro ⟨⟨_, _, _, _, cnum, state, hh, _⟩, _⟩
      rw [hr] at hh; cases hh
  | _ => unfold LogManagerImplementation.answerStaleVote; rw [hev]; simp
          only [hd]; split <;> rfl

private theorem tr_answer_fetch_answered
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (x : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (now : Time) (m : Runtime.Message) (sigs : List Signature)
    (hev : rt.evt = .message m sigs) (a : NodeID)
    (k : SeqNum) (hdc : codec.dec m = some (.fetch a k)) :
    (LogManagerImplementation.answer codec x rt now).1.answered =
      (if a < x.params.size ∧ k < x.ledger.low then
        (if LogManagerImplementation.mayAnswer x a now = true then
          x.answered.insert a (x.ledger.low, now) else x.answered)
      else x.answered) := by
  unfold LogManagerImplementation.answer
  rw [hev]
  simp only [hdc]
  by_cases hc : a < x.params.size ∧ k < x.ledger.low
  · rw [ite_eq_left hc, ite_eq_left (by simp [hc.1, hc.2]), tr_answerStable]
  · rw [ite_eq_right hc, ite_eq_right (by simpa using hc)]
    split_ifs <;> rfl

private theorem tr_preK_not_msg
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (hev : rt.evt = .interrupt) : preK codec node rt = preM codec node rt := by
  unfold preK LogManagerImplementation.answer
  split
  · rename_i he; rw [hev] at he; cases he
  · rfl

theorem step_answered_is (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (h1 : match rt.evt with | .timeout _ => False | _ => True)
    {ρ : NodeID → Option NodeID} (h2 : NetSys ρ rt.sys) :
    let now := LogManagerRemoveNetwork.now node rt
    let a := staleAskerC codec node rt
    (pre4 codec node rt).answered =
      (if a.isSome = true ∧ LogManagerImplementation.mayAnswer node a.get!
          now = true then
        node.answered.insert a.get! (node.ledger.low, now)
      else node.answered) := by
  intro now a
  have hKp := trKeeps_preM codec node rt
  unfold pre4
  rw [tr_stale_vote_answered]
  rcases hev : rt.evt with _ | t | ⟨m, sigs⟩
  · have ha : a = none := by simp only [a, staleAskerC, hev]
    simp only [ha, Option.isSome_none, Bool.false_eq_true,
        false_and, ↓reduceIte]
    rw [tr_preK_not_msg codec node rt hev, hKp.2.2.2]
  · rw [hev] at h1; exact h1.elim
  simp only
  rcases tr_dec_cases (codec.dec m) with ⟨a', k, hdc⟩ | ⟨v, cr, hdc⟩ | ⟨hf, hc⟩
  · simp only [hdc]
    have ha : a = if a' < node.params.size ∧ k < node.ledger.low then some a' else none :=
      tr_staleAsker_fetch codec node rt m sigs hev a' k hdc
    unfold preK
    rw [tr_answer_fetch_answered codec _ rt now m sigs hev a' k hdc, ha, hKp.1,
      hKp.2.1, hKp.2.2.2, tr_mayAnswer_keeps hKp]
    by_cases hc : a' < node.params.size ∧ k < node.ledger.low
    · rw [ite_eq_left hc, ite_eq_left hc]
      simp only [Option.isSome_some, Option.get!_some, true_and]
    · rw [ite_eq_right hc, ite_eq_right hc]
      simp
  · simp only [hdc]
    have ha : a = if StaleVoteCore codec node rt then some v else none :=
      tr_staleAsker_ck codec node rt m sigs hev v cr hdc
    have hpk := tr_preK_not_fetch codec node rt m sigs hev
        (fun a k => by rw [hdc]; simp)
    rw [hpk, ha, tr_staleVoteCore_keeps codec hKp, tr_mayAnswer_keeps hKp,
        hKp.1, hKp.2.2.2]
    by_cases hc : StaleVoteCore codec node rt
    · rw [ite_eq_left hc]
      simp only [Option.isSome_some, Option.get!_some, true_and, hc]
      rfl
    · rw [ite_eq_right hc]
      simp [hc]
  · have hpk := tr_preK_not_fetch codec node rt m sigs hev hf
    have ha : a = none := tr_staleAsker_other codec node rt m sigs hev hf hc
    rw [ha]
    simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte]
    rcases hd : codec.dec m with _ | mm
    · rw [hpk, hKp.2.2.2]
    · cases mm with
      | checkpoint v cr => exact (hc v cr hd).elim
      | _ => rw [hpk, hKp.2.2.2]

theorem abs_tail_answered {Nonce : Type}
    (pcall : AbstractLogManager.PrivateCall Private)
    (priv : Private) (params : AbstractLogManager.Parameters) (size : NodeID)
    (before : ExecutionLedger.Ledger) (node : AbstractLogManager.Node)
    (atr : AbstractLogManager.Transition Private Nonce) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message))
    (A : Dafny.Map NodeID (SeqNum × Time)) (w : Bool) :
    AbstractLogManager.stabilize pcall priv
        (AbstractLogManager.snapshot params size before
            { node with answered := A, awake := w } atr) stable =
      { AbstractLogManager.stabilize pcall priv
          (AbstractLogManager.snapshot params size before node atr)
            stable with answered := A, awake := w } := by
  have hS : AbstractLogManager.snapshot params size before
      { node with answered := A, awake := w } atr =
      { AbstractLogManager.snapshot params size before node
          atr with answered := A, awake := w } := by
    unfold AbstractLogManager.snapshot
    split
    · dsimp only; split_ifs <;> rfl
    · rfl
  rw [hS]
  generalize AbstractLogManager.snapshot params size before node atr = sn
  unfold AbstractLogManager.stabilize
  split
  · dsimp only; split_ifs <;> rfl
  · rfl

theorem abs_store_awake (x : AbstractLogManager.Node) (w : Bool)
    (f : Option (SeqNum × Nat × ValueCertificate)) :
    AbstractLogManager.store { x with awake := w } f =
      { AbstractLogManager.store x f with awake := w } := by
  unfold AbstractLogManager.store
  split
  · dsimp only; split_ifs <;> rfl
  · rfl

theorem abs_keep_awake {Nonce : Type}
    (pcall : AbstractLogManager.PrivateCall Private)
    (x : AbstractLogManager.Node) (w : Bool) (size : NodeID)
    (atr : AbstractLogManager.Transition Private Nonce) (evt : Event) :
    AbstractLogManager.keepAnswer pcall { x with awake := w } size atr evt =
      { AbstractLogManager.keepAnswer pcall x size atr evt with awake := w } := by
  unfold AbstractLogManager.keepAnswer
  split
  · dsimp only
    split
    · split_ifs <;> rfl
    · rfl
  · rfl

theorem abs_count_awake (pcall : AbstractLogManager.PrivateCall Private)
    (priv : Private) (params : AbstractLogManager.Parameters) (size : NodeID)
    (x : AbstractLogManager.Node) (w : Bool) (evt : Event) :
    AbstractLogManager.count pcall priv params size { x with awake := w } evt =
      { AbstractLogManager.count pcall priv params size x evt with
          awake := w } := by
  have hv : AbstractLogManager.countedVote pcall priv params size
      { x with awake := w } evt =
      AbstractLogManager.countedVote pcall priv params size x evt := rfl
  unfold AbstractLogManager.count
  rw [hv]
  rcases AbstractLogManager.countedVote pcall priv params size x evt with
    _ | vv <;> rfl

theorem count_interrupt (codec : Codec.Bytes LogManagerImplementation.Message)
    (x : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (h : rt.evt = .interrupt) : LogManagerImplementation.count codec x rt = x := by
  unfold LogManagerImplementation.count LogManagerImplementation.countedVote
  rw [h]

private noncomputable def trA3 {Nonce : Type}
    (pcall : AbstractLogManager.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : AbstractLogManager.State Private)
    (tr : AbstractLogManager.Transition Private Nonce)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (node0 : AbstractLogManager.Node) : AbstractLogManager.Node :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match l with
  | .interrupt => node0
  | _ =>
    AbstractLogManager.count pcall st.extra.priv st.extra.params
      st.nodes.length
      (AbstractLogManager.keepAnswer pcall node0 st.nodes.length tr evt)
      evt

private def trA5 {Private : Type} (st : AbstractLogManager.State Private)
    (ctx : LogManagerAPI.Context) (before : ExecutionLedger.Ledger)
    (a4 : AbstractLogManager.Node) : AbstractLogManager.Node :=
  let ledger :=
    (ExecutionLedger.step ctx.wellformed st.extra.params.issuers
      st.extra.params.period before (ctx.record) (ctx.run)).1
  { a4 with ledger := ledger }

private theorem tr_next_other_eq {Nonce : Type}
    (pcall : AbstractLogManager.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : AbstractLogManager.State Private)
    (tr : AbstractLogManager.Transition Private Nonce)
    (dest : NodeID) (ctx : LogManagerAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l) (hl : ∀ t, l ≠ .timeout t)
    (node : AbstractLogManager.Node) :
    AbstractLogManager.nextNodeLocal pcall crypto codec st tr node =
      { AbstractLogManager.stabilize pcall st.extra.priv
          (AbstractLogManager.snapshot st.extra.params
            st.extra.params.issuers node.ledger
            (trA5 st ctx node.ledger
              (trA3 pcall crypto st tr l
                (AbstractLogManager.store node (ctx.fetched))))
            tr)
          (ctx.stable) with
        answered :=
          AbstractLogManager.answered pcall st.extra.priv st.extra.params
          st.nodes.length node dest
            (EnumeratedNetwork.transitionEvent crypto tr.base)
            (AbstractLogManager.stepNow st dest node.time),
        awake := true } := by
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  cases l with
  | timeout _ => exact (hl _ rfl).elim
  | interrupt => rfl
  | message _ _ _ _ => rfl

private theorem tr_post_snap
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (n : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    {ρ : NodeID → Option NodeID} (hnet : NetSys ρ rt.sys) :
    postOf codec n rt =
      LogManagerImplementation.stabilize codec rt.sys.verify rt.sys.hash
        (LogManagerImplementation.snapshot codec (snapIn codec n rt) rt ∅
          n.ledger).1 (rt.ctx.stable) := by
  have hP4 := pre4_fields codec n rt
  simp only at hP4
  have hpar : (snapIn codec n rt).params = n.params := hP4.1
  have hled : (snapIn codec n rt).ledger = stepLedger n rt.ctx := rfl
  have hSO : snapOut codec n rt =
      (LogManagerImplementation.snapshot codec (snapIn codec n rt) rt ∅
          n.ledger).1 := by
    rw [(snapshot_spec codec (snapIn codec n rt) rt ∅ n.ledger hnet).1]
    simp only [snapOut, castOf, hpar, hled]
    split_ifs <;> simp_all
  rw [← hSO]
  rfl

private theorem tr_snapOut_sdigsOk {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (n : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    {ρ : NodeID → Option NodeID} (hnet : NetSys ρ rt.sys)
    (hh : rt.sys.hash = crypto.hash) (h : SdigsOk crypto.hash n) :
    SdigsOk crypto.hash (LogManagerImplementation.snapshot codec
      (snapIn codec n rt) rt ∅ n.ledger).1 := by
  have hP4 := pre4_fields codec n rt
  simp only at hP4
  have hpar : (snapIn codec n rt).params = n.params := hP4.1
  have hled : (snapIn codec n rt).ledger = stepLedger n rt.ctx := rfl
  have hSO : snapOut codec n rt =
      (LogManagerImplementation.snapshot codec (snapIn codec n rt) rt ∅
          n.ledger).1 := by
    rw [(snapshot_spec codec (snapIn codec n rt) rt ∅ n.ledger hnet).1]
    simp only [snapOut, castOf, hpar, hled]
    split_ifs <;> simp_all
  rw [← hSO]
  have hin : SdigsOk crypto.hash (snapIn codec n rt) :=
    sdigsOk_of_eq (pre4_sdigs codec n rt) hP4.2.2.1 h
  unfold snapOut
  dsimp only
  split
  · exact sdigsOk_insert (snapIn codec n rt) _ _ hh rfl rfl hin
  · exact hin

private theorem tr_mayAnswer_iff
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (n : LogManagerImplementation.Node)
    (params : AbstractLogManager.Parameters)
    (hdur : params.duration = n.params.duration) (d : NodeID) (t : Time) :
    AbstractLogManager.MayAnswer (interpretNodeHelper crypto codec n) params d t ↔
      LogManagerImplementation.mayAnswer n d t = true := by
  have e4 : (interpretNodeHelper crypto codec n).ledger = n.ledger := rfl
  have e5 : (interpretNodeHelper crypto codec n).answered = n.answered := rfl
  simp only [AbstractLogManager.MayAnswer, LogManagerImplementation.mayAnswer,
    e4, e5, hdur,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Dafny.Map.contains]
  rw [Dafny.Map.mem_iff_get?_isSome]
  simp only [or_assoc, Bool.not_eq_true]

private theorem tr_snapshot_params
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (x : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (before : ExecutionLedger.Ledger) {ρ : NodeID → Option NodeID}
    (hnet : NetSys ρ rt.sys) :
    (LogManagerImplementation.snapshot codec x rt ∅ before).1.params =
      x.params := by
  rw [(snapshot_spec codec x rt ∅ before hnet).1]
  split_ifs <;> rfl

theorem node_next_other {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (h1 : InvarHelper crypto addr codec cparams st)
    (h2 : (match tr with
      | .local_ _ _ (.timeout _) => False
      | .local_ _ _ _ => True
      | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr) :
    let ast := aState crypto codec cparams st
    let atr := aTrans crypto addr codec cparams st tr
    match tr with
    | .local_ dest _ _ =>
      interpretNodeHelper crypto codec (stepHandle crypto codec st tr).1 =
        AbstractLogManager.nextNodeLocal (privateCall crypto codec)
          crypto codec ast atr (interpretNodeHelper crypto codec st.nodes[dest]!.get!)
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨hl, hd, hs, -⟩ := h2
  simp only
  have hl' : ∀ t, l ≠ .timeout t := by intro t ht; subst ht; exact hl
  have hinv := mc_nodeInvarAt h1 dest hd hs
  have hb := mc_aTrans_base (addr := addr) crypto codec cparams st dest ctx l
  have hnet := stepInput_netSys crypto st (.local_ dest ctx l)
  have hev : match (stepInput crypto st (.local_ dest ctx l)).evt with
      | .timeout _ => False | _ => True := by
    cases l <;> simp_all [stepInput, EnumeratedNetwork.transitionEvent]
  have hO := handle_other_below codec st.nodes[dest]!.get!
    (stepInput crypto st (.local_ dest ctx l)) hev hnet hinv.size
  have hNow := tr_stepNow crypto (addr := addr) codec cparams st h1 dest hd hs
    (stepInput crypto st (.local_ dest ctx l)) rfl
  have e6 : (interpretNodeHelper crypto codec st.nodes[dest]!.get!).time =
    st.nodes[dest]!.get!.time := rfl
  simp only [stepHandle]
  rw [hO.1, tr_next_other_eq (privateCall crypto codec) crypto codec _ _ dest
    ctx l hb hl', e6, hNow]
  have hpar : (aState crypto codec cparams st).extra.params =
      interpretParams st.nodes := rfl
  have hpriv : (aState crypto codec cparams st).extra.priv =
      Private.mk st.nodes st.sched.signed := rfl
  have hlen := mc_a_nodes_length (crypto := crypto) codec cparams st
  have hevt : (stepInput crypto st (.local_ dest ctx l)).evt =
      EnumeratedNetwork.transitionEvent crypto
        (aTrans crypto addr codec cparams st (.local_ dest ctx l)).base := by
    rw [hb]; rfl
  have hctx : (stepInput crypto st (.local_ dest ctx l)).ctx = ctx := rfl
  have hver :
      ∀ a b c, (stepInput crypto st (.local_ dest ctx l)).sys.verify a b c () =
      verifier crypto (Private.mk st.nodes st.sched.signed) a b c () :=
        fun _ _ _ => rfl
  have hhash : (stepInput crypto st (.local_ dest ctx l)).sys.hash =
      crypto.hash := rfl
  generalize stepInput crypto st (.local_ dest ctx l) =
      rt at hO hevt hctx hver hev hnet hhash ⊢
  generalize aTrans crypto addr codec cparams st (.local_ dest ctx l) =
      atr at hb hevt ⊢
  have hsd : SdigsOk crypto.hash st.nodes[dest]!.get! := (h1.ck dest ⟨hd, hs⟩).2.2
  generalize st.nodes[dest]!.get! = n at hinv hO hsd ⊢
  have hP3 := pre3_facts (crypto := crypto) codec n ctx
  have hP3c : pre3 n rt.ctx = pre3 n ctx := by rw [hctx]
  have hp3 : (pre3 n ctx).params = n.params := by rw [hP3.2]
  have hIW : ∀ (y : LogManagerImplementation.Node) w, interpretNodeHelper crypto codec
      { y with awake := w } = { interpretNodeHelper crypto codec y with awake := w } :=
    fun _ _ => rfl
  have hS3 : interpretNodeHelper crypto codec (pre3 n ctx) =
      { AbstractLogManager.store (interpretNodeHelper crypto codec n) (ctx.fetched)
        with awake := true } := by
    rw [hP3.1, abs_store_awake]
  have hE3 :
      interpretNodeHelper crypto codec (keepOf codec (preM codec n rt) rt.ctx rt.evt) =
      { trA3 (privateCall crypto codec) crypto
        (aState crypto codec cparams st) atr l
        (AbstractLogManager.store (interpretNodeHelper crypto codec n)
          (ctx.fetched)) with awake := true } := by
    cases l with
    | timeout t => exact (hl' t rfl).elim
    | interrupt =>
      have hevI : rt.evt = .interrupt := by rw [hevt, hb]; rfl
      have hK : ∀ x, keepOf codec x rt.ctx rt.evt = x := by
        intro x; simp only [keepOf, hevI]
      rw [hK]
      unfold preM
      rw [count_interrupt codec _ rt hevI, hP3c, hS3]
      rfl
    | message c src m p =>
      unfold preM
      rw [keep_count, hP3c]
      have hKe := interp_keep (crypto := crypto) codec (privateCall crypto codec)
        (pre3 n ctx) st.nodes.length
        atr rt.evt (fun _ => rfl)
          ⟨by rw [hb]; trivial, by rw [hp3]; exact hinv.size⟩
      rw [hb] at hKe
      simp only at hKe
      have hKF := keep_fields codec (pre3 n ctx) ctx rt.evt
      simp only at hKF
      have hKsz : (keepOf codec (pre3 n ctx) ctx rt.evt).params = n.params := by
        rw [hKF.1]; exact hp3
      have hCo :=
        interp_count crypto codec (Private.mk st.nodes st.sched.signed)
        (interpretParams st.nodes)
          (keepOf codec (pre3 n ctx) ctx rt.evt) rt
        ⟨by rw [hKsz]; exact hinv.size, by rw [hKsz]; exact hinv.window,
          by rw [hKsz]; exact hinv.period⟩ hver
      rw [hctx, hCo.1, hKe, hS3, abs_keep_awake, abs_count_awake]
      simp only [trA3, hpar, hpriv, hlen, ← hevt]
  have hIA : ∀ (y : LogManagerImplementation.Node) X, interpretNodeHelper crypto codec
      { y with answered := X } =
        { interpretNodeHelper crypto codec y with answered := X } :=
    fun _ _ => rfl
  have hE4 : interpretNodeHelper crypto codec (pre4 codec n rt) =
      { trA3 (privateCall crypto codec) crypto
        (aState crypto codec cparams st) atr l
        (AbstractLogManager.store (interpretNodeHelper crypto codec n)
          (ctx.fetched)) with
          answered := (pre4 codec n rt).answered, awake := true } := by
    conv_lhs => rw [(pre4_keep codec n rt).1]
    rw [hIA, hE3]
  generalize hX : (pre4 codec n rt).answered = X at hE4
  have hXeq : X = AbstractLogManager.answered (privateCall crypto codec)
      (Private.mk st.nodes st.sched.signed) (interpretParams st.nodes)
        st.nodes.length
      (interpretNodeHelper crypto codec n) dest
        (EnumeratedNetwork.transitionEvent crypto atr.base) (now n rt) := by
    rw [← hX, step_answered_is codec n rt hev hnet]
    have hSA :=
      tr_staleAsker_is crypto codec (Private.mk st.nodes st.sched.signed) n dest
      rt ⟨hinv.size, hinv.id⟩ hver
    simp only at hSA
    simp only [AbstractLogManager.answered, ← hevt, hSA]
    have e4 : (interpretNodeHelper crypto codec n).ledger = n.ledger := rfl
    have e5 : (interpretNodeHelper crypto codec n).answered = n.answered := rfl
    rcases staleAskerC codec n rt with _ | av
    · simp [e5]
    · simp only [Option.isSome_some, Option.get!_some, true_and, e4, e5,
        tr_mayAnswer_iff codec n _ hinv.duration.symm]
  rw [tr_post_snap codec n rt hnet]
  have hP4 := pre4_fields codec n rt
  simp only at hP4
  generalize hA3 : trA3 (privateCall crypto codec) crypto
        (aState crypto codec cparams st) atr l
        (AbstractLogManager.store (interpretNodeHelper crypto codec n)
          (ctx.fetched)) = A3 at hE4 ⊢
  have hC := tr_castAt (crypto := crypto) codec st n dest hinv ctx
  have hsinI : interpretNodeHelper crypto codec (snapIn codec n rt) =
      { trA5 (aState crypto codec cparams st) ctx
          (interpretNodeHelper crypto codec n).ledger A3 with
          answered := X, awake := true } := by
    have hS : interpretNodeHelper crypto codec (snapIn codec n rt) =
        { interpretNodeHelper crypto codec (pre4 codec n rt) with
            ledger := stepLedger n rt.ctx } :=
      rfl
    unfold trA5
    rw [hpar, hS, hE4, hctx, hC.1]
  have hsp : (snapIn codec n rt).params = n.params := hP4.1
  rw [interp_stabilize crypto codec (Private.mk st.nodes st.sched.signed) _
    rt.sys.verify rt.sys.hash _ ?_ hver hhash
    (tr_snapOut_sdigsOk crypto codec n rt hnet hhash hsd),
    interp_snapshot codec _ rt ∅ n.ledger (interpretParams st.nodes)
      (interpretParams st.nodes).issuers atr ?_ (by rw [hb]; exact hctx.symm),
      hsinI,
    abs_tail_answered (Nonce := Nonce) (privateCall crypto codec) _
      _ _ _ _ atr _ X true, hctx, hpar, hpriv, hlen, ← hXeq]
  · rfl
  · rw [hsp]; exact ⟨hinv.period, hinv.issuers⟩
  · rw [tr_snapshot_params codec _ rt n.ledger hnet, hsp]; exact hinv.size

private theorem tr_set_get_self {α : Type} (l : List (Option α))
    (i : Nat) (a : α) (h : i < l.length) : (l.set i (some a))[i]! = some a := by
  rw [getElem!_pos _ i (by simpa using h)]
  simp

theorem node_next_local {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (h1 : InvarHelper crypto addr codec cparams st)
    (h2 : match tr with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) :
    let st' := nextSt crypto addr codec st tr
    let ast := aState crypto codec cparams st
    let atr := aTrans crypto addr codec cparams st tr
    match tr with
    | .local_ dest _ _ =>
      dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
      interpretNodeHelper crypto codec st'.nodes[dest]!.get! =
        AbstractLogManager.nextNodeLocal (privateCall crypto codec)
          crypto codec ast atr (interpretNodeHelper crypto codec st.nodes[dest]!.get!)
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h2.elim
  obtain ⟨hd, hs⟩ := h2
  have hsh := nextState_shape crypto (addr := addr) codec st (.local_ dest ctx l) h1.dir
  simp only at hsh ⊢
  by_cases hok : EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
      LogManagerNetwork.Transition Nonce)
  · rw [ite_eq_left hok] at hsh
    rw [hsh.1, tr_set_get_self _ _ _ hd]
    refine ⟨by simpa using hd, rfl, ?_⟩
    simp only [Option.get!_some]
    cases l with
    | timeout t =>
      exact node_next_timeout crypto (addr := addr) codec cparams st
          (.local_ dest ctx (.timeout t)) h1 ⟨trivial, hok⟩
    | interrupt =>
      exact node_next_other crypto (addr := addr) codec cparams st
          (.local_ dest ctx .interrupt) h1 ⟨trivial, hok⟩
    | message c s m p =>
      exact node_next_other crypto (addr := addr) codec cparams st
        (.local_ dest ctx (.message c s m p)) h1 ⟨trivial, hok⟩
  · rw [ite_eq_right hok] at hsh
    rw [hsh.1]
    refine ⟨hd, hs, ?_⟩
    have hb := mc_aTrans_base (addr := addr) crypto codec cparams st dest ctx l
    cases l with
    | timeout t =>
      simp only [AbstractLogManager.nextNodeLocal, hb]
      have ht : t > (aState crypto codec cparams st).time := by
        have : ¬ t ≤ st.sched.time := fun h => hok ⟨hd, hs, h⟩
        show t > st.sched.time
        unfold Time at *; omega
      rw [ite_eq_left (Or.inr ht)]
    | interrupt => exact (hok ⟨hd, hs, trivial⟩).elim
    | message c s m p => exact (hok ⟨hd, hs, trivial⟩).elim

noncomputable def aNext {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message) :
    AbstractLogManager.State Private →
      AbstractLogManager.Transition Private Nonce →
      AbstractLogManager.State Private :=
  ProofBuilder.next AbstractLogManager.TickOk
    (AbstractLogManager.nextBase (privateCall crypto codec) crypto codec)
    (AbstractLogManager.nextNode (privateCall crypto codec) crypto codec)

private theorem tr_nextNodes_get
    {ExtraState ExtraTransition Node Context Nonce : Type}
    (nextNode : ProofBuilder.AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition →
        NodeID → Node → Node) (st : ProofBuilder.AbstractState ExtraState Node)
    (tr : AbstractNetwork.Transition Context Nonce ExtraTransition) (i : Nat) :
    (ProofBuilder.nextNodes nextNode st tr)[i]! =
      (st.nodes[i]!).map (nextNode st tr i) := by
  by_cases hi : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.nextNodes] using hi),
        getElem!_pos _ i hi]
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.nextNodes] using hi),
        getElem!_neg _ i hi]
    rfl

private theorem tr_aNext_nodes {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (ast : AbstractLogManager.State Private)
    (atr : AbstractLogManager.Transition Private Nonce) :
    (aNext crypto codec ast atr).nodes =
      match atr.base with
      | .global _ => ast.nodes
      | .local_ _ _ _ => ProofBuilder.nextNodes
          (AbstractLogManager.nextNode (privateCall crypto codec) crypto codec)
          ast atr := by
  simp only [aNext, ProofBuilder.next]
  rcases hb : atr.base with g | ⟨d, c, l⟩
  · split_ifs
    · rfl
    · cases g <;> rfl
  · rw [ite_eq_right (by simp)]

theorem nodes_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (h : InvarHelper crypto addr codec cparams st) :
    let st' := nextSt crypto addr codec st tr
    (aState crypto codec cparams st').nodes =
      (aNext crypto codec (aState crypto codec cparams st)
          (aTrans crypto addr codec cparams st tr)).nodes := by
  intro st'
  have hsh := nextState_shape crypto (addr := addr) codec st tr h.dir
  have hlen' : st'.nodes.length = st.nodes.length := by
    show (nextSt crypto addr codec st tr).nodes.length = st.nodes.length
    rcases mc_step_cases crypto (addr := addr) codec st tr h.dir with ⟨hn, -⟩ | hl
    · rw [hn]
    · rcases tr with g | ⟨dest, ctx, l⟩
      · exact hl.elim
      · rw [hl.2.1, List.length_set]
  rw [tr_aNext_nodes]
  rcases tr with g | ⟨dest, ctx, l⟩
  · have hn : st'.nodes = st.nodes := by
      simp only at hsh; split at hsh <;> exact hsh.1
    have hb : (aTrans crypto addr codec cparams st (.global g)).base = .global
        (NetworkAbstraction.filterTransition st (EnumeratedNetwork.Transition.global g :
          LogManagerNetwork.Transition Nonce) |> fun t => match t with
            | .global g' => g' | .local_ _ _ _ => g) := by
      simp only [aTrans, NetworkAbstraction.filterTransition]
      split <;> rfl
    rw [hb]
    apply List.ext_getElem!_option _ _
        (by rw [mc_a_nodes_length, mc_a_nodes_length, hlen'])
    intro i _
    rw [mc_a_nodes_getElem!, mc_a_nodes_getElem!, hn]
  · rw [mc_aTrans_base]
    apply List.ext_getElem!_option _ _ (by rw [mc_a_nodes_length,
                                            ProofBuilder.nextNodes_spec,
      mc_a_nodes_length, hlen'])
    intro i _
    rw [mc_a_nodes_getElem!, tr_nextNodes_get, mc_a_nodes_getElem!]
    unfold AbstractLogManager.nextNode
    simp only [mc_aTrans_base]
    by_cases hi : i = dest
    · subst hi
      by_cases hs : i < st.nodes.length ∧ st.nodes[i]!.isSome = true
      · have hl :=
            node_next_local crypto (addr := addr) codec cparams st (.local_ i ctx l) h hs
        simp only at hl
        obtain ⟨-, hl1, hl2⟩ := hl
        cases hc : st'.nodes[i]! with
        | none => simp [st', hc] at hl1
        | some n' =>
          cases hc0 : st.nodes[i]! with
          | none => simp [hc0] at hs
          | some n0 =>
            simp only [st', hc, hc0, Option.get!_some] at hl2
            simp only [Option.map_some, ↓reduceIte]
            rw [hl2]
      · have hn : st'.nodes[i]! = st.nodes[i]! := by
          simp only at hsh
          split at hsh
          · rename_i hok; exact (hs ⟨hok.1, hok.2.1⟩).elim
          · rw [hsh.1]
        rw [hn]
        cases hc0 : st.nodes[i]! with
        | none => rfl
        | some n0 =>
          exfalso; apply hs
          refine ⟨?_, by simp [hc0]⟩
          by_contra hlt
          rw [getElem!_neg _ i hlt] at hc0
          cases hc0
    · have hn : st'.nodes[i]! = st.nodes[i]! := by
        simp only at hsh
        split at hsh
        · rw [hsh.1]
          by_cases hlt : i < st.nodes.length
          · rw [getElem!_pos _ i (by simpa using hlt), getElem!_pos _ i hlt]
            simp [Ne.symm hi]
          · rw [getElem!_neg _ i (by simpa using hlt), getElem!_neg _ i hlt]
        · rw [hsh.1]
      rw [hn]
      cases st.nodes[i]! <;> simp [hi]

end LogManagerRemoveNetwork
