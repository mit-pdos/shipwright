import Lib4.Frontend.Transmissions

open Runtime (NodeID Time Event Future)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum Counter)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace FrontendRemoveNetwork

noncomputable def stepInput {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce) :
    NodeRuntime.Input TxBuf FrontendAPI.Context LazySignature :=
  match tr with
  | .local_ dest ctx _ =>
    { sys := idProcedures crypto (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed (stepTime st dest),
      env := ∅,
      ctx := ctx,
      evt := EnumeratedNetwork.transitionEvent crypto tr }
  | .global _ =>
    { sys := idProcedures crypto (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed 0,
      env := ∅,
      ctx := ProofBuilder.Sig.ctx0 (AbstractFrontend.sig Unit Unit Unit),
      evt := EnumeratedNetwork.transitionEvent crypto tr }

theorem honestNodes_length
    (nodes : List (Option FrontendImplementation.Node)) :
    (EnumeratedNetwork.honestNodes nodes).length = nodes.length := by
  simp [EnumeratedNetwork.honestNodes]

theorem nodesAtDir_size {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    {st : FrontendNetwork.State} (hD : NodesAtDir crypto addr st) {i : Nat}
    (hi : i < st.nodes.length) (hs : st.nodes[i]!.isSome = true) :
    st.nodes[i]!.get!.params.size = (EnumeratedNetwork.honestNodes st.nodes).length := by
  have h := hD i _ (honestNode_iff_get!.2 ⟨hi, hs, rfl⟩)
  show st.nodes[i]!.get!.params.dir.size = _
  rw [h.2, honestNodes_length]

theorem nodesAtDir_dir {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    {st : FrontendNetwork.State} (hD : NodesAtDir crypto addr st) {i : Nat}
    (hi : i < st.nodes.length) (hs : st.nodes[i]!.isSome = true) :
    (crypto.directory addr) = st.nodes[i]!.get!.params.dir.dir :=
  (hD i _ (honestNode_iff_get!.2 ⟨hi, hs, rfl⟩)).1.symm

theorem nodesAtDir_of_params {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    {st st' : FrontendNetwork.State} (hD : NodesAtDir crypto addr st)
    (hlen : st'.nodes.length = st.nodes.length)
    (hsome : ∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome)
    (hpar : ∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      st'.nodes[i]!.get!.params = st.nodes[i]!.get!.params) :
    NodesAtDir crypto addr st' := by
  intro i n hn
  obtain ⟨hi, hs, rfl⟩ := honestNode_iff_get!.1 hn
  rw [hlen] at hi
  rw [hsome i hi] at hs
  have h := hD i _ (honestNode_iff_get!.2 ⟨hi, hs, rfl⟩)
  show st'.nodes[i]!.get!.params.dir.dir = _ ∧
    st'.nodes[i]!.get!.params.dir.size = _
  rw [hpar i ⟨hi, hs⟩, hlen]
  exact h

theorem stepInput_netSys {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce) :
    NetSys (below st.nodes.length) (stepInput crypto st tr).sys := by
  have hl : (EnumeratedNetwork.honestNodes st.nodes).length = st.nodes.length := by
    simp [EnumeratedNetwork.honestNodes]
  rcases tr with g | ⟨dest, ctx, l⟩
  · have := (procedures_netSys crypto (EnumeratedNetwork.honestNodes st.nodes)
      st.sched.signed 0 (fun _ _ _ => { force := fun _ => true })).1
    rw [hl] at this
    exact this
  · have := (procedures_netSys crypto (EnumeratedNetwork.honestNodes st.nodes)
      st.sched.signed (stepTime st dest) (fun _ _ _ => { force := fun _ => true })).1
    rw [hl] at this
    exact this

noncomputable def stepHandle {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce) :
    FrontendImplementation.Node × TxBuf :=
  match tr with
  | .local_ dest _ _ => FrontendImplementation.handleHelper codec st.nodes[dest]!.get! (stepInput crypto st tr)
  | .global _ => default

noncomputable def stepOwn {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce) :
    FrontendImplementation.Node × TxBuf :=
  match tr with
  | .local_ dest _ _ => FrontendImplementation.ownStep codec st.nodes[dest]!.get! (stepInput crypto st tr)
      (FrontendImplementation.notifiedOf st.nodes[dest]!.get! (stepInput crypto st tr)
        (FrontendImplementation.collectEvt codec st.nodes[dest]!.get!
          (stepInput crypto st tr)))
  | .global _ => default

noncomputable def stepE {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce) : Nat :=
  match tr with
  | .local_ dest _ _ => FrontendImplementation.notifiedOf st.nodes[dest]!.get!
      (stepInput crypto st tr)
      (FrontendImplementation.collectEvt codec st.nodes[dest]!.get!
        (stepInput crypto st tr))
  | .global _ => 0

theorem stepHandle_eq {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (dest : Nat) (ctx : FrontendAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    stepHandle crypto codec st (.local_ dest ctx l) =
      (FrontendImplementation.replyNode codec st.nodes[dest]!.get!
          (stepOwn crypto codec st (.local_ dest ctx l)).1
          (stepInput crypto st (.local_ dest ctx l)),
        (stepOwn crypto codec st (.local_ dest ctx l)).2 ∪
          routed (below st.nodes.length)
            (replyBuf codec st.nodes[dest]!.get!
              (stepInput crypto st (.local_ dest ctx l)))) := by
  show FrontendImplementation.handleHelper codec _ _ = _
  rw [FrontendImplementation.handleHelper_eq]
  unfold FrontendImplementation.replyStep
  rw [replyEnv_spec codec _ _ _ (stepInput_netSys crypto st (.local_ dest ctx l))]
  rfl

@[simp] theorem replyNode_params {Env L : Type}
    (codec : Codec.Bytes FrontendAPI.Message)
    (n0 n1 : FrontendImplementation.Node)
    (rt : NodeRuntime.Input Env FrontendAPI.Context L) :
    (FrontendImplementation.replyNode codec n0 n1 rt).params = n1.params := by
  unfold FrontendImplementation.replyNode FrontendImplementation.replyNodeCol
  split <;> rfl

@[simp] theorem replyNode_time {Env L : Type}
    (codec : Codec.Bytes FrontendAPI.Message)
    (n0 n1 : FrontendImplementation.Node)
    (rt : NodeRuntime.Input Env FrontendAPI.Context L) :
    (FrontendImplementation.replyNode codec n0 n1 rt).time = n1.time := by
  unfold FrontendImplementation.replyNode FrontendImplementation.replyNodeCol
  split <;> rfl

@[simp] theorem replyNode_sent {Env L : Type}
    (codec : Codec.Bytes FrontendAPI.Message)
    (n0 n1 : FrontendImplementation.Node)
    (rt : NodeRuntime.Input Env FrontendAPI.Context L) :
    (FrontendImplementation.replyNode codec n0 n1 rt).sent = n1.sent := by
  unfold FrontendImplementation.replyNode FrontendImplementation.replyNodeCol
  split <;> rfl

@[simp] theorem replyNode_own {Env L : Type}
    (codec : Codec.Bytes FrontendAPI.Message)
    (n0 n1 : FrontendImplementation.Node)
    (rt : NodeRuntime.Input Env FrontendAPI.Context L) :
    (FrontendImplementation.replyNode codec n0 n1 rt).own = n1.own := by
  unfold FrontendImplementation.replyNode FrontendImplementation.replyNodeCol
  split <;> rfl

@[simp] theorem replyNode_nextCounter {Env L : Type}
    (codec : Codec.Bytes FrontendAPI.Message)
    (n0 n1 : FrontendImplementation.Node)
    (rt : NodeRuntime.Input Env FrontendAPI.Context L) :
    (FrontendImplementation.replyNode codec n0 n1 rt).nextCounter =
      n1.nextCounter := by
  unfold FrontendImplementation.replyNode FrontendImplementation.replyNodeCol
  split <;> rfl

@[simp] theorem replyNode_submitted {Env L : Type}
    (codec : Codec.Bytes FrontendAPI.Message)
    (n0 n1 : FrontendImplementation.Node)
    (rt : NodeRuntime.Input Env FrontendAPI.Context L) :
    (FrontendImplementation.replyNode codec n0 n1 rt).submitted =
      n1.submitted := by
  unfold FrontendImplementation.replyNode FrontendImplementation.replyNodeCol
  split <;> rfl

@[simp] theorem replyNode_issued {Env L : Type}
    (codec : Codec.Bytes FrontendAPI.Message)
    (n0 n1 : FrontendImplementation.Node)
    (rt : NodeRuntime.Input Env FrontendAPI.Context L) :
    (FrontendImplementation.replyNode codec n0 n1 rt).issued = n1.issued := by
  simp only [FrontendImplementation.Node.issued, replyNode_own]

@[simp] theorem replyNode_low {Env L : Type}
    (codec : Codec.Bytes FrontendAPI.Message)
    (n0 n1 : FrontendImplementation.Node)
    (rt : NodeRuntime.Input Env FrontendAPI.Context L) :
    (FrontendImplementation.replyNode codec n0 n1 rt).low = n1.low := by
  simp only [FrontendImplementation.Node.low, replyNode_own]

@[simp] theorem replyNode_live {Env L : Type}
    (codec : Codec.Bytes FrontendAPI.Message)
    (n0 n1 : FrontendImplementation.Node)
    (rt : NodeRuntime.Input Env FrontendAPI.Context L) :
    (FrontendImplementation.replyNode codec n0 n1 rt).live = n1.live := by
  simp only [FrontendImplementation.Node.live, replyNode_own]

theorem stepHandle_below {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (dest : Nat) (ctx : FrontendAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    ∀ tx ∈ (stepHandle crypto codec st (.local_ dest ctx l)).2,
      tx.dest < st.nodes.length := by
  intro tx htx
  have := handleHelper_below codec st.nodes[dest]!.get!
    (EnumeratedNetwork.honestNodes st.nodes).length
    (stepInput crypto st (.local_ dest ctx l)) rfl rfl tx htx
  rwa [honestNodes_length] at this

theorem stepHandle_below_dir {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    {st : FrontendNetwork.State} (hD : NodesAtDir crypto addr st) {dest : Nat}
    (hi : dest < st.nodes.length) (hs : st.nodes[dest]!.isSome = true)
    (ctx : FrontendAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce) :
    ∀ tx ∈ (stepHandle crypto codec st (.local_ dest ctx l)).2,
      tx.dest < st.nodes[dest]!.get!.params.dir.size := by
  intro tx htx
  have h := (hD dest _ (honestNode_iff_get!.2 ⟨hi, hs, rfl⟩)).2
  simp only at h
  rw [h]
  exact stepHandle_below crypto codec st dest ctx l tx htx

theorem nextState_shape {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (hD : NodesAtDir crypto addr st) :
    let st' := nextSt crypto addr codec st tr
    match tr with
    | .local_ dest _ l =>
      if EnumeratedNetwork.TransitionOk st tr then
        let h := stepHandle crypto codec st tr
        st'.nodes = st.nodes.set dest (some h.1) ∧
        st'.sched =
            EnumeratedNetwork.schedTransmit crypto addr (EnumeratedNetwork.schedHandle st.sched tr)
              (lift st.nodes[dest]!.get!.params.dir h.2) dest
      else
        st'.nodes = st.nodes ∧
        st'.sched = (match l with
          | .message .. | .timeout _ => EnumeratedNetwork.schedHandle st.sched tr
          | .interrupt => st.sched)
    | .global g =>
      if EnumeratedNetwork.TransitionOk st tr then
        st'.nodes = st.nodes ∧
        st'.sched = (match g with
          | .stabilize => { st.sched with stable := true }
          | .tick => { st.sched with time := st.sched.time + 1 }
          | .noop => st.sched)
      else
        st'.nodes = st.nodes ∧
        st'.sched = st.sched := by
  intro st'
  rcases tr with g | ⟨dest, ctx, l⟩
  · by_cases hok : EnumeratedNetwork.TransitionOk st
        (.global g : FrontendNetwork.Transition Nonce)
    · simp only [hok, ite_true, st', nextSt, EnumeratedNetwork.nextState,
          not_true_eq_false, dite_false]
      cases g <;> simp
    · simp only [hok, ite_false, st', nextSt, EnumeratedNetwork.nextState,
          not_false_eq_true, dite_true]
      simp
  · by_cases hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : FrontendNetwork.Transition Nonce)
    · simp only [hok, ite_true, st', nextSt, EnumeratedNetwork.nextState,
          not_true_eq_false, dite_false]
      have hg : st.nodes[dest]!.get hok.2.1 = st.nodes[dest]!.get! :=
        Option.get_eq_get! _
      have hp := hD.procedures_get! hok.1 hok.2.1 st.sched.signed
        (stepTime st dest)
      have hsz := nodesAtDir_size hD hok.1 hok.2.1
      have hidp : idOf st.nodes[dest]!.get!.params.dir
          (EnumeratedNetwork.nodeProcedures crypto st.nodes[dest]!.get!.params.dir
            (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed (stepTime st dest)) =
          idProcedures crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
            (stepTime st dest) := by
        simp only [idOf, idProcedures, EnumeratedNetwork.nodeProcedures]
        rw [show st.nodes[dest]!.get!.params.dir.size =
          (EnumeratedNetwork.honestNodes st.nodes).length from hsz]
      simp only [stepTime] at hp hidp
      simp only [hg, stepHandle, stepInput, stepTime,
        FrontendImplementation.program, FrontendImplementation.handle,
        Runtime.Input.atNodes, hp]
      rw [handleHelper_lift codec _ st.nodes[dest]!.get!.params.dir _ ∅ ctx _
        (fun _ _ _ _ => rfl), hidp]
      simp only [Prod.map_fst, Prod.map_snd, id_eq, Finset.empty_union]
      try exact ⟨trivial, trivial⟩
    · simp only [hok, ite_false, st', nextSt, EnumeratedNetwork.nextState,
          not_false_eq_true, dite_true]
      cases l <;> simp

theorem honestNodes_same (nodes : List (Option FrontendImplementation.Node))
    (nodes' : List (Option FrontendImplementation.Node))
    (h1 : nodes'.length = nodes.length)
    (h2 : ∀ i : Nat, i < nodes.length → nodes'[i]!.isSome = nodes[i]!.isSome) :
    EnumeratedNetwork.honestNodes nodes' = EnumeratedNetwork.honestNodes nodes := by
  apply List.ext_getElem
  · simp [EnumeratedNetwork.honestNodes, h1, List.length_map]
  · intro i hi1 hi2
    simp only [EnumeratedNetwork.honestNodes, List.getElem_map]
    have hi : i < nodes.length := by
      simpa [EnumeratedNetwork.honestNodes, Dafny.Seq.length_gen] using hi2
    have := h2 i hi
    rwa [getElem!_pos nodes' i (by omega), getElem!_pos nodes i hi] at this

theorem interpretParams_same
    (nodes : List (Option FrontendImplementation.Node))
    (nodes' : List (Option FrontendImplementation.Node))
    (h1 : nodes'.length = nodes.length)
    (h2 : ∀ i : Nat, i < nodes.length → nodes'[i]!.isSome = nodes[i]!.isSome)
    (h3 : ∀ i : Nat, i < nodes.length ∧ nodes[i]!.isSome = true →
      nodes'[i]!.get!.params = nodes[i]!.get!.params) :
    EnumeratedNetwork.honestNodes nodes' = EnumeratedNetwork.honestNodes nodes ∧
    interpretParams nodes' = interpretParams nodes := by
  have hh := honestNodes_same nodes nodes' h1 h2
  refine ⟨hh, ?_⟩
  unfold interpretParams
  simp only [hh, h1]
  by_cases hc : SeqUtil.find (EnumeratedNetwork.honestNodes nodes) < nodes.length ∧
      nodes[SeqUtil.find (EnumeratedNetwork.honestNodes nodes)]!.isSome = true
  · have hc' : SeqUtil.find (EnumeratedNetwork.honestNodes nodes) < nodes.length ∧
        nodes'[SeqUtil.find (EnumeratedNetwork.honestNodes nodes)]!.isSome = true :=
      ⟨hc.1, by rw [h2 _ hc.1]; exact hc.2⟩
    simp only [hc, hc', and_self, ↓reduceIte, h3 _ hc]
  · have hc' : ¬ (SeqUtil.find (EnumeratedNetwork.honestNodes nodes) < nodes.length ∧
        nodes'[SeqUtil.find (EnumeratedNetwork.honestNodes nodes)]!.isSome = true) := by
      rintro ⟨a, b⟩; exact hc ⟨a, by rw [← h2 _ a]; exact b⟩
    simp only [hc, hc', ↓reduceIte]

abbrev issued1 := @FrontendImplementation.issueStep

abbrev budget1 := @FrontendImplementation.submitBudget

theorem handle_timeout (codec : Codec.Bytes FrontendAPI.Message)
    (node : FrontendImplementation.Node)
    (rt : NodeRuntime.Input TxBuf FrontendAPI.Context LazySignature)
    {ρ : NodeID → Option NodeID} (h : NetSys ρ rt.sys) (hE : rt.env = ∅)
    (etime : Time) (hev : rt.evt = .timeout etime) (e : FrontendImplementation.Counter) :
    FrontendImplementation.ownStep codec node rt e =
      if FrontendImplementation.idle node = true then (node, ∅) else
        let time := if etime > node.time then etime else node.time
        let due := decide (node.sent + node.params.duration < time)
        ({ node with time := time, sent := if due then time else node.sent },
          if due && decide (e < node.submitted) then
            routed ρ (ownTxs codec node.live node.params.id node.params.replicas e
              (e + (node.submitted - e)))
          else ∅) := by
  unfold FrontendImplementation.ownStep
  rw [hev]
  simp only []
  split
  · rw [hE]
  · rw [hE]
    simp only [retransmit_spec codec node rt.sys ∅ _ _ h, Finset.empty_union]

theorem handle_other (codec : Codec.Bytes FrontendAPI.Message)
    (node : FrontendImplementation.Node)
    (rt : NodeRuntime.Input TxBuf FrontendAPI.Context LazySignature)
    {ρ : NodeID → Option NodeID} (h : NetSys ρ rt.sys) (hE : rt.env = ∅)
    (hev : ∀ t, rt.evt ≠ .timeout t) (e : FrontendImplementation.Counter) :
    let node1 := issued1 node rt.ctx rt.evt
    let fin := submitFinal node1 e (budget1 node1)
    let node2 := { node1 with submitted := fin }
    FrontendImplementation.ownStep codec node rt e =
      (if fin > node1.submitted then
        FrontendImplementation.prune
          { node2 with
            time := if rt.sys.clock () > node2.time then
              rt.sys.clock () else node2.time
            sent := if e == node1.submitted then
              (if rt.sys.clock () > node2.time then rt.sys.clock ()
                else node2.time) else node2.sent } e
      else FrontendImplementation.prune node2 e,
        routed ρ (ownTxsTo codec node1.live node1.params.id
          node1.submitted fin (FrontendImplementation.primary node))) := by
  intro node1 fin node2
  have hs := submit_spec codec node1 rt.sys rt.env e (budget1 node1)
    (FrontendImplementation.primary node) h
  unfold FrontendImplementation.ownStep
  split
  · rename_i t ht; exact absurd ht (hev t)
  · simp only []
    rcases hsub : FrontendImplementation.submit codec node1 rt.sys rt.env e
      (budget1 node1) (FrontendImplementation.primary node) with ⟨n2, env2⟩
    rw [hsub] at hs
    simp only at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp only [hE, Finset.empty_union]
    split <;> rfl

end FrontendRemoveNetwork
