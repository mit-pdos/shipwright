import Lib4H.ChainState.Task
import Lib4H.ChainState.Codec
import Framework.Link.Spec
import Framework.Link.AbstractProof
import Framework.Link.Reduction
import Framework.Linkaux.OkFrom

open Runtime (NodeID Time Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace ChainStateRemoveNetwork

def TransmitAdds (t : NodeRuntime.Transmitter Buffer LazySignature) : Prop :=
  ∀ buf i msg sigs, t buf i msg sigs = buf ∪ t ∅ i msg sigs

def TransmitSends (t : NodeRuntime.Transmitter Buffer LazySignature) : Prop :=
  ∀ i msg sigs (tx : EnumeratedNetwork.Transmission), tx ∈ t ∅ i msg sigs →
    tx.msg = msg ∧ tx.sigs = sigs

theorem transmitAll_succ {Env LazySig : Type}
    (t : NodeRuntime.Transmitter Env LazySig) (e : Env)
    (msg : Runtime.Message) (sigs : List LazySig) (n : Nat) :
    RuntimeLibrary.transmitAll t e msg sigs (n + 1) =
      RuntimeLibrary.transmitAll t (t e n msg sigs) msg sigs n := by
  rw [RuntimeLibrary.transmitAll]; simp

theorem transmitAll_union_of {t : NodeRuntime.Transmitter Buffer LazySignature}
    (ht : TransmitAdds t) (e : Buffer) (msg : Runtime.Message)
    (sigs : List LazySignature) (n : Nat) :
    RuntimeLibrary.transmitAll t e msg sigs n =
      e ∪ RuntimeLibrary.transmitAll t ∅ msg sigs n := by
  induction n generalizing e with
  | zero => simp [RuntimeLibrary.transmitAll]
  | succ n ih =>
    rw [transmitAll_succ, transmitAll_succ, ih, ih (t ∅ n msg sigs), ht e,
      Finset.union_assoc]

theorem mem_transmitAll_of {t : NodeRuntime.Transmitter Buffer LazySignature}
    (ht : TransmitAdds t) (hs : TransmitSends t) (e : Buffer)
    (msg : Runtime.Message) (sigs : List LazySignature) (n : Nat)
    (tx : EnumeratedNetwork.Transmission)
    (h : tx ∈ RuntimeLibrary.transmitAll t e msg sigs n) :
    tx ∈ e ∨ (tx.msg = msg ∧ tx.sigs = sigs) := by
  induction n generalizing e with
  | zero => simp [RuntimeLibrary.transmitAll] at h; exact Or.inl h
  | succ n ih =>
    rw [transmitAll_succ] at h
    rcases ih _ h with h | h
    · rw [ht, Finset.mem_union] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (hs _ _ _ _ h)
    · exact Or.inr h

theorem handleHelper_sys {Env LazySig : Type}
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (node : ChainStateImplementation.Node)
    (sys sys' : NodeRuntime.Procedures Env LazySig) (env : Env)
    (ctx : ChainStateAPI.Context) (evt : Event)
    (ht : sys.transmit = sys'.transmit) (hc : sys.clock = sys'.clock) :
    ChainStateImplementation.handleHelper codec node ⟨sys, env, ctx, evt⟩ =
      ChainStateImplementation.handleHelper codec node
        ⟨sys', env, ctx, evt⟩ := by
  simp only [ChainStateImplementation.handleHelper,
    ChainStateImplementation.handleStep, ChainStateImplementation.applyMessage,
    ChainStateImplementation.sendFetch, ChainStateImplementation.sendCommit,
    ht, hc]

theorem handleHelper_env (codec : Codec.Bytes ChainStateImplementation.Message)
    (node : ChainStateImplementation.Node)
    (sys : NodeRuntime.Procedures Buffer LazySignature) (env : Buffer)
    (ctx : ChainStateAPI.Context) (evt : Event)
    (ht : TransmitAdds sys.transmit) :
    ChainStateImplementation.handleHelper codec node ⟨sys, env, ctx, evt⟩ =
      ((ChainStateImplementation.handleHelper codec node
          ⟨sys, ∅, ctx, evt⟩).1,
        env ∪ (ChainStateImplementation.handleHelper codec node
          ⟨sys, ∅, ctx, evt⟩).2) := by
  have hm : ∀ m : ChainStateImplementation.Node,
      ChainStateImplementation.applyMessage codec m ⟨sys, env, ctx, evt⟩ =
        ((ChainStateImplementation.applyMessage codec m
            ⟨sys, ∅, ctx, evt⟩).1,
          env ∪ (ChainStateImplementation.applyMessage codec m
            ⟨sys, ∅, ctx, evt⟩).2) := by
    intro m
    unfold ChainStateImplementation.applyMessage
    rcases evt with _ | _ | ⟨emsg, esigs⟩
    · simp
    · simp
    · dsimp only
      rcases codec.dec emsg with _ | (⟨asker, v⟩ | ⟨v, b, cert⟩ | cert)
      · simp
      · dsimp only
        split_ifs
        · split
          · rw [ht env]
          · simp
        · simp
      · dsimp only
        split_ifs
        · split
          · split_ifs <;> simp
          · simp
        · simp
      · simp
  have hc : ∀ (m : ChainStateImplementation.Node) (e : Buffer) (t : Time),
      ChainStateImplementation.sendCommit codec m sys (env ∪ e) t =
        ((ChainStateImplementation.sendCommit codec m sys e t).1,
          env ∪ (ChainStateImplementation.sendCommit codec m sys e t).2) := by
    intro m e t
    unfold ChainStateImplementation.sendCommit
    split
    · rfl
    · dsimp only
      split_ifs
      · rw [transmitAll_union_of ht (env ∪ e), transmitAll_union_of ht e,
          Finset.union_assoc]
      · rfl
  have hf : ∀ (m : ChainStateImplementation.Node) (e : Buffer) (t : Time),
      ChainStateImplementation.sendFetch codec m sys (env ∪ e) t =
        ((ChainStateImplementation.sendFetch codec m sys e t).1,
          env ∪ (ChainStateImplementation.sendFetch codec m sys e t).2) := by
    intro m e t
    unfold ChainStateImplementation.sendFetch
    split
    · rfl
    · dsimp only
      split_ifs
      · rw [transmitAll_union_of ht (env ∪ e), transmitAll_union_of ht e,
          Finset.union_assoc]
      · rfl
  unfold ChainStateImplementation.handleHelper
    ChainStateImplementation.handleStep
  rcases evt with _ | t | ⟨emsg, esigs⟩
  · dsimp only
    rw [hm]
  · dsimp only
    have ham : ∀ (m : ChainStateImplementation.Node) (e : Buffer),
        ChainStateImplementation.applyMessage codec m
          ⟨sys, e, ctx, .timeout t⟩ = (m, e) := fun _ _ => rfl
    have hf' : ∀ m tt, ChainStateImplementation.sendFetch codec m sys env tt =
        ((ChainStateImplementation.sendFetch codec m sys ∅ tt).1,
          env ∪ (ChainStateImplementation.sendFetch codec m sys ∅ tt).2) := by
      intro m tt; simpa using hf m ∅ tt
    by_cases he : ChainStateImplementation.empty node.params node = true
    · simp [he]
    · simp only [he, Bool.false_eq_true, ↓reduceIte, ham, hf', hc]
      try rfl
  · dsimp only
    rw [hm]
    by_cases hd : (codec.dec emsg).isSome = true <;>
      simp only [hd, ↓reduceIte] <;> rfl

theorem valid_buffer_empty {M : Type} (codec : Codec.Bytes M) :
    ProofBuilder.TransmissionEncodingValidBuffer codec ∅ := by
  intro tx htx; simp at htx

theorem handleHelper_valid
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (node : ChainStateImplementation.Node)
    (sys : NodeRuntime.Procedures Buffer LazySignature)
    (ctx : ChainStateAPI.Context) (evt : Event)
    (ht : TransmitAdds sys.transmit) (hst : TransmitSends sys.transmit) :
    ProofBuilder.TransmissionEncodingValidBuffer codec
      (ChainStateImplementation.handleHelper codec node
        ⟨sys, ∅, ctx, evt⟩).2 := by
  have hm : ∀ m : ChainStateImplementation.Node,
      (ChainStateImplementation.applyMessage codec m ⟨sys, ∅, ctx, evt⟩).2 =
        ∅ ∨ ∃ a msg, (ChainStateImplementation.applyMessage codec m
          ⟨sys, ∅, ctx, evt⟩).2 = sys.transmit ∅ a (codec.enc msg) [] := by
    intro m
    unfold ChainStateImplementation.applyMessage
    rcases evt with _ | _ | ⟨emsg, esigs⟩
    · simp
    · simp
    · dsimp only
      rcases codec.dec emsg with _ | (⟨asker, v⟩ | ⟨v, b, cert⟩ | cert)
      · simp
      · dsimp only
        split_ifs
        · split
          · exact Or.inr ⟨_, _, rfl⟩
          · simp
        · simp
      · dsimp only
        split_ifs
        · split
          · split_ifs <;> simp
          · simp
        · simp
      · simp
  have hval : ∀ e : Buffer, (e = ∅ ∨ ∃ a msg, e = sys.transmit ∅ a
      (codec.enc msg) []) →
      ProofBuilder.TransmissionEncodingValidBuffer codec e := by
    rintro e (rfl | ⟨a, msg, rfl⟩)
    · exact valid_buffer_empty codec
    · intro tx htx
      obtain ⟨h1, h2⟩ := hst _ _ _ _ htx
      rw [h1, h2]
      exact ⟨⟨_, rfl⟩, fun i hi => by simp at hi⟩
  have hf : ∀ (m : ChainStateImplementation.Node) (e : Buffer) (t : Time),
      ProofBuilder.TransmissionEncodingValidBuffer codec e →
      ProofBuilder.TransmissionEncodingValidBuffer codec
        (ChainStateImplementation.sendFetch codec m sys e t).2 := by
    intro m e t he
    unfold ChainStateImplementation.sendFetch
    split
    · exact he
    · dsimp only
      split_ifs
      · intro tx htx
        rcases mem_transmitAll_of ht hst _ _ _ _ _ htx with h | ⟨h1, h2⟩
        · exact he tx h
        · rw [h1, h2]
          exact ⟨⟨_, rfl⟩, fun i hi => by simp at hi⟩
      · exact he
  have hcv : ∀ (m : ChainStateImplementation.Node) (e : Buffer) (t : Time),
      ProofBuilder.TransmissionEncodingValidBuffer codec e →
      ProofBuilder.TransmissionEncodingValidBuffer codec
        (ChainStateImplementation.sendCommit codec m sys e t).2 := by
    intro m e t he
    unfold ChainStateImplementation.sendCommit
    split
    · exact he
    · dsimp only
      split_ifs
      · intro tx htx
        rcases mem_transmitAll_of ht hst _ _ _ _ _ htx with h | ⟨h1, h2⟩
        · exact he tx h
        · rw [h1, h2]
          exact ⟨⟨_, rfl⟩, fun i hi => by simp at hi⟩
      · exact he
  unfold ChainStateImplementation.handleHelper
    ChainStateImplementation.handleStep
  rcases evt with _ | t | ⟨emsg, esigs⟩
  · exact hval _ (hm _)
  · dsimp only
    by_cases he : ChainStateImplementation.empty node.params node = true
    · simp only [he, ↓reduceIte]; exact valid_buffer_empty codec
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      exact hcv _ _ _ (hf _ _ _ (hval _ (hm _)))
  · by_cases hd : (codec.dec emsg).isSome = true <;>
      simp only [hd, ↓reduceIte] <;> exact hval _ (hm _)

abbrev program : NetworkAbstraction.Program ChainStateAPI.Parameters
    ChainStateImplementation.Node ChainStateImplementation.Message
    ChainStateAPI.Context :=
  ProofBuilder.networkProgram ChainStateImplementation.leaf

theorem programHandleValid {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ChainStateImplementation.Message) :
    ProofBuilder.ProgramHandleValid program
      ChainStateImplementation.interface crypto codec Eq Eq := by
  refine ProofBuilder.programHandleValid_eq _ _ crypto codec _ ?_
  intro node inputb ctx honest signed time
  simp only [ProofBuilder.ProgramHandleValidAt, ProgramCodec.program,
    program, ProofBuilder.networkProgram, ChainStateImplementation.leaf,
    ChainStateImplementation.handle, Runtime.Input.atNodes]
  obtain ⟨sys0, env, ctx0, evt⟩ := inputb
  have ht : TransmitAdds (node.params.dir.transmitter
      EnumeratedNetwork.transmit) :=
    EnumeratedNetwork.transmitter_union node.params.dir
  have hst : TransmitSends (node.params.dir.transmitter
      EnumeratedNetwork.transmit) :=
    EnumeratedNetwork.transmitter_mem node.params.dir
  refine ⟨?_, ?_, ?_, nofun, rfl⟩
  · exact handleHelper_env _ _ _ _ _ _ ht
  · exact handleHelper_valid _ _ _ _ _ ht hst
  · exact handleHelper_sys _ _ _ _ _ _ _ rfl rfl

theorem inertUnderTimeout :
    JoinNetwork.InertUnderTimeout program := by
  intro codec params input hto
  rcases input with ⟨sys, env, ctx, evt⟩
  cases evt with
  | timeout t =>
    simp [program, ProofBuilder.networkProgram, ChainStateImplementation.leaf,
      ChainStateImplementation.handle, ChainStateImplementation.handleHelper,
      ChainStateImplementation.empty, Runtime.Input.atNodes,
      ChainStateImplementation.init]
  | _ => exact hto.elim

theorem emptyIsInit : JoinNetwork.EmptyIsInit program := by
  intro params node hE
  simpa [program, ProofBuilder.networkProgram, ChainStateImplementation.leaf,
    ChainStateImplementation.empty] using hE

def privateCall {Nonce : Type} (_crypto : Cryptosystem Nonce) :
    Codec.Bytes ChainStateImplementation.Message →
      AbstractChainState.PrivateCall :=
  pcallOf

noncomputable abbrev absState
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) : AbstractChainState.State Private :=
  ProofBuilder.interpretStateExtra codec cparams interpretExtra interpretNodeAt
    st

noncomputable abbrev absTransition {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce) :
    AbstractChainState.Transition Private Nonce :=
  { base := NetworkAbstraction.filterTransition st tr,
    abs := interpretTransition crypto addr codec cparams st tr }

theorem interpretNodes_eq
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) :
    ProofBuilder.interpretNodes interpretNodeAt codec cparams st =
      st.nodes.map (Option.map interpretNode) := by
  apply List.ext_getElem
  · simp [ProofBuilder.interpretNodes]
  · intro i h1 h2
    simp only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen,
      List.getElem_map, Fin.getElem_fin, interpretNodeAt]
    split <;> simp_all

theorem absState_nodes
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) :
    (absState codec cparams st).nodes =
      st.nodes.map (Option.map interpretNode) :=
  interpretNodes_eq codec cparams st

theorem absState_getElem!
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (i : Nat) :
    (absState codec cparams st).nodes[i]! = st.nodes[i]!.map interpretNode := by
  rw [absState_nodes]
  by_cases h : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa using h), getElem!_pos _ i h]
    simp
  · rw [getElem!_neg _ i (by simpa using h), getElem!_neg _ i h]
    rfl

theorem absState_honest
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (i : Nat) (node : AbstractChainState.Node) :
    HonestNode (absState codec cparams st).nodes i node ↔
      ∃ n, HonestNode st.nodes i n ∧ interpretNode n = node := by
  rw [absState_nodes]
  exact honestNode_map

theorem absState_honest_iff
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (i : Nat) :
    (∃ node, HonestNode (absState codec cparams st).nodes i node) ↔
      ∃ n, HonestNode st.nodes i n := by
  constructor
  · rintro ⟨node, h⟩
    obtain ⟨n, hn, -⟩ := (absState_honest codec cparams st i node).1 h
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, (absState_honest codec cparams st i _).2 ⟨n, hn, rfl⟩⟩

theorem next_extra {Nonce : Type} (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce)
    (tickOk : AbstractChainState.State Private → Prop)
    (ast : AbstractChainState.State Private)
    (atr : AbstractChainState.Transition Private Nonce) :
    (ProofBuilder.next tickOk (AbstractChainState.nextBase pcall crypto)
      (AbstractChainState.nextNode pcall crypto) ast atr).extra =
      AbstractChainState.nextBase pcall crypto ast atr := by
  rcases atr with ⟨base, abs⟩
  rcases base with g | ⟨dest, ctx, l⟩
  · have : AbstractChainState.nextBase pcall crypto ast ⟨.global g, abs⟩ =
        ast.extra := rfl
    rw [this]
    unfold ProofBuilder.next
    split_ifs <;> cases g <;> rfl
  · unfold ProofBuilder.next
    simp

theorem next_nodes {Nonce : Type} (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce)
    (tickOk : AbstractChainState.State Private → Prop)
    (ast : AbstractChainState.State Private)
    (atr : AbstractChainState.Transition Private Nonce) :
    (ProofBuilder.next tickOk (AbstractChainState.nextBase pcall crypto)
      (AbstractChainState.nextNode pcall crypto) ast atr).nodes =
      ProofBuilder.nextNodes (AbstractChainState.nextNode pcall crypto) ast
        atr := by
  rcases atr with ⟨base, abs⟩
  rcases base with g | ⟨dest, ctx, l⟩
  · have : ProofBuilder.nextNodes (AbstractChainState.nextNode pcall crypto)
        ast ⟨.global g, abs⟩ = ast.nodes := by
      apply List.ext_getElem
      · simp [ProofBuilder.nextNodes]
      · intro i h1 h2
        simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen,
          Fin.getElem_fin, AbstractChainState.nextNode]
        split <;> simp_all
    rw [this]
    unfold ProofBuilder.next
    split_ifs <;> cases g <;> rfl
  · unfold ProofBuilder.next
    simp

theorem nextNodes_getElem! {Nonce : Type}
    (f : AbstractChainState.State Private →
      AbstractChainState.Transition Private Nonce → NodeID →
        AbstractChainState.Node → AbstractChainState.Node)
    (ast : AbstractChainState.State Private)
    (atr : AbstractChainState.Transition Private Nonce) (i : Nat) :
    (ProofBuilder.nextNodes f ast atr)[i]! =
      ast.nodes[i]!.map (f ast atr i) := by
  by_cases h : i < ast.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.nextNodes] using h),
      getElem!_pos _ i h]
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
    split <;> simp_all
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.nextNodes] using h),
      getElem!_neg _ i h]
    rfl

theorem list_ext_getElem! {α : Type} {l l' : List (Option α)}
    (hl : l.length = l'.length) (h : ∀ i, i < l.length → l[i]! = l'[i]!) :
    l = l' := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  rwa [getElem!_pos l i h1, getElem!_pos l' i h2] at this

theorem nextOf_ok {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (dest : Nat) (ctx : ChainStateAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hok : EnumeratedNetwork.TransitionOk st
      (.local_ dest ctx l : ChainNetwork.Transition Nonce)) :
    (nextOf crypto addr codec st (.local_ dest ctx l)).nodes =
        st.nodes.set dest
          (some (ChainStateImplementation.handleHelper codec
            st.nodes[dest]!.get!
              (stepRt crypto st (.local_ dest ctx l) dest ctx)).1) ∧
      (nextOf crypto addr codec st (.local_ dest ctx l)).sched =
        EnumeratedNetwork.schedTransmit crypto addr
          (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l))
          (ChainStateImplementation.handleHelper codec
            st.nodes[dest]!.get!
              (stepRt crypto st (.local_ dest ctx l) dest ctx)).2 dest := by
  constructor
  · simp only [nextOf, EnumeratedNetwork.nextState, hok, not_true_eq_false,
      dite_false, Option.get_eq_get!]
    rfl
  · simp only [nextOf, EnumeratedNetwork.nextState, hok, not_true_eq_false,
      dite_false, Option.get_eq_get!]
    rfl

theorem nextOf_not_ok {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce)
    (hok : ¬ EnumeratedNetwork.TransitionOk st tr) :
    (nextOf crypto addr codec st tr).nodes = st.nodes ∧
      (nextOf crypto addr codec st tr).sched =
        (match tr with
          | .local_ _ _ (.message ..) | .local_ _ _ (.timeout _) =>
              EnumeratedNetwork.schedHandle st.sched tr
          | _ => st.sched) := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · cases g <;> simp [nextOf, EnumeratedNetwork.nextState, hok]
  · cases l <;> simp [nextOf, EnumeratedNetwork.nextState, hok]

theorem nextOf_global {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (g : EnumeratedNetwork.GlobalTransition) :
    (nextOf crypto addr codec st (.global g : ChainNetwork.Transition Nonce)).nodes =
        st.nodes ∧
      (nextOf crypto addr codec st (.global g)).sched.pendingm =
        st.sched.pendingm ∧
      (nextOf crypto addr codec st (.global g)).sched.donet = st.sched.donet ∧
      (nextOf crypto addr codec st (.global g)).sched.delay = st.sched.delay := by
  by_cases hok : EnumeratedNetwork.TransitionOk st
      (.global g : ChainNetwork.Transition Nonce)
  · cases g <;> simp [nextOf, EnumeratedNetwork.nextState, hok]
  · cases g <;> simp [nextOf, EnumeratedNetwork.nextState, hok]

theorem filterTransition_local {Nonce : Type} (st : ChainNetwork.State)
    (dest : Nat) (ctx : ChainStateAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    NetworkAbstraction.filterTransition st
      (.local_ dest ctx l : ChainNetwork.Transition Nonce) =
        .local_ dest ctx l := by
  simp [NetworkAbstraction.filterTransition]

theorem filterTransition_global {Nonce : Type} (st : ChainNetwork.State)
    (g : EnumeratedNetwork.GlobalTransition) :
    ∃ g', NetworkAbstraction.filterTransition st
      (.global g : ChainNetwork.Transition Nonce) = .global g' := by
  unfold NetworkAbstraction.filterTransition
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem handle_interpret {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (dest : Nat) (ctx : ChainStateAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (n : ChainStateImplementation.Node) (hn : st.nodes[dest]! = some n)
    (hdur : n.params.toPublicParameters = interpretParams cparams)
    (hok : EnumeratedNetwork.TransitionOk st
      (.local_ dest ctx l : ChainNetwork.Transition Nonce)) :
    interpretNode (ChainStateImplementation.handleHelper codec n
        (stepRt crypto st (.local_ dest ctx l) dest ctx)).1 =
      AbstractChainState.nextNodeLocal (pcallOf codec) crypto
        (absState codec cparams st)
        (absTransition crypto addr codec cparams st (.local_ dest ctx l))
        (interpretNode n) := by
  obtain ⟨hc, he, -⟩ := stepRt_ctx_evt crypto st
    (.local_ dest ctx l : ChainNetwork.Transition Nonce) dest ctx
  have hs : st.nodes[dest]!.isSome = true := by rw [hn]; rfl
  refine handleHelper_interpret crypto codec _ _ n _ dest l ?_ ?_ ?_ ?_ ?_
  · rw [hc]; exact filterTransition_local st dest ctx l
  · rw [he]
    show _ = EnumeratedNetwork.transitionEvent crypto
      (NetworkAbstraction.filterTransition st _)
    rw [filterTransition_local]
  · rw [stepRt_clock, clockAt_interpret st _ rfl dest hs]
  · show (interpretParams cparams).duration = n.params.duration
    rw [← hdur]
  · intro t ht
    subst ht
    exact hok.2.2

theorem nodes_next {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce)
    (hinv : Invar crypto addr codec cparams st) :
    (absState codec cparams (nextOf crypto addr codec st tr)).nodes =
      ProofBuilder.nextNodes
        (AbstractChainState.nextNode (pcallOf codec) crypto)
        (absState codec cparams st)
        (absTransition crypto addr codec cparams st tr) := by
  apply list_ext_getElem!
  · rw [absState_nodes, ProofBuilder.nextNodes, Dafny.Seq.length_gen,
      absState_nodes]
    simp [next_length]
  · intro i _
    rw [absState_getElem!, nextNodes_getElem!, absState_getElem!,
      Option.map_map]
    rcases tr with g | ⟨dest, ctx, l⟩
    · obtain ⟨g', hg⟩ := filterTransition_global (Nonce := Nonce) st g
      rw [(nextOf_global crypto addr codec st g).1]
      cases st.nodes[i]! with
      | none => rfl
      | some n =>
        simp only [Option.map_some, Function.comp_apply,
          AbstractChainState.nextNode, absTransition, hg]
    · by_cases hok : EnumeratedNetwork.TransitionOk st
          (.local_ dest ctx l : ChainNetwork.Transition Nonce)
      · rw [(nextOf_ok crypto addr codec st dest ctx l hok).1,
          List.getElem!_set_option]
        by_cases hi : dest = i ∧ i < st.nodes.length
        · obtain ⟨rfl, hl⟩ := hi
          obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hok.2.1
          have hni := hinv.1 dest n (honestNode_iff_getElem!.2 hn)
          simp only [hl, and_self, ↓reduceIte, hn, Option.get!_some,
            Option.map_some, Function.comp_apply, AbstractChainState.nextNode,
            absTransition, filterTransition_local]
          rw [handle_interpret crypto addr codec cparams st dest ctx l n hn hni.1
            hok]
          simp only [absTransition, filterTransition_local]
        · simp only [hi, ↓reduceIte]
          cases st.nodes[i]! with
          | none => rfl
          | some n =>
            have hne : i ≠ dest := by
              intro h; subst h
              exact hi ⟨rfl, by
                have := hok.1; omega⟩
            simp [AbstractChainState.nextNode, absTransition,
              filterTransition_local, hne]
      · rw [(nextOf_not_ok crypto addr codec st _ hok).1]
        rcases hn : st.nodes[i]! with _ | n
        · rfl
        · simp only [Option.map_some, Function.comp_apply,
            AbstractChainState.nextNode, absTransition, filterTransition_local]
          by_cases hi : i = dest
          · subst hi
            have hlt : i < st.nodes.length := by
              by_contra h
              rw [getElem!_neg _ i h] at hn; cases hn
            cases l with
            | timeout t =>
              have ht : t > st.sched.time := by
                by_contra h
                exact hok ⟨hlt, by rw [hn]; rfl, Nat.not_lt.mp h⟩
              simp [AbstractChainState.nextNodeLocal,
                ProofBuilder.interpretStateExtra, ht]
            | _ => exact absurd ⟨hlt, by rw [hn]; rfl, trivial⟩ hok
          · simp [hi]

theorem answerOf_with (pcall : AbstractChainState.PrivateCall) (size : NodeID)
    (node : AbstractChainState.Node) (evt : Event) (t : Time) (f : Nat) :
    AbstractChainState.answerOf pcall size
      { node with time := t, frontier := f } evt =
      AbstractChainState.answerOf pcall size node evt := rfl

theorem applyMessage_snd {Env : Type}
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (m : ChainStateImplementation.Node)
    (rt : NodeRuntime.Input Env ChainStateAPI.Context LazySignature) :
    (ChainStateImplementation.applyMessage codec m rt).2 =
      match AbstractChainState.answerOf (pcallOf codec) m.params.size
          (interpretNode m) rt.evt with
      | some (a, v, b, c) =>
        rt.sys.transmit rt.env a (codec.enc (.block v b c)) []
      | none => rt.env := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  unfold ChainStateImplementation.applyMessage AbstractChainState.answerOf
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rfl
  · rfl
  · dsimp only
    simp only [pcallOf]
    rcases codec.dec emsg with _ | (⟨asker, v⟩ | ⟨v, b, cert⟩ | cert)
    · rfl
    · dsimp only
      split_ifs
      · simp only [interpretNode]
        rcases m.store.get? v with _ | b <;>
          rcases m.certs.get? v with _ | ⟨c, x⟩ <;> rfl
      · rfl
    · dsimp only
      split_ifs
      · split
        · split_ifs <;> rfl
        · rfl
      · rfl
    · dsimp only

theorem sendCommit_snd {Env : Type}
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (m : ChainStateImplementation.Node)
    (sys : NodeRuntime.Procedures Env LazySignature) (env : Env) (time : Time) :
    (ChainStateImplementation.sendCommit codec m sys env time).2 =
      match AbstractChainState.pushDue m.params.duration (interpretNode m)
          time with
      | some c => RuntimeLibrary.transmitAll sys.transmit env
          (codec.enc (.commitCert c)) [] m.params.size
      | none => env := by
  unfold ChainStateImplementation.sendCommit AbstractChainState.pushDue
  rcases h : m.commitQC with _ | ⟨c, v⟩
  · simp only [interpretNode, h]
  · rcases hp : m.pushed with _ | t
    · simp only [interpretNode, h, hp]
      try rfl
    · by_cases hlt : t + m.params.duration < time
      · simp only [interpretNode, h, hp, hlt, decide_true, ↓reduceIte]
        try rfl
      · simp only [interpretNode, h, hp, hlt, decide_false, Bool.false_eq_true,
          ↓reduceIte]

theorem sendFetch_snd {Env : Type}
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (m : ChainStateImplementation.Node)
    (sys : NodeRuntime.Procedures Env LazySignature) (env : Env) (time : Time) :
    (ChainStateImplementation.sendFetch codec m sys env time).2 =
      match AbstractChainState.fetchDue m.params.duration (interpretNode m)
          time with
      | some v => RuntimeLibrary.transmitAll sys.transmit env
          (codec.enc (.fetch m.params.id v)) [] m.params.size
      | none => env := by
  unfold ChainStateImplementation.sendFetch AbstractChainState.fetchDue
  rw [missing_interpret]
  have hf : (interpretNode m).fetching = m.fetching := rfl
  rw [hf]
  rcases AbstractChainState.missing (interpretNode m) with _ | v
  · rfl
  · dsimp only
    rcases m.fetching with _ | ⟨v', t'⟩
    · rfl
    · dsimp only
      by_cases hd : ((v' != v) || decide (t' + m.params.duration < time)) =
          true
      · simp only [hd, ↓reduceIte]
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]

theorem handleHelper_snd {Env : Type}
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (n : ChainStateImplementation.Node)
    (rt : NodeRuntime.Input Env ChainStateAPI.Context LazySignature) :
    (ChainStateImplementation.handleHelper codec n rt).2 =
      match rt.evt with
      | .timeout t =>
        if interpretNode n = AbstractChainState.initNode then rt.env
        else
          let env1 := match AbstractChainState.fetchDue n.params.duration
              (AbstractChainState.timeoutNode (interpretNode n) rt.ctx
                (if t > n.time then t else n.time))
              (if t > n.time then t else n.time) with
          | some v => RuntimeLibrary.transmitAll rt.sys.transmit rt.env
              (codec.enc (.fetch n.params.id v)) [] n.params.size
          | none => rt.env
        let pre := AbstractChainState.timeoutNode (interpretNode n) rt.ctx
          (if t > n.time then t else n.time)
        match AbstractChainState.pushDue n.params.duration
            (AbstractChainState.fetchedNode n.params.duration pre
              (if t > n.time then t else n.time))
            (if t > n.time then t else n.time) with
        | some c => RuntimeLibrary.transmitAll rt.sys.transmit env1
            (codec.enc (.commitCert c)) [] n.params.size
        | none => env1
      | _ =>
        match AbstractChainState.answerOf (pcallOf codec) n.params.size
            (AbstractChainState.applyContext (interpretNode n) rt.ctx)
            rt.evt with
        | some (a, v, b, c) =>
          rt.sys.transmit rt.env a (codec.enc (.block v b c)) []
        | none => rt.env := by
  have hctx : ∀ t f, interpretNode
      { ChainStateImplementation.applyContext n rt.ctx with
        time := t, frontier := f } =
      { AbstractChainState.applyContext (interpretNode n) rt.ctx with
        time := t, frontier := f } := by
    intro t f
    rw [← applyContext_interpret]
    rfl
  rcases rt with ⟨sys, env, ctx, evt⟩
  rcases evt with _ | t | ⟨emsg, esigs⟩
  · simp only [ChainStateImplementation.handleHelper,
      ChainStateImplementation.handleStep]
    simp only at hctx
    rw [applyMessage_snd, hctx, answerOf_with, applyContext_params]
  · simp only [ChainStateImplementation.handleHelper]
    by_cases he : interpretNode n = AbstractChainState.initNode
    · have : ChainStateImplementation.empty n.params n = true :=
        (empty_iff n).2 he
      simp only [this, ↓reduceIte, he]
    · have : ChainStateImplementation.empty n.params n = false := by
        cases h : ChainStateImplementation.empty n.params n
        · rfl
        · exact absurd ((empty_iff n).1 h) he
      simp only [this, Bool.false_eq_true, ↓reduceIte, he]
      simp only [ChainStateImplementation.handleStep]
      have hnd : ChainStateImplementation.nowDecidedOf n (Event.timeout t)
          (ctx.committed ()) = none := rfl
      have ham : ∀ m, ChainStateImplementation.applyMessage codec m
          ⟨sys, env, ctx, .timeout t⟩ = (m, env) := fun _ => rfl
      simp only [hnd, ham, ite_self, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte]
      have key : ∀ p : ChainStateImplementation.Node × Env,
          (match p with
            | (a, b) => ChainStateImplementation.sendCommit codec a sys b
                (if t > n.time then t else n.time)) =
          ChainStateImplementation.sendCommit codec p.1 sys p.2
            (if t > n.time then t else n.time) := fun p => rfl
      rw [sendCommit_snd, sendFetch_snd, sendFetch_interpret,
        (sendFetch_keeps codec _ sys env _).1]
      simp only at hctx
      rw [retarget_interpret, retarget_params, hctx, applyContext_params]
      have hf := AbstractChainState.applyContext_frontier (interpretNode n) ctx
      have : AbstractChainState.retarget
          ({ AbstractChainState.applyContext (interpretNode n) ctx with
          time := (if t > n.time then t else n.time),
          frontier := n.frontier } : AbstractChainState.Node) =
          AbstractChainState.timeoutNode (interpretNode n) ctx
            (if t > n.time then t else n.time) := by
        simp only [AbstractChainState.timeoutNode]
        rw [show n.frontier = (interpretNode n).frontier from rfl, ← hf]
      rw [this]
      try rfl
  · simp only [ChainStateImplementation.handleHelper,
      ChainStateImplementation.handleStep]
    simp only at hctx
    by_cases hd : (codec.dec emsg).isSome = true <;>
      simp only [hd, Bool.false_eq_true, ↓reduceIte] <;>
      rw [applyMessage_snd, hctx, answerOf_with, applyContext_params]

theorem nodeTransmit_adds (d : Runtime.Directory.Indexed) :
    TransmitAdds (EnumeratedNetwork.nodeTransmit d) := by
  rw [← EnumeratedNetwork.transmitter_transmit]
  exact EnumeratedNetwork.transmitter_union d

theorem transmitMessages_nodeTransmit {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members) (d : Runtime.Directory.Indexed)
    (hd : (crypto.directory addr) = d.dir) (a : NodeID) (ha : a < d.size)
    (msg : Runtime.Message) (src time : Nat) :
    EnumeratedNetwork.transmitMessages crypto addr
      (EnumeratedNetwork.nodeTransmit d ∅ a msg []) src time =
      {⟨time, a, src, msg, []⟩} := by
  rw [EnumeratedNetwork.nodeTransmit_of_lt ha]
  simp only [EnumeratedNetwork.transmit, Finset.empty_union]
  exact EnumeratedNetwork.transmitMessages_address! crypto addr d hd ha msg [] src
    time

theorem transmitMessages_union {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (a b : Buffer) (src time : Nat) :
    EnumeratedNetwork.transmitMessages crypto addr (a ∪ b) src time =
      EnumeratedNetwork.transmitMessages crypto addr a src time ∪
        EnumeratedNetwork.transmitMessages crypto addr b src time := by
  ext e
  simp only [EnumeratedNetwork.transmitMessages, Finset.mem_biUnion,
    Finset.mem_union]
  constructor
  · rintro ⟨x, hx | hx, he⟩
    · exact Or.inl ⟨x, hx, he⟩
    · exact Or.inr ⟨x, hx, he⟩
  · rintro (⟨x, hx, he⟩ | ⟨x, hx, he⟩)
    · exact ⟨x, Or.inl hx, he⟩
    · exact ⟨x, Or.inr hx, he⟩

theorem transmitMessages_empty {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (src time : Nat) :
    EnumeratedNetwork.transmitMessages crypto addr ∅ src time = ∅ := by
  simp [EnumeratedNetwork.transmitMessages]

theorem transmitMessages_transmitAll {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members) (d : Runtime.Directory.Indexed)
    (hd : (crypto.directory addr) = d.dir) (msg : Runtime.Message) (src time : Nat) :
    ∀ k, k ≤ d.size →
      EnumeratedNetwork.transmitMessages crypto addr
        (RuntimeLibrary.transmitAll (EnumeratedNetwork.nodeTransmit d) ∅ msg []
          k) src time =
        (Finset.range k).image (fun i => ⟨time, i, src, msg, []⟩) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [RuntimeLibrary.transmitAll, transmitMessages_empty]
  | succ k ih =>
    intro hk
    have hk1 : k ≤ d.size := Nat.le_of_succ_le hk
    have hk2 : k < d.size := hk
    rw [transmitAll_succ, transmitAll_union_of (nodeTransmit_adds d),
      transmitMessages_union, ih hk1,
      transmitMessages_nodeTransmit crypto addr d hd k hk2,
      Finset.range_add_one, Finset.image_insert, Finset.insert_eq]

theorem decode_encode {codec : Codec.Bytes ChainStateImplementation.Message}
    (hcodec : Codec.Invertible codec) (m : ChainStateImplementation.Message) :
    codec.dec (codec.enc m) = some m := by
  have := hcodec m
  simpa [Codec.invertibleFor] using this

theorem enc_inj {codec : Codec.Bytes ChainStateImplementation.Message}
    (hcodec : Codec.Invertible codec) {m m' : ChainStateImplementation.Message}
    (h : codec.enc m = codec.enc m') : m = m' := by
  have h1 := decode_encode hcodec m
  rw [h, decode_encode hcodec m'] at h1
  exact (Option.some.inj h1).symm

def deliveredOf {Nonce : Type} (tr : ChainNetwork.Transition Nonce) :
    Option EnumeratedNetwork.MessageEvent :=
  match tr with
  | .local_ dest _ (.message created src msg presigs) =>
    some ⟨created, dest, src, msg, EnumeratedNetwork.presigsMessages presigs⟩
  | _ => none

theorem schedHandle_fields {Nonce : Type} (sched : EnumeratedNetwork.Schedule)
    (tr : ChainNetwork.Transition Nonce) :
    (EnumeratedNetwork.schedHandle sched tr).pendingm =
      (match deliveredOf tr with
        | some e => sched.pendingm \ {e}
        | none => sched.pendingm) ∧
    (EnumeratedNetwork.schedHandle sched tr).stable = sched.stable ∧
    (EnumeratedNetwork.schedHandle sched tr).time = sched.time ∧
    (EnumeratedNetwork.schedHandle sched tr).delay = sched.delay := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · simp [EnumeratedNetwork.schedHandle, deliveredOf]
  · cases l with
    | message created src msg presigs =>
      simp [EnumeratedNetwork.schedHandle, deliveredOf]
    | timeout t =>
      simp only [EnumeratedNetwork.schedHandle, deliveredOf]
      split_ifs <;> simp
    | interrupt => simp [EnumeratedNetwork.schedHandle, deliveredOf]

theorem schedTransmit_fields {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (sched : EnumeratedNetwork.Schedule) (transmits : Buffer) (src : Nat) :
    (EnumeratedNetwork.schedTransmit crypto addr sched transmits src).pendingm =
      (if sched.stable = true then
        sched.pendingm ∪
          EnumeratedNetwork.transmitMessages crypto addr transmits src sched.time
      else sched.pendingm) ∧
    (EnumeratedNetwork.schedTransmit crypto addr sched transmits src).stable =
      sched.stable ∧
    (EnumeratedNetwork.schedTransmit crypto addr sched transmits src).time =
      sched.time ∧
    (EnumeratedNetwork.schedTransmit crypto addr sched transmits src).delay =
      sched.delay ∧
    (EnumeratedNetwork.schedTransmit crypto addr sched transmits src).donet =
      sched.donet := by
  unfold EnumeratedNetwork.schedTransmit
  split_ifs <;> simp_all

noncomputable def sentOf {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce) (dest : Nat)
    (ctx : ChainStateAPI.Context) : Finset EnumeratedNetwork.MessageEvent :=
  EnumeratedNetwork.transmitMessages crypto addr
    (ChainStateImplementation.handleHelper codec st.nodes[dest]!.get!
      (stepRt crypto st tr dest ctx)).2 dest st.sched.time

theorem mem_pending_next {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce)
    (e : EnumeratedNetwork.MessageEvent) :
    e ∈ (nextOf crypto addr codec st tr).sched.pendingm ↔
      (e ∈ st.sched.pendingm ∧ deliveredOf tr ≠ some e) ∨
      (∃ dest ctx l, tr = .local_ dest ctx l ∧
        EnumeratedNetwork.TransitionOk st tr ∧ st.sched.stable = true ∧
        e ∈ sentOf crypto addr codec st tr dest ctx) := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · rw [(nextOf_global crypto addr codec st g).2.1]
    simp [deliveredOf]
  · by_cases hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : ChainNetwork.Transition Nonce)
    · rw [(nextOf_ok crypto addr codec st dest ctx l hok).2]
      obtain ⟨h1, h2, h3, -⟩ := schedHandle_fields st.sched
        (.local_ dest ctx l : ChainNetwork.Transition Nonce)
      rw [(schedTransmit_fields crypto addr _ _ dest).1, h1, h2, h3]
      have hd : ∀ e, e ∈ (match deliveredOf
          (.local_ dest ctx l : ChainNetwork.Transition Nonce) with
          | some e => st.sched.pendingm \ {e}
          | none => st.sched.pendingm) ↔
          e ∈ st.sched.pendingm ∧ deliveredOf
            (.local_ dest ctx l : ChainNetwork.Transition Nonce) ≠ some e := by
        intro e
        cases deliveredOf (.local_ dest ctx l : ChainNetwork.Transition Nonce)
        · simp
        · simp [eq_comm]
      split_ifs with hs
      · rw [Finset.mem_union, hd]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr ⟨dest, ctx, l, rfl, hok, hs, h⟩
        · rintro (h | ⟨d', c', l', htr, -, -, h⟩)
          · exact Or.inl h
          · cases htr; exact Or.inr h
      · rw [hd]
        constructor
        · exact Or.inl
        · rintro (h | ⟨-, -, -, -, -, h, -⟩)
          · exact h
          · exact absurd h hs
    · have hn := nextOf_not_ok crypto addr codec st _ hok
      have hr : ¬ ∃ d' c' l', (.local_ dest ctx l : ChainNetwork.Transition
          Nonce) = .local_ d' c' l' ∧
          EnumeratedNetwork.TransitionOk st
            (.local_ dest ctx l : ChainNetwork.Transition Nonce) ∧
          st.sched.stable = true ∧
          e ∈ sentOf crypto addr codec st (.local_ dest ctx l) d' c' :=
        fun ⟨_, _, _, _, h, _⟩ => hok h
      simp only [hr, or_false]
      rw [hn.2]
      cases l with
      | message created src msg presigs =>
        simp only
        rw [(schedHandle_fields st.sched _).1]
        simp [deliveredOf, eq_comm]
      | timeout t =>
        simp only
        rw [(schedHandle_fields st.sched _).1]
        simp [deliveredOf]
      | interrupt => simp [deliveredOf]

theorem nextOf_local_time {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (dest : Nat) (ctx : ChainStateAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    (nextOf crypto addr codec st (.local_ dest ctx l)).sched.time = st.sched.time ∧
      (nextOf crypto addr codec st (.local_ dest ctx l)).sched.delay =
        st.sched.delay := by
  obtain ⟨-, -, h3, h4⟩ := schedHandle_fields st.sched
    (.local_ dest ctx l : ChainNetwork.Transition Nonce)
  by_cases hok : EnumeratedNetwork.TransitionOk st
      (.local_ dest ctx l : ChainNetwork.Transition Nonce)
  · rw [(nextOf_ok crypto addr codec st dest ctx l hok).2]
    obtain ⟨-, -, g3, g4, -⟩ := schedTransmit_fields crypto addr
      (EnumeratedNetwork.schedHandle st.sched
        (.local_ dest ctx l : ChainNetwork.Transition Nonce)) _ dest
    rw [g3, g4, h3, h4]
    exact ⟨rfl, rfl⟩
  · rw [(nextOf_not_ok crypto addr codec st _ hok).2]
    cases l <;> simp [h3, h4]

theorem nextOf_delay {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce) :
    (nextOf crypto addr codec st tr).sched.delay = st.sched.delay := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact (nextOf_global crypto addr codec st g).2.2.2
  · exact (nextOf_local_time crypto addr codec st dest ctx l).2

theorem answerOf_lt {pcall : AbstractChainState.PrivateCall} {size : NodeID}
    {node : AbstractChainState.Node} {evt : Event}
    {k : NodeID × View × HotStuffBlock.Block × ValueCertificate}
    (h : AbstractChainState.answerOf pcall size node evt = some k) :
    k.1 < size := by
  unfold AbstractChainState.answerOf at h
  split at h
  · split at h
    · split_ifs at h with hl
      · split at h
        · cases h; exact hl
        · cases h
    · cases h
  · cases h

theorem sentOf_eq {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (dest : Nat) (ctx : ChainStateAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (n : ChainStateImplementation.Node) (hn : st.nodes[dest]! = some n)
    (hni : NodeInvar crypto addr cparams st dest n) :
    sentOf crypto addr codec st (.local_ dest ctx l) dest ctx =
      match l with
      | .timeout t =>
        if interpretNode n = AbstractChainState.initNode then ∅
        else
          (match AbstractChainState.fetchDue n.params.duration
              (AbstractChainState.timeoutNode (interpretNode n) ctx
                (if t > n.time then t else n.time))
              (if t > n.time then t else n.time) with
          | some v => (Finset.range st.nodes.length).image (fun i =>
              ⟨st.sched.time, i, dest, codec.enc (.fetch dest v), []⟩)
          | none => ∅) ∪
          (match AbstractChainState.pushDue n.params.duration
              (AbstractChainState.fetchedNode n.params.duration
                (AbstractChainState.timeoutNode (interpretNode n) ctx
                  (if t > n.time then t else n.time))
                (if t > n.time then t else n.time))
              (if t > n.time then t else n.time) with
          | some c => (Finset.range st.nodes.length).image (fun i =>
              ⟨st.sched.time, i, dest, codec.enc (.commitCert c), []⟩)
          | none => ∅)
      | _ =>
        match AbstractChainState.answerOf (pcallOf codec) st.nodes.length
            (AbstractChainState.applyContext (interpretNode n) ctx)
            (EnumeratedNetwork.transitionEvent crypto
              (.local_ dest ctx l : ChainNetwork.Transition Nonce)) with
        | some (a, v, b, c) =>
          {⟨st.sched.time, a, dest, codec.enc (.block v b c), []⟩}
        | none => ∅ := by
  obtain ⟨hpub, hsz, hid, hdir, -⟩ := hni
  have hg : st.nodes[dest]!.get! = n := by rw [hn]; rfl
  obtain ⟨hc, he, henv⟩ := stepRt_ctx_evt crypto st
    (.local_ dest ctx l : ChainNetwork.Transition Nonce) dest ctx
  have ht := stepRt_transmit crypto addr st
    (.local_ dest ctx l : ChainNetwork.Transition Nonce) dest ctx
    (by rw [hg]; exact hdir) (by rw [hg]; exact hsz)
  rw [hg] at ht
  have hd : (crypto.directory addr) = n.params.dir.dir := hdir.symm
  unfold sentOf
  rw [hg, handleHelper_snd, hc, he, henv, ht]
  cases l with
  | timeout t =>
    simp only [EnumeratedNetwork.transitionEvent]
    by_cases hi : interpretNode n = AbstractChainState.initNode
    · simp only [hi, ↓reduceIte]
      exact transmitMessages_empty crypto addr _ _
    · simp only [hi, ↓reduceIte]
      have hsz' : n.params.dir.size = st.nodes.length := hsz
      have hA := nodeTransmit_adds n.params.dir
      have hU : ∀ a b : Buffer, EnumeratedNetwork.transmitMessages crypto addr
          (a ∪ b) dest st.sched.time =
          EnumeratedNetwork.transmitMessages crypto addr a dest st.sched.time ∪
          EnumeratedNetwork.transmitMessages crypto addr b dest st.sched.time :=
        fun a b => by
          simp only [EnumeratedNetwork.transmitMessages, Finset.union_biUnion]
      split <;> split <;>
        (try rw [transmitAll_union_of hA (RuntimeLibrary.transmitAll _ ∅ _ _ _)]) <;>
        simp only [hU, transmitMessages_empty, Finset.empty_union,
          Finset.union_empty] <;>
        (try rw [hid]) <;>
        simp only [transmitMessages_transmitAll crypto addr n.params.dir hd _ _ _
          n.params.dir.size (le_refl _),
          transmitMessages_transmitAll crypto addr n.params.dir hd _ _ _
          st.nodes.length (le_of_eq hsz'.symm), hsz']
  | interrupt =>
    simp only [EnumeratedNetwork.transitionEvent, AbstractChainState.answerOf]
    exact transmitMessages_empty crypto addr _ _
  | message created src msg presigs =>
    rw [hsz]
    rcases hans : AbstractChainState.answerOf (pcallOf codec) st.nodes.length
      (AbstractChainState.applyContext (interpretNode n) ctx)
      (EnumeratedNetwork.transitionEvent crypto
        (.local_ dest ctx (.message created src msg presigs) :
          ChainNetwork.Transition Nonce)) with _ | ⟨a, v, b, c⟩
    · exact transmitMessages_empty crypto addr _ _
    · have hlt : a < n.params.dir.size := by
        have := answerOf_lt hans
        rw [← hsz] at this
        exact this
      exact transmitMessages_nodeTransmit crypto addr n.params.dir hd a hlt _ _ _

theorem absState_honest_isSome
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (i : Nat) :
    (∃ node, HonestNode (absState codec cparams st).nodes i node) ↔
      st.nodes[i]!.isSome = true := by
  rw [absState_honest_iff, honestNode_iff_guard]
  exact ⟨fun h => h.2, fun h => ⟨isSome_lt h, h⟩⟩

theorem absState_get!
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (i : Nat) (n : ChainStateImplementation.Node)
    (hn : st.nodes[i]! = some n) :
    (absState codec cparams st).nodes[i]!.get! = interpretNode n := by
  rw [absState_getElem!, hn]; rfl

theorem absState_length
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) :
    (absState codec cparams st).nodes.length = st.nodes.length := by
  rw [absState_nodes]; simp

theorem sendsFetch_iff {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (dest : Nat) (ctx : ChainStateAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (n : ChainStateImplementation.Node) (hn : st.nodes[dest]! = some n)
    (hpub : n.params.toPublicParameters = interpretParams cparams)
    (k : NodeID × NodeID × View) :
    AbstractChainState.SendsFetch (absState codec cparams st)
        (absTransition crypto addr codec cparams st (.local_ dest ctx l)) k ↔
      ∃ t, l = .timeout t ∧ k.1 = dest ∧ k.2.1 < st.nodes.length ∧
        t ≤ st.sched.time ∧ interpretNode n ≠ AbstractChainState.initNode ∧
        AbstractChainState.fetchDue n.params.duration
          (AbstractChainState.timeoutNode (interpretNode n) ctx
            (if t > n.time then t else n.time))
          (if t > n.time then t else n.time) = some k.2.2 := by
  have hdur : (absState codec cparams st).extra.params.duration =
      n.params.duration := by
    show (interpretParams cparams).duration = _
    rw [← hpub]
  simp only [AbstractChainState.SendsFetch, filterTransition_local]
  cases l with
  | timeout t =>
    dsimp only
    rw [absState_get! codec cparams st dest n hn, absState_length, hdur]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨t, rfl, h1, h2, h3, h4, h5⟩
    · rintro ⟨t', ht, h1, h2, h3, h4, h5⟩
      cases ht
      exact ⟨h1, h2, h3, h4, h5⟩
  | interrupt => simp
  | message created src msg presigs => simp

theorem sendsBlock_iff {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (dest : Nat) (ctx : ChainStateAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (n : ChainStateImplementation.Node) (hn : st.nodes[dest]! = some n)
    (k : NodeID × View × HotStuffBlock.Block × ValueCertificate) :
    AbstractChainState.SendsBlock crypto (absState codec cparams st)
        (absTransition crypto addr codec cparams st (.local_ dest ctx l))
        (pcallOf codec) k ↔
      (∃ created src msg presigs, l = .message created src msg presigs) ∧
      AbstractChainState.answerOf (pcallOf codec) st.nodes.length
        (AbstractChainState.applyContext (interpretNode n) ctx)
        (EnumeratedNetwork.transitionEvent crypto
          (.local_ dest ctx l : ChainNetwork.Transition Nonce)) = some k := by
  simp only [AbstractChainState.SendsBlock, filterTransition_local]
  cases l with
  | message created src msg presigs =>
    dsimp only
    rw [absState_get! codec cparams st dest n hn, absState_length]
    simp only [AbstractChainState.stepNode, answerOf_with]
    exact ⟨fun h => ⟨⟨_, _, _, _, rfl⟩, h⟩, fun h => h.2⟩
  | interrupt => simp
  | timeout t => simp

theorem witnessed_eq {K : Type} (w : K → Option Time) (k : K)
    (time delay : Time)
    (h : ∀ t, w k = some t → time ≤ t + 1 ∧ t ≤ time + delay) :
    AbstractChainState.witnessed w k time delay = w k := by
  unfold AbstractChainState.witnessed
  rcases hw : w k with _ | t
  · rfl
  · simp only [h t hw, and_self, ↓reduceIte]

theorem fetchreach_next {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (dest : Nat) (ctx : ChainStateAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hcodec : Codec.Invertible codec) (hinv : Invar crypto addr codec cparams st)
    (n : ChainStateImplementation.Node) (hn : st.nodes[dest]! = some n)
    (k : NodeID × NodeID × View) :
    interpretFetchreach codec (nextOf crypto addr codec st (.local_ dest ctx l)) k =
      AbstractChainState.fetchreachAt (pcallOf codec) crypto
        (absState codec cparams st)
        (absTransition crypto addr codec cparams st (.local_ dest ctx l)) k := by
  have hni := hinv.1 dest n (honestNode_iff_getElem!.2 hn)
  have hiso := next_is_some crypto addr codec st
    (.local_ dest ctx l : ChainNetwork.Transition Nonce)
  obtain ⟨htime, hdelay⟩ := nextOf_local_time crypto addr codec st dest ctx l
  have hs : st.nodes[dest]!.isSome = true := by rw [hn]; rfl
  have hdl : dest < st.nodes.length := isSome_lt hs
  have hkeep : (∀ e,
        e ∈ (nextOf crypto addr codec st (.local_ dest ctx l)).sched.pendingm →
        e.dest = k.2.1 → e.src = k.1 → e.msg = codec.enc (.fetch k.1 k.2.2) →
        e ∈ st.sched.pendingm) →
      (∀ e, e ∈ st.sched.pendingm → e.dest = k.2.1 → e.src = k.1 →
        e.msg = codec.enc (.fetch k.1 k.2.2) →
        e ∈ (nextOf crypto addr codec st (.local_ dest ctx l)).sched.pendingm) →
      interpretFetchreach codec
          (nextOf crypto addr codec st (.local_ dest ctx l)) k =
        interpretFetchreach codec st k := by
    intro h1 h2
    unfold interpretFetchreach
    rw [hiso, hiso, hdelay]
    split_ifs
    · congr 1
      ext e
      simp only [pendingFetches, Finset.mem_filter]
      exact ⟨fun ⟨he, a, b, c⟩ => ⟨h1 e he a b c, a, b, c⟩,
        fun ⟨he, a, b, c⟩ => ⟨h2 e he a b c, a, b, c⟩⟩
    · rfl
  unfold AbstractChainState.fetchreachAt
  simp only [absState_honest_isSome]
  by_cases hH : st.nodes[k.2.1]!.isSome = true
  swap
  · simp only [hH, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
    unfold interpretFetchreach
    rw [hiso, hiso]
    simp only [hH, and_false, Bool.false_eq_true, ↓reduceIte]
  simp only [hH, not_true_eq_false, ↓reduceIte]
  split_ifs with hD hS
  · show _ = AbstractChainState.witnessed (interpretFetchreach codec
      (nextOf crypto addr codec st (.local_ dest ctx l))) k _ _
    rw [witnessed_eq]
    intro t ht
    have hw := interpretFetchreach_window _ codec
      (invar_next crypto addr codec cparams st _ hinv).2.2 k t ht
    rw [htime, hdelay] at hw
    exact hw
  all_goals
    have hdel : ∀ e, e ∈ st.sched.pendingm → e.dest = k.2.1 →
        e.msg = codec.enc (.fetch k.1 k.2.2) →
        deliveredOf (.local_ dest ctx l : ChainNetwork.Transition Nonce) ≠
          some e := by
      intro e _ hd hm hdl'
      apply hD
      cases l with
      | message created src msg presigs =>
        simp only [deliveredOf, Option.some.injEq] at hdl'
        subst hdl'
        simp only [filterTransition_local] at hd hm ⊢
        refine ⟨hd, ?_⟩
        simp only [EnumeratedNetwork.transitionEvent, pcallOf]
        rw [hm, decode_encode hcodec]
      | timeout t => simp [deliveredOf] at hdl'
      | interrupt => simp [deliveredOf] at hdl'
  · obtain ⟨hst, hsf⟩ := hS
    obtain ⟨t, rfl, hk1, hk2, ht, hni0, hdue⟩ :=
      (sendsFetch_iff crypto addr codec cparams st dest ctx _ n hn hni.1 k).1 hsf
    have hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx (.timeout t) : ChainNetwork.Transition Nonce) :=
      ⟨hdl, hs, ht⟩
    have hsent := sentOf_eq crypto addr codec cparams st dest ctx (.timeout t) n hn
      hni
    simp only [hni0, ↓reduceIte, hdue] at hsent
    have hA : st.nodes[k.1]!.isSome = true := by rw [hk1]; exact hs
    show interpretFetchreach codec _ k =
      some (AbstractChainState.rearm (interpretFetchreach codec st k)
        (st.sched.time + st.sched.delay))
    unfold interpretFetchreach
    rw [hiso, hiso, hdelay]
    simp only [hA, hH, and_self, ↓reduceIte]
    rw [← earliest_union _ {⟨st.sched.time, k.2.1, dest,
      codec.enc (.fetch dest k.2.2), []⟩} _ _ (Finset.singleton_nonempty _)
      (by simp)]
    congr 1
    ext e
    simp only [pendingFetches, Finset.mem_filter, Finset.mem_union,
      Finset.mem_singleton, mem_pending_next]
    constructor
    · rintro ⟨(⟨he, -⟩ | ⟨d', c', l', htr, -, -, he⟩), a, b, c⟩
      · exact Or.inl ⟨he, a, b, c⟩
      · cases htr
        rw [hsent] at he
        rcases Finset.mem_union.1 he with he | he
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
          simp only at a b c ⊢
          subst a
          exact Or.inr rfl
        · exfalso
          split at he
          · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
            have hx := enc_inj hcodec c
            simp at hx
          · simp at he
    · rintro (⟨he, a, b, c⟩ | rfl)
      · exact ⟨Or.inl ⟨he, by simp [deliveredOf]⟩, a, b, c⟩
      · refine ⟨Or.inr ⟨dest, ctx, _, rfl, hok, hst, ?_⟩, rfl, hk1.symm, ?_⟩
        · rw [hsent]
          exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨k.2.1,
            Finset.mem_range.2 (isSome_lt hH), rfl⟩)
        · simp only [hk1]
  · show _ = interpretFetchreach codec st k
    apply hkeep
    · intro e he hd hsrc hm
      rcases (mem_pending_next crypto addr codec st _ e).1 he with
        ⟨he', -⟩ | ⟨d', c', l', htr, hok, hst, hsent⟩
      · exact he'
      · cases htr
        exfalso
        rw [sentOf_eq crypto addr codec cparams st dest ctx l n hn hni] at hsent
        cases l with
        | timeout t =>
          simp only at hsent
          by_cases hi : interpretNode n = AbstractChainState.initNode
          · simp [hi] at hsent
          · simp only [hi, ↓reduceIte] at hsent
            split at hsent
            · rename_i v hv
              rcases Finset.mem_union.1 hsent with hsent | hsent
              · obtain ⟨i, hi', rfl⟩ := Finset.mem_image.1 hsent
                simp only at hd hsrc hm
                have hm' := enc_inj hcodec hm
                simp only [ChainStateImplementation.Message.fetch.injEq] at hm'
                obtain ⟨h1, h2⟩ := hm'
                apply hS
                refine ⟨hst, (sendsFetch_iff crypto addr codec cparams st dest ctx _ n
                  hn hni.1 k).2 ⟨t, rfl, h1.symm, ?_, hok.2.2, hi, h2 ▸ hv⟩⟩
                rw [← hd]; exact Finset.mem_range.1 hi'
              · split at hsent
                · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hsent
                  have hx := enc_inj hcodec hm
                  simp at hx
                · simp at hsent
            · rcases Finset.mem_union.1 hsent with hsent | hsent
              · simp at hsent
              · split at hsent
                · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hsent
                  have hx := enc_inj hcodec hm
                  simp at hx
                · simp at hsent
        | interrupt =>
          simp only [EnumeratedNetwork.transitionEvent,
            AbstractChainState.answerOf] at hsent
          simp at hsent
        | message created src msg presigs =>
          simp only at hsent
          split at hsent
          · simp only [Finset.mem_singleton] at hsent
            subst hsent
            simp only at hm
            have := enc_inj hcodec hm
            cases this
          · simp at hsent
    · intro e he hd _ hm
      exact (mem_pending_next crypto addr codec st _ e).2
        (Or.inl ⟨he, hdel e he hd hm⟩)

theorem blockreach_next {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (dest : Nat) (ctx : ChainStateAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hcodec : Codec.Invertible codec) (hinv : Invar crypto addr codec cparams st)
    (n : ChainStateImplementation.Node) (hn : st.nodes[dest]! = some n)
    (k : NodeID × View × HotStuffBlock.Block × ValueCertificate) :
    interpretBlockreach codec (nextOf crypto addr codec st (.local_ dest ctx l)) k =
      AbstractChainState.blockreachAt (pcallOf codec) crypto
        (absState codec cparams st)
        (absTransition crypto addr codec cparams st (.local_ dest ctx l)) k := by
  have hni := hinv.1 dest n (honestNode_iff_getElem!.2 hn)
  have hiso := next_is_some crypto addr codec st
    (.local_ dest ctx l : ChainNetwork.Transition Nonce)
  obtain ⟨htime, hdelay⟩ := nextOf_local_time crypto addr codec st dest ctx l
  have hs : st.nodes[dest]!.isSome = true := by rw [hn]; rfl
  have hdl : dest < st.nodes.length := isSome_lt hs
  have hpb : ∀ e, e ∈ pendingBlocks codec
      (nextOf crypto addr codec st (.local_ dest ctx l)) k ↔
      e ∈ (nextOf crypto addr codec st (.local_ dest ctx l)).sched.pendingm ∧
        e.dest = k.1 ∧ st.nodes[e.src]!.isSome = true ∧
        e.msg = codec.enc (.block k.2.1 k.2.2.1 k.2.2.2) := by
    intro e
    simp only [pendingBlocks, Finset.mem_filter, hiso]
  have hpb0 : ∀ e, e ∈ pendingBlocks codec st k ↔
      e ∈ st.sched.pendingm ∧ e.dest = k.1 ∧ st.nodes[e.src]!.isSome = true ∧
        e.msg = codec.enc (.block k.2.1 k.2.2.1 k.2.2.2) := by
    intro e
    simp only [pendingBlocks, Finset.mem_filter]
  have hkeep : (∀ e,
        e ∈ (nextOf crypto addr codec st (.local_ dest ctx l)).sched.pendingm →
        e.dest = k.1 → e.msg = codec.enc (.block k.2.1 k.2.2.1 k.2.2.2) →
        e ∈ st.sched.pendingm) →
      (∀ e, e ∈ st.sched.pendingm → e.dest = k.1 →
        e.msg = codec.enc (.block k.2.1 k.2.2.1 k.2.2.2) →
        e ∈ (nextOf crypto addr codec st (.local_ dest ctx l)).sched.pendingm) →
      interpretBlockreach codec
          (nextOf crypto addr codec st (.local_ dest ctx l)) k =
        interpretBlockreach codec st k := by
    intro h1 h2
    unfold interpretBlockreach
    rw [hiso, hdelay]
    split_ifs
    · congr 1
      ext e
      rw [hpb, hpb0]
      exact ⟨fun ⟨he, a, b, c⟩ => ⟨h1 e he a c, a, b, c⟩,
        fun ⟨he, a, b, c⟩ => ⟨h2 e he a c, a, b, c⟩⟩
    · rfl
  unfold AbstractChainState.blockreachAt
  simp only [absState_honest_isSome]
  by_cases hA : st.nodes[k.1]!.isSome = true
  swap
  · simp only [hA, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
    unfold interpretBlockreach
    rw [hiso]
    simp only [hA, Bool.false_eq_true, ↓reduceIte]
  simp only [hA, not_true_eq_false, ↓reduceIte]
  split_ifs with hD hS
  · show _ = AbstractChainState.witnessed (interpretBlockreach codec
      (nextOf crypto addr codec st (.local_ dest ctx l))) k _ _
    rw [witnessed_eq]
    intro t ht
    have hw := interpretBlockreach_window _ codec
      (invar_next crypto addr codec cparams st _ hinv).2.2 k t ht
    rw [htime, hdelay] at hw
    exact hw
  all_goals
    have hdel : ∀ e, e ∈ st.sched.pendingm → e.dest = k.1 →
        e.msg = codec.enc (.block k.2.1 k.2.2.1 k.2.2.2) →
        deliveredOf (.local_ dest ctx l : ChainNetwork.Transition Nonce) ≠
          some e := by
      intro e _ hd hm hdl'
      apply hD
      cases l with
      | message created src msg presigs =>
        simp only [deliveredOf, Option.some.injEq] at hdl'
        subst hdl'
        simp only [filterTransition_local] at hd hm ⊢
        refine ⟨hd, ?_⟩
        simp only [EnumeratedNetwork.transitionEvent, pcallOf]
        rw [hm, decode_encode hcodec]
      | timeout t => simp [deliveredOf] at hdl'
      | interrupt => simp [deliveredOf] at hdl'
  · obtain ⟨hst, hsb⟩ := hS
    obtain ⟨⟨created, src, msg, presigs, rfl⟩, hans⟩ :=
      (sendsBlock_iff crypto addr codec cparams st dest ctx _ n hn k).1 hsb
    have hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx (.message created src msg presigs) :
          ChainNetwork.Transition Nonce) := ⟨hdl, hs, trivial⟩
    have hsent := sentOf_eq crypto addr codec cparams st dest ctx
      (.message created src msg presigs) n hn hni
    simp only [hans] at hsent
    show interpretBlockreach codec _ k =
      some (AbstractChainState.rearm (interpretBlockreach codec st k)
        (st.sched.time + st.sched.delay))
    unfold interpretBlockreach
    rw [hiso, hdelay]
    simp only [hA, ↓reduceIte]
    rw [← earliest_union _ {⟨st.sched.time, k.1, dest,
      codec.enc (.block k.2.1 k.2.2.1 k.2.2.2), []⟩} _ _
      (Finset.singleton_nonempty _) (by simp)]
    congr 1
    ext e
    rw [hpb, Finset.mem_union, hpb0, Finset.mem_singleton, mem_pending_next]
    constructor
    · rintro ⟨(⟨he, -⟩ | ⟨d', c', l', htr, -, -, he⟩), a, b, c⟩
      · exact Or.inl ⟨he, a, b, c⟩
      · cases htr
        rw [hsent, Finset.mem_singleton] at he
        exact Or.inr he
    · rintro (⟨he, a, b, c⟩ | rfl)
      · exact ⟨Or.inl ⟨he, hdel e he a c⟩, a, b, c⟩
      · refine ⟨Or.inr ⟨dest, ctx, _, rfl, hok, hst, ?_⟩, rfl, hs, rfl⟩
        rw [hsent]
        exact Finset.mem_singleton_self _
  · show _ = interpretBlockreach codec st k
    apply hkeep
    · intro e he hd hm
      rcases (mem_pending_next crypto addr codec st _ e).1 he with
        ⟨he', -⟩ | ⟨d', c', l', htr, hok, hst, hsent⟩
      · exact he'
      · cases htr
        exfalso
        rw [sentOf_eq crypto addr codec cparams st dest ctx l n hn hni] at hsent
        cases l with
        | timeout t =>
          simp only at hsent
          by_cases hi : interpretNode n = AbstractChainState.initNode
          · simp [hi] at hsent
          · simp only [hi, ↓reduceIte] at hsent
            rcases Finset.mem_union.1 hsent with hsent | hsent <;>
            · split at hsent
              · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hsent
                simp only at hm
                have := enc_inj hcodec hm
                cases this
              · simp at hsent
        | interrupt =>
          simp only [EnumeratedNetwork.transitionEvent,
            AbstractChainState.answerOf] at hsent
          simp at hsent
        | message created src msg presigs =>
          simp only at hsent
          split at hsent
          · rename_i a v b c hans
            simp only [Finset.mem_singleton] at hsent
            subst hsent
            simp only at hd hm
            have hm' := enc_inj hcodec hm
            simp only [ChainStateImplementation.Message.block.injEq] at hm'
            obtain ⟨h1, h2, h3⟩ := hm'
            apply hS
            refine ⟨hst, (sendsBlock_iff crypto addr codec cparams st dest ctx _ n
              hn k).2 ⟨⟨_, _, _, _, rfl⟩, ?_⟩⟩
            rw [hans, hd, h1, h2, h3]
          · simp at hsent
    · intro e he hd hm
      exact (mem_pending_next crypto addr codec st _ e).2
        (Or.inl ⟨he, hdel e he hd hm⟩)

theorem interpretCommitreach_window (st : ChainNetwork.State)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (hp : PendingInvar st) (k : NodeID × ValueCertificate) (t : Time)
    (h : interpretCommitreach codec st k = some t) :
    st.sched.time ≤ t + 1 ∧ t ≤ st.sched.time + st.sched.delay := by
  unfold interpretCommitreach at h
  split at h
  · rename_i hh
    obtain ⟨e, he, rfl, -⟩ := (earliest_eq_some _ _ _).1 h
    simp only [pendingCommits, Finset.mem_filter] at he
    obtain ⟨hs, hc, hw⟩ := hp e he.1
    have hd := hw (by rw [he.2.1]; exact isSome_lt hh)
    constructor <;> (unfold Runtime.Time at *; omega)
  · cases h

theorem sendsCommit_iff {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (dest : Nat) (ctx : ChainStateAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (n : ChainStateImplementation.Node) (hn : st.nodes[dest]! = some n)
    (hpub : n.params.toPublicParameters = interpretParams cparams)
    (k : NodeID × ValueCertificate) :
    AbstractChainState.SendsCommit (absState codec cparams st)
        (absTransition crypto addr codec cparams st (.local_ dest ctx l)) k ↔
      ∃ t, l = .timeout t ∧ k.1 < st.nodes.length ∧
        t ≤ st.sched.time ∧ interpretNode n ≠ AbstractChainState.initNode ∧
        AbstractChainState.pushDue n.params.duration
          (AbstractChainState.fetchedNode n.params.duration
            (AbstractChainState.timeoutNode (interpretNode n) ctx
              (if t > n.time then t else n.time))
            (if t > n.time then t else n.time))
          (if t > n.time then t else n.time) = some k.2 := by
  have hdur : (absState codec cparams st).extra.params.duration =
      n.params.duration := by
    show (interpretParams cparams).duration = _
    rw [← hpub]
  have hh : ∃ n', HonestNode (absState codec cparams st).nodes dest n' :=
    (absState_honest_iff codec cparams st dest).2 ⟨n, honestNode_iff_getElem!.2 hn⟩
  simp only [AbstractChainState.SendsCommit, filterTransition_local]
  cases l with
  | timeout t =>
    dsimp only
    rw [absState_get! codec cparams st dest n hn, absState_length, hdur]
    constructor
    · rintro ⟨-, h1, h2, h3, h4⟩
      exact ⟨t, rfl, h1, h2, h3, h4⟩
    · rintro ⟨t', ht, h1, h2, h3, h4⟩
      cases ht
      exact ⟨hh, h1, h2, h3, h4⟩
  | interrupt => simp
  | message created src msg presigs => simp

theorem commitreach_next {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (dest : Nat) (ctx : ChainStateAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hcodec : Codec.Invertible codec) (hinv : Invar crypto addr codec cparams st)
    (n : ChainStateImplementation.Node) (hn : st.nodes[dest]! = some n)
    (k : NodeID × ValueCertificate) :
    interpretCommitreach codec (nextOf crypto addr codec st (.local_ dest ctx l)) k =
      AbstractChainState.commitreachAt (pcallOf codec) crypto
        (absState codec cparams st)
        (absTransition crypto addr codec cparams st (.local_ dest ctx l)) k := by
  have hni := hinv.1 dest n (honestNode_iff_getElem!.2 hn)
  have hiso := next_is_some crypto addr codec st
    (.local_ dest ctx l : ChainNetwork.Transition Nonce)
  obtain ⟨htime, hdelay⟩ := nextOf_local_time crypto addr codec st dest ctx l
  have hs : st.nodes[dest]!.isSome = true := by rw [hn]; rfl
  have hdl : dest < st.nodes.length := isSome_lt hs
  have hpb : ∀ e, e ∈ pendingCommits codec
      (nextOf crypto addr codec st (.local_ dest ctx l)) k ↔
      e ∈ (nextOf crypto addr codec st (.local_ dest ctx l)).sched.pendingm ∧
        e.dest = k.1 ∧ st.nodes[e.src]!.isSome = true ∧
        e.msg = codec.enc (.commitCert k.2) := by
    intro e
    simp only [pendingCommits, Finset.mem_filter, hiso]
  have hpb0 : ∀ e, e ∈ pendingCommits codec st k ↔
      e ∈ st.sched.pendingm ∧ e.dest = k.1 ∧ st.nodes[e.src]!.isSome = true ∧
        e.msg = codec.enc (.commitCert k.2) := by
    intro e
    simp only [pendingCommits, Finset.mem_filter]
  have hkeep : (∀ e,
        e ∈ (nextOf crypto addr codec st (.local_ dest ctx l)).sched.pendingm →
        e.dest = k.1 → e.msg = codec.enc (.commitCert k.2) →
        e ∈ st.sched.pendingm) →
      (∀ e, e ∈ st.sched.pendingm → e.dest = k.1 →
        st.nodes[e.src]!.isSome = true →
        e.msg = codec.enc (.commitCert k.2) →
        e ∈ (nextOf crypto addr codec st (.local_ dest ctx l)).sched.pendingm) →
      interpretCommitreach codec
          (nextOf crypto addr codec st (.local_ dest ctx l)) k =
        interpretCommitreach codec st k := by
    intro h1 h2
    unfold interpretCommitreach
    rw [hiso, hdelay]
    split_ifs
    · congr 1
      ext e
      rw [hpb, hpb0]
      exact ⟨fun ⟨he, a, b, c⟩ => ⟨h1 e he a c, a, b, c⟩,
        fun ⟨he, a, b, c⟩ => ⟨h2 e he a b c, a, b, c⟩⟩
    · rfl
  have hprev : ∀ e, st.nodes[k.1]!.isSome = true → e ∈ pendingCommits codec st k →
      (interpretCommitreach codec st k).isSome = true := by
    intro e hk1 he
    unfold interpretCommitreach
    split_ifs
    · cases hE : earliest (pendingCommits codec st k) st.sched.delay with
      | some _ => rfl
      | none =>
        rw [earliest_eq_none] at hE
        rw [hE] at he
        simp at he
  unfold AbstractChainState.commitreachAt
  simp only [absState_honest_isSome]
  by_cases hA : st.nodes[k.1]!.isSome = true
  swap
  · simp only [hA, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
    unfold interpretCommitreach
    rw [hiso]
    simp only [hA, Bool.false_eq_true, ↓reduceIte]
  simp only [hA, not_true_eq_false, ↓reduceIte]
  split_ifs with hD hS
  · show _ = AbstractChainState.witnessed (interpretCommitreach codec
      (nextOf crypto addr codec st (.local_ dest ctx l))) k _ _
    rw [witnessed_eq]
    intro t ht
    have hw := interpretCommitreach_window _ codec
      (invar_next crypto addr codec cparams st _ hinv).2.2 k t ht
    rw [htime, hdelay] at hw
    exact hw
  all_goals
    have hdel : ∀ e, e ∈ st.sched.pendingm → e.dest = k.1 →
        st.nodes[e.src]!.isSome = true →
        e.msg = codec.enc (.commitCert k.2) →
        deliveredOf (.local_ dest ctx l : ChainNetwork.Transition Nonce) ≠
          some e := by
      intro e he hd hsrc hm hdl'
      have hp := hprev e hA ((hpb0 e).2 ⟨he, hd, hsrc, hm⟩)
      apply hD
      cases l with
      | message created src msg presigs =>
        simp only [deliveredOf, Option.some.injEq] at hdl'
        subst hdl'
        simp only [filterTransition_local] at hd hm ⊢
        refine ⟨hd, ?_, hp⟩
        simp only [EnumeratedNetwork.transitionEvent, pcallOf]
        rw [hm, decode_encode hcodec]
      | timeout t => simp [deliveredOf] at hdl'
      | interrupt => simp [deliveredOf] at hdl'
  · obtain ⟨hst, hsc⟩ := hS
    obtain ⟨t, rfl, hk1, ht, hni0, hdue⟩ :=
      (sendsCommit_iff crypto addr codec cparams st dest ctx _ n hn hni.1 k).1 hsc
    have hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx (.timeout t) : ChainNetwork.Transition Nonce) :=
      ⟨hdl, hs, ht⟩
    have hsent := sentOf_eq crypto addr codec cparams st dest ctx (.timeout t) n hn
      hni
    simp only [hni0, ↓reduceIte, hdue] at hsent
    show interpretCommitreach codec _ k =
      some (AbstractChainState.rearm (interpretCommitreach codec st k)
        (st.sched.time + st.sched.delay))
    unfold interpretCommitreach
    rw [hiso, hdelay]
    simp only [hA, ↓reduceIte]
    rw [← earliest_union _ {⟨st.sched.time, k.1, dest,
      codec.enc (.commitCert k.2), []⟩} _ _
      (Finset.singleton_nonempty _) (by simp)]
    congr 1
    ext e
    rw [hpb, Finset.mem_union, hpb0, Finset.mem_singleton, mem_pending_next]
    constructor
    · rintro ⟨(⟨he, -⟩ | ⟨d', c', l', htr, -, -, he⟩), a, b, c⟩
      · exact Or.inl ⟨he, a, b, c⟩
      · cases htr
        rw [hsent] at he
        rcases Finset.mem_union.1 he with he | he
        · exfalso
          split at he
          · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
            have hx := enc_inj hcodec c
            cases hx
          · simp at he
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
          simp only at a ⊢
          subst a
          exact Or.inr rfl
    · rintro (⟨he, a, b, c⟩ | rfl)
      · exact ⟨Or.inl ⟨he, hdel e he a b c⟩, a, b, c⟩
      · refine ⟨Or.inr ⟨dest, ctx, _, rfl, hok, hst, ?_⟩, rfl, hs, rfl⟩
        rw [hsent]
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨k.1,
          Finset.mem_range.2 hk1, rfl⟩)
  · show _ = interpretCommitreach codec st k
    apply hkeep
    · intro e he hd hm
      rcases (mem_pending_next crypto addr codec st _ e).1 he with
        ⟨he', -⟩ | ⟨d', c', l', htr, hok, hst, hsent⟩
      · exact he'
      · cases htr
        exfalso
        rw [sentOf_eq crypto addr codec cparams st dest ctx l n hn hni] at hsent
        cases l with
        | timeout t =>
          simp only at hsent
          by_cases hi : interpretNode n = AbstractChainState.initNode
          · simp [hi] at hsent
          · simp only [hi, ↓reduceIte] at hsent
            rcases Finset.mem_union.1 hsent with hsent | hsent
            · split at hsent
              · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hsent
                simp only at hm
                have := enc_inj hcodec hm
                cases this
              · simp at hsent
            · split at hsent
              · rename_i v hv
                obtain ⟨i, hi', rfl⟩ := Finset.mem_image.1 hsent
                simp only at hd hm
                have hm' := enc_inj hcodec hm
                simp only [ChainStateImplementation.Message.commitCert.injEq] at hm'
                apply hS
                refine ⟨hst, (sendsCommit_iff crypto addr codec cparams st dest ctx _ n
                  hn hni.1 k).2 ⟨t, rfl, ?_, hok.2.2, hi, hm' ▸ hv⟩⟩
                rw [← hd]; exact Finset.mem_range.1 hi'
              · simp at hsent
        | interrupt =>
          simp only [EnumeratedNetwork.transitionEvent,
            AbstractChainState.answerOf] at hsent
          simp at hsent
        | message created src msg presigs =>
          simp only at hsent
          split at hsent
          · simp only [Finset.mem_singleton] at hsent
            subst hsent
            simp only at hm
            have := enc_inj hcodec hm
            cases this
          · simp at hsent
    · intro e he hd hsrc hm
      exact (mem_pending_next crypto addr codec st _ e).2
        (Or.inl ⟨he, hdel e he hd hsrc hm⟩)

theorem donet_next {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce) :
    (nextOf crypto addr codec st tr).sched.donet =
      match tr with
      | .local_ dest _ (.timeout t) =>
        if t ≤ st.sched.time ∧
            (dest ∉ st.sched.donet ∨ t > st.sched.donet.get! dest) then
          st.sched.donet.insert dest t
        else st.sched.donet
      | _ => st.sched.donet := by
  have hh : ∀ (dest : Nat) (ctx : ChainStateAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce),
      (EnumeratedNetwork.schedHandle st.sched
        (.local_ dest ctx l : ChainNetwork.Transition Nonce)).donet =
      match (.local_ dest ctx l : ChainNetwork.Transition Nonce) with
      | .local_ dest _ (.timeout t) =>
        if t ≤ st.sched.time ∧
            (dest ∉ st.sched.donet ∨ t > st.sched.donet.get! dest) then
          st.sched.donet.insert dest t
        else st.sched.donet
      | _ => st.sched.donet := by
    intro dest ctx l
    cases l with
    | timeout t =>
      simp only [EnumeratedNetwork.schedHandle]
      by_cases h1 : t ≤ st.sched.time
      · by_cases h2 : dest ∉ st.sched.donet ∨ t > st.sched.donet.get! dest
        · simp [h1, h2]
        · simp only [h1, h2, ↓reduceIte, true_and]
      · simp [h1]
    | _ => rfl
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact (nextOf_global crypto addr codec st g).2.2.1
  · by_cases hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : ChainNetwork.Transition Nonce)
    · rw [(nextOf_ok crypto addr codec st dest ctx l hok).2,
        (schedTransmit_fields crypto addr _ _ dest).2.2.2.2, hh]
      cases l <;> rfl
    · rw [(nextOf_not_ok crypto addr codec st _ hok).2]
      cases l with
      | timeout t => exact hh dest ctx (.timeout t)
      | message created src msg presigs =>
        exact hh dest ctx (.message created src msg presigs)
      | interrupt => rfl

theorem clocks_next {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (dest : Nat) (ctx : ChainStateAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hs : st.nodes[dest]!.isSome = true) :
    interpretClocks (nextOf crypto addr codec st (.local_ dest ctx l)) =
      AbstractChainState.nextClocks (absState codec cparams st)
        (absTransition crypto addr codec cparams st (.local_ dest ctx l)) := by
  have hiso := next_is_some crypto addr codec st
    (.local_ dest ctx l : ChainNetwork.Transition Nonce)
  have hcl : (absState codec cparams st).extra.clocks = interpretClocks st :=
    rfl
  have hfilter : ∀ (m : Dafny.Map NodeID Time),
      (m.filter (fun id => (nextOf crypto addr codec st
        (.local_ dest ctx l)).nodes[id]!.isSome)) =
      m.filter (fun id => st.nodes[id]!.isSome) := by
    intro m
    ext i
    rw [Dafny.Map.get?_filter, Dafny.Map.get?_filter, hiso]
  unfold interpretClocks
  rw [hfilter, donet_next]
  unfold AbstractChainState.nextClocks
  simp only [filterTransition_local]
  cases l with
  | timeout t =>
    dsimp only
    have hmem : dest ∈ (absState codec cparams st).extra.clocks ↔
        dest ∈ st.sched.donet := by
      rw [hcl, interpretClocks, Dafny.Map.mem_filter]
      exact ⟨fun h => h.1, fun h => ⟨h, hs⟩⟩
    have hget : ∀ h : dest ∈ (absState codec cparams st).extra.clocks,
        (absState codec cparams st).extra.clocks.get dest h =
          st.sched.donet.get! dest := by
      intro h
      have h1 := Dafny.Map.get_eq_get? _ dest h
      have h2 : (interpretClocks st).get? dest = st.sched.donet.get? dest :=
        interpretClocks_get st dest hs
      have h3 : st.sched.donet.get? dest = some
          ((absState codec cparams st).extra.clocks.get dest h) :=
        h2.symm.trans h1
      simp [Dafny.Map.get!, h3]
    have hc : (t ≤ (absState codec cparams st).time ∧
        (dest ∉ (absState codec cparams st).extra.clocks ∨
          ∃ h : dest ∈ (absState codec cparams st).extra.clocks,
            t > (absState codec cparams st).extra.clocks.get dest h)) ↔
        (t ≤ st.sched.time ∧
          (dest ∉ st.sched.donet ∨ t > st.sched.donet.get! dest)) := by
      show (t ≤ st.sched.time ∧ _) ↔ _
      constructor
      · rintro ⟨h1, h2 | ⟨h, h3⟩⟩
        · exact ⟨h1, Or.inl (fun hm => h2 (hmem.2 hm))⟩
        · exact ⟨h1, Or.inr (by rw [← hget h]; exact h3)⟩
      · rintro ⟨h1, h2 | h3⟩
        · exact ⟨h1, Or.inl (fun hm => h2 (hmem.1 hm))⟩
        · by_cases hm : dest ∈ st.sched.donet
          · exact ⟨h1, Or.inr ⟨hmem.2 hm, by rw [hget]; exact h3⟩⟩
          · exact ⟨h1, Or.inl (fun hm' => hm (hmem.1 hm'))⟩
    by_cases hC : t ≤ st.sched.time ∧
        (dest ∉ st.sched.donet ∨ t > st.sched.donet.get! dest)
    · have hC' := hc.2 hC
      simp only [hC, hC', and_self, ↓reduceIte]
      rw [hcl]
      ext i
      rw [Dafny.Map.get?_filter, Dafny.Map.get?_insert_eq,
        Dafny.Map.get?_insert_eq]
      by_cases hi : i = dest
      · subst hi; simp only [hs, ↓reduceIte]
      · simp only [hi, ↓reduceIte]
        unfold interpretClocks
        rw [Dafny.Map.get?_filter]
    · have hC' : ¬ (t ≤ (absState codec cparams st).time ∧
          (dest ∉ (absState codec cparams st).extra.clocks ∨
            ∃ h : dest ∈ (absState codec cparams st).extra.clocks,
              t > (absState codec cparams st).extra.clocks.get dest h)) :=
        fun h => hC (hc.1 h)
      simp only [hC, hC', ↓reduceIte]
      rw [hcl]
      rfl
  | interrupt => rfl
  | message created src msg presigs => rfl

theorem extra_unchanged {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce)
    (h : ∀ dest ctx l, tr = .local_ dest ctx l →
      st.nodes[dest]!.isSome = false) :
    interpretExtra codec cparams (nextOf crypto addr codec st tr) =
      interpretExtra codec cparams st := by
  have hnok : ¬ EnumeratedNetwork.TransitionOk st tr ∨
      ∃ g, tr = .global g := by
    rcases tr with g | ⟨dest, ctx, l⟩
    · exact Or.inr ⟨g, rfl⟩
    · left
      intro hok
      have := h dest ctx l rfl
      rw [hok.2.1] at this
      cases this
  have hnodes : (nextOf crypto addr codec st tr).nodes = st.nodes := by
    rcases hnok with hn | ⟨g, rfl⟩
    · exact (nextOf_not_ok crypto addr codec st tr hn).1
    · exact (nextOf_global crypto addr codec st g).1
  have hpend : ∀ e, e ∈ (nextOf crypto addr codec st tr).sched.pendingm ↔
      e ∈ st.sched.pendingm ∧ deliveredOf tr ≠ some e := by
    intro e
    rw [mem_pending_next]
    constructor
    · rintro (h' | ⟨d, c, l, rfl, hok, -, -⟩)
      · exact h'
      · rcases hnok with hn | ⟨g, hg⟩
        · exact absurd hok hn
        · cases hg
    · exact Or.inl
  have hdel : ∀ e, deliveredOf tr = some e →
      st.nodes[e.dest]!.isSome = false := by
    intro e he
    rcases tr with g | ⟨dest, ctx, l⟩
    · simp [deliveredOf] at he
    · cases l with
      | message created src msg presigs =>
        simp only [deliveredOf, Option.some.injEq] at he
        subst he
        exact h dest ctx _ rfl
      | _ => simp [deliveredOf] at he
  have hdelay := nextOf_delay crypto addr codec st tr
  have hiso : ∀ i : Nat, (nextOf crypto addr codec st tr).nodes[i]!.isSome =
      st.nodes[i]!.isSome := fun i => by rw [hnodes]
  simp only [interpretExtra, AbstractChainState.ExtraState.mk.injEq,
    true_and]
  refine ⟨?_, ?_, ?_⟩
  ·
    unfold interpretClocks
    ext i
    rw [Dafny.Map.get?_filter, Dafny.Map.get?_filter, hiso, donet_next]
    rcases tr with g | ⟨dest, ctx, l⟩
    · rfl
    · cases l with
      | timeout t =>
        dsimp only
        by_cases hi : st.nodes[i]!.isSome = true
        · have hne : i ≠ dest := by
            intro he; subst he
            rw [h i ctx _ rfl] at hi; cases hi
          simp only [hi, ↓reduceIte]
          split_ifs
          · rw [Dafny.Map.get?_insert_eq]
            simp [hne]
          · rfl
        · simp only [hi, Bool.false_eq_true, ↓reduceIte]
      | _ => rfl
  · funext k
    unfold interpretFetchreach
    rw [hiso, hiso, hdelay]
    split_ifs with hk
    · congr 1
      ext e
      simp only [pendingFetches, Finset.mem_filter, hpend]
      constructor
      · rintro ⟨⟨he, -⟩, a, b, c⟩
        exact ⟨he, a, b, c⟩
      · rintro ⟨he, a, b, c⟩
        refine ⟨⟨he, fun hd => ?_⟩, a, b, c⟩
        have := hdel e hd
        rw [a, hk.2] at this
        cases this
    · rfl
  · constructor
    · funext k
      unfold interpretBlockreach
      rw [hiso, hdelay]
      split_ifs with hk
      · congr 1
        ext e
        simp only [pendingBlocks, Finset.mem_filter, hpend, hiso]
        constructor
        · rintro ⟨⟨he, -⟩, a, b, c⟩
          exact ⟨he, a, b, c⟩
        · rintro ⟨he, a, b, c⟩
          refine ⟨⟨he, fun hd => ?_⟩, a, b, c⟩
          have := hdel e hd
          rw [a, hk] at this
          cases this
      · rfl
    · funext k
      unfold interpretCommitreach
      rw [hiso, hdelay]
      split_ifs with hk
      · congr 1
        ext e
        simp only [pendingCommits, Finset.mem_filter, hpend, hiso]
        constructor
        · rintro ⟨⟨he, -⟩, a, b, c⟩
          exact ⟨he, a, b, c⟩
        · rintro ⟨he, a, b, c⟩
          refine ⟨⟨he, fun hd => ?_⟩, a, b, c⟩
          have := hdel e hd
          rw [a, hk] at this
          cases this
      · rfl

theorem extra_next {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce)
    (hcodec : Codec.Invertible codec) (hinv : Invar crypto addr codec cparams st) :
    interpretExtra codec cparams (nextOf crypto addr codec st tr) =
      AbstractChainState.nextBase (pcallOf codec) crypto
        (absState codec cparams st)
        (absTransition crypto addr codec cparams st tr) := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · obtain ⟨g', hg⟩ := filterTransition_global (Nonce := Nonce) st g
    rw [extra_unchanged crypto addr codec cparams st _ (by
      intro _ _ _ h; cases h)]
    simp only [AbstractChainState.nextBase, hg]
    rfl
  · have hb :
        (absTransition crypto addr codec cparams st (.local_ dest ctx l)).base =
        .local_ dest ctx l := filterTransition_local st dest ctx l
    unfold AbstractChainState.nextBase
    rw [hb]
    dsimp only
    simp only [absState_honest_isSome]
    by_cases hs : st.nodes[dest]!.isSome = true
    · simp only [hs, not_true_eq_false, ↓reduceIte]
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
      simp only [interpretExtra]
      congr 1
      · exact clocks_next crypto addr codec cparams st dest ctx l hs
      · funext k
        exact fetchreach_next crypto addr codec cparams st dest ctx l hcodec hinv n
          hn k
      · funext k
        exact blockreach_next crypto addr codec cparams st dest ctx l hcodec hinv n
          hn k
      · funext k
        exact commitreach_next crypto addr codec cparams st dest ctx l hcodec hinv n
          hn k
    · simp only [hs, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
      rw [extra_unchanged crypto addr codec cparams st _ (by
        intro d c l' h; cases h; simpa using hs)]
      rfl

theorem tickOk_interpret
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State)
    (htick : EnumeratedNetwork.TickOk st.sched st.nodes.length) :
    AbstractChainState.TickOk (absState codec cparams st) := by
  intro hs
  refine ⟨?_, (deadlines_ok st codec htick).1, (deadlines_ok st codec htick).2, ?_⟩
  rotate_left
  · intro k t h
    change interpretCommitreach codec st k = some t at h
    unfold interpretCommitreach at h
    split at h
    · rename_i hh
      obtain ⟨e, he, rfl, -⟩ := (earliest_eq_some _ _ _).1 h
      simp only [pendingCommits, Finset.mem_filter] at he
      exact htick.1 e ⟨he.1, by rw [he.2.1]; exact isSome_lt hh⟩
    · cases h
  intro id node h
  obtain ⟨n, hn, -⟩ := (absState_honest codec cparams st id node).1 h
  exact clocks_ok st htick hs id hn.guard

theorem initNodes_getElem! {Parameters Node : Type}
    (init : Runtime.Initializer Parameters Node)
    (params : List (Option Parameters)) (i : Nat) :
    (EnumeratedNetwork.initNodes init params)[i]! = params[i]!.map init := by
  by_cases h : i < params.length
  · have h' : i < (EnumeratedNetwork.initNodes init params).length := by
      simpa [EnumeratedNetwork.initNodes] using h
    rw [getElem!_pos _ i h', getElem!_pos _ i h]
    simp only [EnumeratedNetwork.initNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · have h' : ¬ i < (EnumeratedNetwork.initNodes init params).length := by
      simpa [EnumeratedNetwork.initNodes] using h
    rw [getElem!_neg _ i h', getElem!_neg _ i h]
    rfl

theorem init_interpret
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State)
    (hinit : EnumeratedNetwork.Init ChainStateImplementation.init cparams st) :
    AbstractChainState.Init (absState codec cparams st) := by
  obtain ⟨⟨-, -, hpend, hdonet⟩, hnodes⟩ := hinit
  have hp : st.sched.pendingm = ∅ := Finset.card_eq_zero.1 hpend
  have hd : ∀ i, st.sched.donet.get? i = none := by
    intro i
    rw [Dafny.Map.get?_eq_none_iff, ← Dafny.Map.mem_keys]
    have : st.sched.donet.keys = ∅ := Finset.card_eq_zero.1 hdonet
    rw [this]
    exact Finset.notMem_empty i
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro id node h
    obtain ⟨n, hn, rfl⟩ := (absState_honest codec cparams st id node).1 h
    have hn' := honestNode_iff_getElem!.1 hn
    rw [hnodes, initNodes_getElem!] at hn'
    rcases hq : cparams[id]! with _ | p
    · rw [hq] at hn'; cases hn'
    · rw [hq] at hn'
      cases hn'
      exact interpretNode_init p
  · show interpretClocks st = Dafny.Map.empty
    ext i
    rw [interpretClocks, Dafny.Map.get?_filter, hd]
    simp [Dafny.Map.empty]
  · funext k
    show interpretFetchreach codec st k = none
    unfold interpretFetchreach
    split_ifs
    · rw [earliest_eq_none]
      simp [pendingFetches, hp]
    · rfl
  · constructor
    · funext k
      show interpretBlockreach codec st k = none
      unfold interpretBlockreach
      split_ifs
      · rw [earliest_eq_none]
        simp [pendingBlocks, hp]
      · rfl
    · funext k
      show interpretCommitreach codec st k = none
      unfold interpretCommitreach
      split_ifs
      · rw [earliest_eq_none]
        simp [pendingCommits, hp]
      · rfl

theorem publicAt_interpret
    (cparams : List (Option ChainStateAPI.Parameters))
    (hag : ProofBuilder.Params.Agree
      (fun p : ChainStateAPI.Parameters => p.toPublicParameters) cparams) :
    ProofBuilder.Params.PublicAt
      (fun p : ChainStateAPI.Parameters => p.toPublicParameters)
      (interpretParams cparams) cparams :=
  fun i p hp => interpretParams_eq cparams hag i p hp

theorem queryOk
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (id : NodeID) (evt : Event)
    (n : ChainStateImplementation.Node) (hn : st.nodes[id]! = some n)
    (input : ProgramQuery.Input LazySignature) (hevt : input.evt = evt) :
    AbstractChainState.QueryValid (absState codec cparams st) id evt
      (ChainStateImplementation.interface codec n input) := by
  unfold AbstractChainState.QueryValid
  rw [ifHonest_of_honestNode ((absState_honest codec cparams st id _).2
    ⟨n, honestNode_iff_getElem!.2 hn, rfl⟩)]
  subst hevt
  exact interface_valid codec n input

theorem reachableOf {Nonce Prefix : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters)) (pfx0 : Prefix)
    (less : Order.T Prefix)
    (measure : Cryptosystem Nonce →
      Codec.Bytes ChainStateImplementation.Message →
      List (Option ChainStateAPI.Parameters) → AbstractChainState.Task →
      ChainNetwork.State → Prefix × EnumeratedNetwork.Task)
    (hag : ProofBuilder.Params.Agree
      (fun p : ChainStateAPI.Parameters => p.toPublicParameters) cparams)
    (hI : ChainStateImplementation.implParamsOkAt (crypto.directory addr) cparams)
    (hcodec : Codec.Invertible codec) (hwf : Order.WellFounded less)
    (htask : ProofBuilder.ReducedConditionsTask crypto addr codec cparams less
      interpretExtra interpretNodeAt (fun _ => interpretTransition crypto addr) measure
      (Invar crypto addr) program
      ((AbstractChainState.spec (Private := Private)
        (Message := ChainStateImplementation.Message) (Nonce := Nonce)).Fair
        crypto codec (privateCall crypto))
      (fun _ _ => True)) :
    AbstractChainState.Reachable (privateCall crypto) crypto addr codec cparams
      (refinementOf crypto addr pfx0 less measure) program
      ChainStateImplementation.interface := by
  refine ⟨hwf, ProofBuilder.relation_eq,
    ProofBuilder.queryValidCompatible_eq _, programHandleValid crypto codec,
    ?_, ?_, ?_, ?_, htask⟩
  ·
    intro st
    refine ⟨fun h => tickOk_interpret codec cparams st h.2, fun hinit => ?_⟩
    exact ⟨invar_init crypto addr codec cparams st hag hI hinit,
      publicAt_interpret cparams hag, init_interpret codec cparams st hinit⟩
  ·
    intro st id evt h
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h.2.2
    have hg : st.nodes[id]!.get h.2.2 = n := by simp [hn]
    rw [hg]
    exact queryOk codec cparams st id evt n hn _ rfl
  ·
    rintro st tr ⟨hinv, -⟩
    refine ⟨invar_next crypto addr codec cparams st tr hinv, ?_, ?_⟩
    · show interpretExtra codec cparams (nextOf crypto addr codec st tr) =
        (ProofBuilder.next AbstractChainState.TickOk
          (AbstractChainState.nextBase (pcallOf codec) crypto)
          (AbstractChainState.nextNode (pcallOf codec) crypto)
          (absState codec cparams st)
          (absTransition crypto addr codec cparams st tr)).extra
      rw [next_extra]
      exact extra_next crypto addr codec cparams st tr hcodec hinv
    · show (absState codec cparams (nextOf crypto addr codec st tr)).nodes =
        (ProofBuilder.next AbstractChainState.TickOk
          (AbstractChainState.nextBase (pcallOf codec) crypto)
          (AbstractChainState.nextNode (pcallOf codec) crypto)
          (absState codec cparams st)
          (absTransition crypto addr codec cparams st tr)).nodes
      rw [next_nodes]
      exact nodes_next crypto addr codec cparams st tr hinv
  ·
    intro st tr id evt h _
    have hs' := next_is_some crypto addr codec st tr id
    rw [h.2.2.1] at hs'
    obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hs'
    have hn'' : (EnumeratedNetwork.nextState crypto addr (program.handle codec) st
        tr).nodes[id]! = some n' := hn'
    rw [hn'']
    exact queryOk codec cparams _ id evt n' hn' _ rfl

def PushOk (p : Option Time) (V : View) (m : AbstractChainState.Node) : Prop :=
  m.pushed = p ∧ ∃ c, m.commitQC = some c ∧ V ≤ c.1.view

theorem pushOk_learnQC {p V m c} (h : PushOk p V m) :
    PushOk p V (AbstractChainState.learnQC m c) := by
  unfold AbstractChainState.learnQC
  dsimp only
  rcases HotStuffBlock.blockOfValue c.2 with _ | b <;> exact h

theorem pushOk_learnLock {p V m c} (h : PushOk p V m) :
    PushOk p V (AbstractChainState.learnLock m c) := by
  unfold AbstractChainState.learnLock
  split
  · exact h
  · split_ifs <;> exact h

theorem pushOk_learnCommit {p V m} {c : AbstractChainState.QC}
    (h : PushOk p V m) : PushOk p V (AbstractChainState.learnCommit m c) := by
  obtain ⟨hp, ⟨c0, x0⟩, hc0, hv⟩ := h
  unfold AbstractChainState.learnCommit
  rw [hc0]
  dsimp only
  split_ifs with hgt
  · exact ⟨hp, c, rfl, le_trans hv (le_of_lt hgt)⟩
  · exact ⟨hp, (c0, x0), hc0, hv⟩

theorem pushOk_enter {p V m wp} (h : PushOk p V m) :
    PushOk p V (AbstractChainState.enter m wp) := by
  unfold AbstractChainState.enter; split_ifs <;> exact h

theorem pushOk_applyOpt {α : Type} {p V m}
    {f : AbstractChainState.Node → α → AbstractChainState.Node}
    (hf : ∀ m a, PushOk p V m → PushOk p V (f m a)) (o : Option α)
    (h : PushOk p V m) : PushOk p V (AbstractChainState.applyOpt f m o) := by
  cases o
  · exact h
  · exact hf _ _ h

theorem pushOk_applyContext {p V m} (ctx : ChainStateAPI.Context)
    (h : PushOk p V m) : PushOk p V (AbstractChainState.applyContext m ctx) := by
  unfold AbstractChainState.applyContext
  dsimp only
  refine pushOk_applyOpt (fun _ _ h => pushOk_enter h) _ ?_
  refine pushOk_applyOpt (fun _ _ h => pushOk_learnQC h) _ ?_
  refine pushOk_applyOpt (fun _ _ h =>
    pushOk_learnCommit (pushOk_learnLock (pushOk_learnQC h))) _ ?_
  refine pushOk_applyOpt (fun _ _ h => pushOk_learnLock (pushOk_learnQC h)) _ ?_
  refine pushOk_applyOpt (fun _ _ h => pushOk_learnQC h) _ ?_
  exact pushOk_applyOpt (fun _ _ h => pushOk_learnQC h) _ h

theorem pushOk_retarget {p V m} (h : PushOk p V m) :
    PushOk p V (AbstractChainState.retarget m) := by
  obtain ⟨t, d, e⟩ := AbstractChainState.retarget_eq m
  rw [e]; exact h

theorem pushOk_timeoutNode {p V m} (ctx : ChainStateAPI.Context) (T : Time)
    (h : PushOk p V m) :
    PushOk p V (AbstractChainState.timeoutNode m ctx T) :=
  pushOk_retarget (m := { AbstractChainState.applyContext m ctx with time := T })
    (pushOk_applyContext ctx h)

theorem pushOk_fetchedNode {p V m} (d T : Time) (h : PushOk p V m) :
    PushOk p V (AbstractChainState.fetchedNode d m T) := by
  unfold AbstractChainState.fetchedNode; split <;> exact h

theorem pushOk_rule {p V m} (ctx : ChainStateAPI.Context) (evt : Event)
    (now : Time) (a : Option AbstractChainState.QC)
    (b c : Option (View × AbstractChainState.QC)) (h : PushOk p V m) :
    PushOk p V (AbstractChainState.applyOpt AbstractChainState.applyLearned
      (AbstractChainState.applyOpt AbstractChainState.applyLearned
        (AbstractChainState.applyOpt AbstractChainState.learnQC
          (AbstractChainState.stepNode m ctx evt now) a) b) c) := by
  have h0 : PushOk p V (AbstractChainState.stepNode m ctx evt now) :=
    pushOk_applyContext ctx h
  have hC : ∀ m' x, PushOk p V m' →
      PushOk p V (AbstractChainState.applyLearned m' x) := fun _ _ h =>
    pushOk_learnCommit (pushOk_learnQC h)
  exact pushOk_applyOpt hC _ (pushOk_applyOpt hC _
    (pushOk_applyOpt (fun _ _ h => pushOk_learnQC h) _ h0))

theorem pushOk_rule4 {p V m} (ctx : ChainStateAPI.Context) (evt : Event)
    (now : Time) (a : Option AbstractChainState.QC)
    (b : Option (View × AbstractChainState.QC)) (h : PushOk p V m) :
    PushOk p V (AbstractChainState.applyOpt AbstractChainState.applyLearned
        (AbstractChainState.applyOpt AbstractChainState.learnQC
          (AbstractChainState.stepNode m ctx evt now) a) b) := by
  have h0 : PushOk p V (AbstractChainState.stepNode m ctx evt now) :=
    pushOk_applyContext ctx h
  have hC : ∀ m' x, PushOk p V m' →
      PushOk p V (AbstractChainState.applyLearned m' x) := fun _ _ h =>
    pushOk_learnCommit (pushOk_learnQC h)
  exact pushOk_applyOpt hC _
    (pushOk_applyOpt (fun _ _ h => pushOk_learnQC h) _ h0)

theorem pushDue_view {p V m d T c} (h : PushOk p V m)
    (hd : AbstractChainState.pushDue d m T = some c) : V ≤ c.view := by
  obtain ⟨-, ⟨c0, x⟩, hc, hv⟩ := h
  unfold AbstractChainState.pushDue at hd
  rw [hc] at hd
  dsimp only at hd
  split_ifs at hd <;> cases hd <;> exact hv

theorem pushDue_fires {p V m} (d T : Time) (h : PushOk p V m)
    (hT : ∀ t, p = some t → t + d < T) :
    ∃ c, V ≤ c.view ∧ AbstractChainState.pushDue d m T = some c := by
  obtain ⟨hp, ⟨c, x⟩, hc, hv⟩ := h
  refine ⟨c, hv, ?_⟩
  subst hp
  unfold AbstractChainState.pushDue
  rw [hc]
  dsimp only
  rcases hq : m.pushed with _ | t
  · simp
  · simp [hT t hq]

theorem nextNodeLocal_pushed {Nonce Private : Type}
    (pcall : AbstractChainState.PrivateCall) (crypto : Cryptosystem Nonce)
    (st : AbstractChainState.State Private)
    (tr : AbstractChainState.Transition Private Nonce)
    (dest : NodeID) (ctx : ChainStateAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l) (m : AbstractChainState.Node) {V : View}
    (h : PushOk m.pushed V m)
    (hnp : ∀ lt, l = .timeout lt → lt ≤ st.time →
      m ≠ AbstractChainState.initNode → ∀ c,
      AbstractChainState.pushDue st.extra.params.duration
        (AbstractChainState.fetchedNode st.extra.params.duration
          (AbstractChainState.timeoutNode m ctx
            (if lt > m.time then lt else m.time))
          (if lt > m.time then lt else m.time))
        (if lt > m.time then lt else m.time) = some c → False) :
    (AbstractChainState.nextNodeLocal pcall crypto st tr m).pushed =
      m.pushed := by
  unfold AbstractChainState.nextNodeLocal
  rw [hb]
  dsimp only
  cases l with
  | timeout lt =>
    dsimp only
    by_cases hr : lt > st.time ∨ m = AbstractChainState.initNode
    · rw [if_pos hr]
    · rw [if_neg hr]
      push_neg at hr
      split
      · rename_i c hc
        exact (hnp lt rfl hr.1 hr.2 c hc).elim
      · exact (pushOk_fetchedNode _ _ (pushOk_timeoutNode _ _ h)).1
  | message created src msg presigs =>
    dsimp only
    split_ifs
    all_goals first
      | exact (pushOk_retarget (pushOk_rule4 _ _ _ _ _ h)).1
      | exact (pushOk_retarget (pushOk_rule _ _ _ _ _ _ h)).1
  | interrupt =>
    dsimp only
    split_ifs
    all_goals first
      | exact (pushOk_retarget (pushOk_rule4 _ _ _ _ _ h)).1
      | exact (pushOk_retarget (pushOk_rule _ _ _ _ _ _ h)).1

theorem learn_step {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters))
    (st : ChainNetwork.State) (tr : ChainNetwork.Transition Nonce)
    (hinv : Invar crypto addr codec cparams st)
    (learner holder : NodeID) (h : ChainStateImplementation.Node)
    (cv : AbstractChainState.QC) (hstab : st.sched.stable = true)
    (hl : learner < st.nodes.length) (hh : HonestNode st.nodes holder h)
    (hc : h.commitQC = some cv) :
    (∃ c, AbstractChainState.SendsCommit (absState codec cparams st)
        (absTransition crypto addr codec cparams st tr) (learner, c) ∧
        c.view ≥ cv.1.view) ∨
    Orders.NatNat (learnMeasure (nextOf crypto addr codec st tr) holder).1
      (learnMeasure st holder).1 ∨
    (¬ SimpleNetwork.Fair (learnMeasure st holder).2 st tr ∧
      (learnMeasure st holder).1 =
        (learnMeasure (nextOf crypto addr codec st tr) holder).1 ∧
      (learnMeasure st holder).2 =
        (learnMeasure (nextOf crypto addr codec st tr) holder).2) := by
  set st' := nextOf crypto addr codec st tr with hst'
  have hpub := (hinv.1 holder h hh).1
  have hn : st.nodes[holder]! = some h := by
    have hh0 := hh
    simp [HonestNode] at hh0
    simp [getElem!_def, hh0]
  have hA : LearnActive st holder := ⟨hstab, h, cv, hh, hc⟩
  have hM : learnMeasure st holder = timerMeasure st holder (pushFire h) := by
    unfold learnMeasure; rw [if_pos hA, honest_get! hh]
  obtain ⟨hT, -, -, -, hD⟩ := step_sched crypto addr codec st tr
  by_cases hpush : ∃ c, AbstractChainState.SendsCommit (absState codec cparams st)
      (absTransition crypto addr codec cparams st tr) (learner, c) ∧
      c.view ≥ cv.1.view
  · exact Or.inl hpush
  right
  by_cases hA' : LearnActive st' holder
  swap
  · left
    have h0 : learnMeasure st' holder = ((0, 0), .stabilizeF) := by
      unfold learnMeasure; rw [if_neg hA']
    rw [h0, hM]
    have := timerMeasure_fst st holder (pushFire h)
    simp only [Orders.NatNat, Orders.NatNatLess]
    omega
  obtain ⟨hstab', h', c', hh', hc'⟩ := hA'
  have hM' : learnMeasure st' holder = timerMeasure st' holder (pushFire h') := by
    unfold learnMeasure; rw [if_pos ⟨hstab', h', c', hh', hc'⟩, honest_get! hh']
  have hok0 : PushOk h.pushed cv.1.view (interpretNode h) :=
    ⟨rfl, cv, hc, le_refl _⟩
  have hne : interpretNode h ≠ AbstractChainState.initNode := by
    intro he
    have := congrArg AbstractChainState.Node.commitQC he
    simp [interpretNode, AbstractChainState.initNode, hc] at this
  have hdur : (absState codec cparams st).extra.params.duration =
      h.params.duration := by
    show (interpretParams cparams).duration = _
    rw [← hpub]
  have hfire : ∀ ctx lt, tr = .local_ holder ctx (.timeout lt) →
      lt ≤ st.sched.time → lt < pushFire h := by
    intro ctx lt htr hlt
    by_contra hge
    push_neg at hge
    apply hpush
    subst htr
    have hok3 := pushOk_fetchedNode h.params.duration
      (if lt > h.time then lt else h.time)
      (pushOk_timeoutNode ctx (if lt > h.time then lt else h.time) hok0)
    obtain ⟨c, hcv, hdue⟩ := pushDue_fires h.params.duration
      (if lt > h.time then lt else h.time) hok3 (by
        intro t ht
        simp only [pushFire, ht] at hge
        split_ifs <;> (unfold Runtime.Time at *; omega))
    exact ⟨c, (sendsCommit_iff crypto addr codec cparams st holder ctx _ h hn
      hpub (learner, c)).2 ⟨lt, rfl, hl, hlt, hne, hdue⟩, hcv⟩
  have hkeep : pushFire h' = pushFire h := by
    by_cases hacc : ∃ ctx l, tr = .local_ holder ctx l ∧
        EnumeratedNetwork.TransitionOk st tr
    · obtain ⟨ctx, l, htr, hok⟩ := hacc
      have hnext := next_at crypto addr codec st tr holder h hh
      have heq := honest_unique hh' (hnext.1 ctx l htr hok).1
      subst htr
      have hpar := handleHelper_params codec h
        (stepRt crypto st (.local_ holder ctx l) holder ctx)
      have hI := handle_interpret crypto addr codec cparams st holder ctx l h hn
        hpub hok
      have hpp : (interpretNode h').pushed = (interpretNode h).pushed := by
        rw [heq, hI]
        refine nextNodeLocal_pushed _ _ _ _ holder ctx l
          (by simp [absTransition, filterTransition_local]) _ hok0 ?_
        intro lt hlt htime hne' c hdue
        apply hpush
        rw [hdur] at hdue
        refine ⟨c, (sendsCommit_iff crypto addr codec cparams st holder ctx _ h
          hn hpub (learner, c)).2 ⟨lt, hlt, hl, htime, hne', hdue⟩, ?_⟩
        exact pushDue_view (pushOk_fetchedNode _ _ (pushOk_timeoutNode _ _ hok0))
          hdue
      have hp2 : h'.pushed = h.pushed := hpp
      have hq2 : h'.params = h.params := by rw [heq]; exact hpar
      unfold pushFire
      rw [hp2, hq2]
    · rw [honest_unique hh' ((next_at crypto addr codec st tr holder h hh).2 hacc)]
  rw [hM, hM', hkeep]
  rcases timer_step st st' tr holder (pushFire h) (honest_lt hh) hT (hD holder)
      hfire with hlt | ⟨hnf, he1, he2⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨hnf, he1, he2⟩

theorem learnTaskOk {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters)) :
    LearnTaskOk crypto addr codec cparams := by
  intro learner holder st tr
  rintro ⟨hinv, -⟩
  by_cases hle : ∃ cv, AbstractChainState.LearnEnabled (absState codec cparams st)
      (absTransition crypto addr codec cparams st tr) learner holder cv
  swap
  · left
    intro cv h
    exact absurd ⟨cv, h⟩ hle
  obtain ⟨cv, ln, hn, hL, hH, hcq, hstab⟩ := hle
  obtain ⟨l, hl, rfl⟩ := honest_interpret hL
  obtain ⟨h, hh, rfl⟩ := honest_interpret hH
  rcases learn_step crypto addr codec cparams st tr hinv learner holder h cv
      hstab (honest_lt hl) hh hcq with hX | hlt | hs
  · left
    intro cv' hle'
    obtain ⟨_, hn', -, hH', hcq', -⟩ := hle'
    obtain ⟨h2, hh2, rfl⟩ := honest_interpret hH'
    have := honest_unique hh hh2
    subst this
    rw [hcq] at hcq'
    cases hcq'
    exact hX
  · exact Or.inr (Or.inl hlt)
  · exact Or.inr (Or.inr hs)

theorem reachable {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (cparams : List (Option ChainStateAPI.Parameters)) :
    ProofBuilder.Params.Agree
        (fun p : ChainStateAPI.Parameters => p.toPublicParameters) cparams ∧
      Codec.Invertible codec →
    ChainStateImplementation.implParamsOkAt (crypto.directory addr) cparams →
      AbstractChainState.Reachable (privateCall crypto) crypto addr codec cparams
        (refinement crypto addr) program ChainStateImplementation.interface := by
  rintro ⟨hag, hcodec⟩ hI
  exact reachableOf crypto addr codec cparams (0, 0) Orders.NatNat measure_ hag hI
    hcodec Orders.natNat_spec (reachable_task crypto addr codec cparams hcodec
      (learnTaskOk crypto addr codec cparams))

noncomputable def proof {Nonce : Type} :
    ProofBuilder.Leaf ChainStateImplementation.Node Nonce (Nat × Nat)
      (AbstractChainState.sig
        (Codec.Bytes ChainStateImplementation.Message →
          AbstractChainState.PrivateCall) Private
        ChainStateImplementation.Message) :=
  { prog := ChainStateImplementation.leaf,
    spec := AbstractChainState.proofSpec,
    priv := privateCall,
    rte := refinement,
    ImplParamsOk := ChainStateImplementation.implParamsOkAt }

theorem proof_ok {Nonce : Type} :
    ProofBuilder.LeafOk (proof (Nonce := Nonce)) :=
  ⟨codec_invertible, inertUnderTimeout, emptyIsInit,
    fun crypto addr codec params hI hok =>
      reachable crypto addr codec params hok hI⟩

theorem proof_from {Nonce : Type} :
    ProofBuilderImplementation.LeafFrom ProofBuilder.Params.UIE
      (proof (Nonce := Nonce)) :=
  ⟨proof_ok, fun _ _ h => ChainStateImplementation.implParamsOk_of_uie h⟩

end ChainStateRemoveNetwork
