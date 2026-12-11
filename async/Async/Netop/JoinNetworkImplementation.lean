import Async.Netop.Spec.JoinNetwork
import Async.Netaux.NetworkAbstractionProof
import Framework.Netop.JoinNetworkImplementation

open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature Buffer)
open Classical

namespace Async.JoinNetworkImplementation

export _root_.JoinNetworkImplementation (ValidChoice setOf_concat
  setOf_singleton iterFromKeySet_of pop_setOf_size set_size_append_new
  pop_setOf_unique pop_setOf map_get_dite key_cond_iff head_not_in_tail
  tail_distinct step_map_get? signedAt_sum CodecPreservesKey honestNodes_map
  signedAt_eq_filter decode_at_iff list_set_self option_get_eq signedFilter_at
  measureTrace)

noncomputable def mapAbstractSpec {K M C NN AS AT AF : Type} [DecidableEq K]
    (spec : K → Codec.Bytes M → SimpleSpec.T AS
        (AbstractNetwork.Transition C NN AT) AF) (codec : Codec.Bytes (K × M)) :
    SimpleSpec.T (K → Option AS)
    (AbstractNetwork.Transition (JoinProgram.MapContext K C) NN (K → AT))
    (K × AF) :=
  { Init := JoinNetwork.Init codec spec,
    next := JoinNetwork.next codec spec,
    Fair := JoinNetwork.Fair codec spec }

noncomputable def MapCrossInvar {MPP PP K N M C AS : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M)) (prog : ProgramCodec.ProgramT PP N Buffer M
        C LazySignature) (pgen : K → MPP → PP)
    (xinvar : K → Codec.Bytes M → Network.State N → AS → Prop) :
    Codec.Bytes (K × M) → Network.State (JoinProgram.MapNode MPP K N) →
      (K → Option AS) → Prop :=
  fun (codec : Codec.Bytes (K × M))
      (st : Network.State (JoinProgram.MapNode MPP K N))
      (ast : K → Option AS) =>
    ∀ k, ∀ h : Dafny.IMap.Mem ast k, xinvar k (JoinProgram.codecAt codec k)
        (JoinNetwork.stateAt codec prog pgen st k) (Dafny.IMap.get ast k h)

theorem composition_init_k {MPP PP N M C NN K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes (K × M))

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (st : Network.State (JoinProgram.MapNode MPP K N))
    (k : K)

    (h1 : Network.initNodes (JoinProgram.compile choice prog pgen).init
        keys = st.nodes)
    (h2 : Network.InitSched keys.length st.sched) :
    (SimpleNetwork.spec
      (ProgramCodec.program prog (JoinProgram.codecAt codec k)) crypto
      addr (JoinNetwork.computeParams keys pgen k)).Init
        (JoinNetwork.stateAt codec prog pgen st k) := by
  obtain ⟨hs, hsh, hp⟩ := h2
  have hs' : st.sched.signed = ∅ := Finset.card_eq_zero.1 hs
  have hsh' : st.sched.shared = ∅ := Finset.card_eq_zero.1 hsh
  have hp' : st.sched.pendingm = ∅ := Finset.card_eq_zero.1 hp
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [JoinNetwork.stateAt, JoinNetwork.scheduleAt, JoinNetwork.signedAt,
      NetworkAbstraction.signedFilter, hs']
  · simp [JoinNetwork.stateAt, JoinNetwork.scheduleAt, JoinNetwork.signedAt,
      NetworkAbstraction.signedFilter, hsh']
  · simp [JoinNetwork.stateAt, JoinNetwork.scheduleAt,
        JoinNetwork.pendingAt, hp']
  · simp only [JoinNetwork.stateAt, ProgramCodec.program]
    rw [← h1]
    apply List.ext_getElem
    · simp [JoinNetwork.nodesAt, Network.initNodes, JoinNetwork.computeParams]
    · intro i hi1 hi2
      simp [JoinNetwork.nodesAt, Network.initNodes,
          JoinNetwork.computeParams, Dafny.Seq.gen]
      have hik : i < keys.length := by
        simpa [JoinNetwork.nodesAt, Network.initNodes] using hi1
      generalize keys[i] = o
      cases o <;> simp [JoinProgram.compile, JoinProgram.init, Dafny.Map.empty]

def virtualIter {MParams Node Key Msg : Type} [DecidableEq Key]
    (dec : Runtime.Message → Option (Key × Msg)) (iter0 : List Key)
    (nodes : JoinProgram.MapNode MParams Key Node) (evt : Event) : Finset Key :=
  let iter :=
    if iter0.length = (JoinProgram.setOf_ iter0).card then iter0 else []
  match evt with
  | .message msg _ =>
    match dec msg with
    | some kmsg =>
      if kmsg.1 ∉ iter then
        {kmsg.1} ∪ JoinProgram.setOf_ iter
      else
        JoinProgram.setOf_ iter
    | none => JoinProgram.setOf_ iter
  | .interrupt => JoinProgram.setOf_ iter

def nodeOf {MParams Params Node Ctx Key Msg : Type} [DecidableEq Key]
    (prog : ProgramCodec.ProgramT Params Node Buffer Msg
        Ctx LazySignature) (pgen : Key → MParams → Params) (mparams : MParams)
    (knode : Dafny.Map Key Node) (key : Key) : Node :=
  if h : key ∈ knode then knode.get key h else prog.init (pgen key mparams)

def VirtualHandleNodeKey {MParams Params Node Ctx Key Msg : Type}
    [DecidableEq Key] (prog : ProgramCodec.ProgramT Params Node
            Buffer Msg Ctx LazySignature)
    (pgen : Key → MParams → Params) (codec : Codec.Bytes (Key × Msg))
    (nodes : JoinProgram.MapNode MParams Key Node)
    (input : Runtime.Input Buffer (JoinProgram.MapContext Key Ctx)
        LazySignature) (key : Key) (node' : Node) : Prop :=
  let codeck := JoinProgram.codecAt codec key
  let eprog := (ProgramCodec.program prog codeck)

  let iter := virtualIter codec.dec input.ctx.iter nodes input.evt
  let node := nodeOf prog pgen nodes.params nodes.knode key
  if key ∈ iter then
    let input : Runtime.Input Buffer Ctx LazySignature :=
      { sys := input.sys, env := ∅, ctx := input.ctx.kctx key,
        evt := JoinProgram.eventFor key codec.dec input.evt }
    node' = (eprog.handle node input).1
  else
    node' = node

def VirtualHandleNode {MParams Params Node Ctx Key Msg : Type} [DecidableEq Key]
    (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx LazySignature)
    (pgen : Key → MParams → Params) (codec : Codec.Bytes (Key × Msg))
    (nodes : JoinProgram.MapNode MParams Key Node)
    (input : Runtime.Input Buffer (JoinProgram.MapContext Key Ctx)
        LazySignature) (nodes' : JoinProgram.MapNode MParams Key Node) : Prop :=
  let iter := virtualIter codec.dec input.ctx.iter nodes input.evt
  nodes'.params = nodes.params ∧
  nodes'.knode.keys ⊆ (nodes.knode.keys ∪ iter) ∧
  (∀ key, VirtualHandleNodeKey prog pgen codec nodes input key
    (nodeOf prog pgen nodes'.params nodes'.knode key))

def virtualHandleMessagesKey {MParams Params Node Ctx Key Msg : Type}
    [DecidableEq Key] (prog : ProgramCodec.ProgramT Params Node
            Buffer Msg Ctx LazySignature)
    (pgen : Key → MParams → Params) (codec : Codec.Bytes (Key × Msg))
    (nodes : JoinProgram.MapNode MParams Key Node)
    (sys : Runtime.Procedures Buffer LazySignature)
    (kctx : Key → Ctx) (evt : Event) (env' : Buffer)
    (key : Key) : Finset Network.Transmission :=
  let codeck := JoinProgram.codecAt codec key
  let eprog := (ProgramCodec.program prog codeck)
  let node :=
    if h : key ∈ nodes.knode then nodes.knode.get key h else eprog.init (pgen
                                                              key nodes.params)
  let input : Runtime.Input Buffer Ctx LazySignature :=
    { sys := sys, env := env', ctx := kctx key, evt := JoinProgram.eventFor key
        codec.dec evt }
  (eprog.handle node input).2

def VirtualHandleMessagesKeys {MParams Params Node Ctx Key Msg : Type}
    [DecidableEq Key] (prog : ProgramCodec.ProgramT Params Node
            Buffer Msg Ctx LazySignature)
    (pgen : Key → MParams → Params) (codec : Codec.Bytes (Key × Msg))
    (nodes : JoinProgram.MapNode MParams Key Node)
    (input : Runtime.Input Buffer (JoinProgram.MapContext Key Ctx)
        LazySignature) (env : Buffer) : Prop :=
  let iter := virtualIter codec.dec input.ctx.iter nodes input.evt
  ∀ key ∈ iter,
    virtualHandleMessagesKey prog pgen codec nodes input.sys input.ctx.kctx
      input.evt ∅ key ⊆ env

def VirtualHandleMessagesTransmissions {MParams Params Node Ctx Key Msg : Type}
    [DecidableEq Key] (prog : ProgramCodec.ProgramT Params Node
            Buffer Msg Ctx LazySignature)
    (pgen : Key → MParams → Params) (codec : Codec.Bytes (Key × Msg))
    (nodes : JoinProgram.MapNode MParams Key Node)
    (input : Runtime.Input Buffer (JoinProgram.MapContext Key Ctx)
        LazySignature) (env : Buffer) : Prop :=
  let iter := virtualIter codec.dec input.ctx.iter nodes input.evt
  ∀ tx ∈ env, ∃ key, key ∈ iter ∧
    tx ∈ virtualHandleMessagesKey prog pgen codec nodes input.sys input.ctx.kctx
      input.evt ∅ key

def VirtualHandleMessages {MParams Params Node Ctx Key Msg : Type}
    [DecidableEq Key] (prog : ProgramCodec.ProgramT Params Node
            Buffer Msg Ctx LazySignature)
    (pgen : Key → MParams → Params) (codec : Codec.Bytes (Key × Msg))
    (nodes : JoinProgram.MapNode MParams Key Node)
    (input : Runtime.Input Buffer (JoinProgram.MapContext Key Ctx)
        LazySignature) (env : Buffer) : Prop :=
  VirtualHandleMessagesKeys prog pgen codec nodes input env ∧
  VirtualHandleMessagesTransmissions prog pgen codec nodes input env

def VirtualHandle {MParams Params Node Ctx Key Msg : Type} [DecidableEq Key]
    (choice : Finset Key → Key)
    (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx LazySignature)
    (pgen : Key → MParams → Params) (codec : Codec.Bytes (Key × Msg))
    (nodes : JoinProgram.MapNode MParams Key Node)
    (input : Runtime.Input Buffer (JoinProgram.MapContext Key Ctx)
      LazySignature) : Prop :=
  let nodes' := (JoinProgram.handleHelper choice prog pgen codec nodes
        (input)).1
  let env := (JoinProgram.handleHelper choice prog pgen codec nodes (input)).2
  VirtualHandleNode prog pgen codec nodes input nodes' ∧
  VirtualHandleMessages prog pgen codec nodes input env

def VirtualHandleEverywhere {MParams Params Node Ctx Nonce Key Msg : Type}
    [DecidableEq Key] (crypto : Cryptosystem Nonce) (choice : Finset Key → Key)
    (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx LazySignature)
    (pgen : Key → MParams → Params) (codec : Codec.Bytes (Key × Msg)) : Prop :=
  ∀ (nodes : JoinProgram.MapNode MParams Key Node)
    (input : Runtime.Input Buffer (JoinProgram.MapContext Key Ctx)
        LazySignature)
    (honest : List Bool) (signed shared : Finset EnumeratedNetwork.Envelope)
, input.sys = Network.procedures crypto honest signed shared ∧ input.env = ∅ →
    VirtualHandle choice prog pgen codec nodes input

def TransmitsValidAt {PP N C NN M : Type} (prog : Network.Program PP N C)
    (node : N) (inputb : Runtime.Input Buffer C LazySignature)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M)
    (honest : List Bool) (signed shared : Finset EnumeratedNetwork.Envelope) :
      Prop :=
  let sys := Network.procedures crypto honest signed shared
  let input := { inputb with sys := sys }
  let input0 := { input with env := ∅ }
  let sys1 :=
    { input.sys with verify := Network.verifyKey crypto honest signed }
  let sys2 := { input.sys with
    verify := Network.verifyKey crypto honest
                 (NetworkAbstraction.signedFilter codec signed),
    threshold := (Network.procedures crypto honest signed
                 (NetworkAbstraction.signedFilter codec shared)).threshold }
  let input1 := { input with sys := sys1 }
  let input2 := { input with sys := sys2 }
  (prog.handle node input =
      ((prog.handle node input0).1, input.env ∪ (prog.handle node input0).2)) ∧
  (prog.handle node input1 = prog.handle node input2) ∧

  NetworkAbstraction.TransmissionEncodingValidBuffer codec
      (prog.handle node input0).2

def TransmitsValid {PP N C NN M : Type} (crypto : Cryptosystem NN)
    (codec : Codec.Bytes M) (prog : Network.Program PP N C) : Prop :=
  ∀ node input honest signed shared,
    TransmitsValidAt prog node input crypto codec honest signed shared

theorem handleKey_nil {MParams Params Node Env Ctx LazySig Key Msg : Type}
    [DecidableEq Key]
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (mparams : MParams) (pgen : Key → MParams → Params)
    (sys : Runtime.Procedures Env LazySig) (kctx : Key → Ctx) (evt : Event)
    (nodes0 nodes : Dafny.Map Key Node)
    (env : Env) (codec : Codec.Bytes (Key × Msg)) :
    JoinProgram.handleKey prog mparams pgen sys kctx evt nodes0
      nodes env codec [] = (nodes, env) := by
  rw [JoinProgram.handleKey]; simp

theorem handleKey_cons {MParams Params Node Env Ctx LazySig Key Msg : Type}
    [DecidableEq Key]
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (mparams : MParams) (pgen : Key → MParams → Params)
    (sys : Runtime.Procedures Env LazySig) (kctx : Key → Ctx) (evt : Event)
    (nodes0 nodes : Dafny.Map Key Node)
    (env : Env) (codec : Codec.Bytes (Key × Msg)) (a : Key) (t : List Key) :
    JoinProgram.handleKey prog mparams pgen sys kctx evt nodes0 nodes env
      codec (a :: t) =
      JoinProgram.handleKey prog mparams pgen sys kctx evt nodes0
        (if prog.empty (pgen a mparams)
            (prog.handle (JoinProgram.codecAt codec a)
              (if hk :
                  a ∈ nodes then nodes.get a hk else prog.init (pgen a mparams))
              { sys := sys, env := env, ctx := kctx a,
                evt := JoinProgram.eventFor a codec.dec evt }).1
          then nodes.erase a
          else nodes.insert a
            (prog.handle (JoinProgram.codecAt codec a)
              (if hk :
                  a ∈ nodes then nodes.get a hk else prog.init (pgen a mparams))
              { sys := sys, env := env, ctx := kctx a,
                evt := JoinProgram.eventFor a codec.dec evt }).1)
        (prog.handle (JoinProgram.codecAt codec a)
          (if hk :
              a ∈ nodes then nodes.get a hk else prog.init (pgen a mparams))
          { sys := sys, env := env, ctx := kctx a,
            evt := JoinProgram.eventFor a codec.dec evt }).2
        codec t := by
  rw [JoinProgram.handleKey]; rfl

theorem virtualHandle_representation_key_set
    {MParams Params Node Ctx Key Msg : Type} [DecidableEq Key]
    (prog : ProgramCodec.ProgramT Params Node Buffer Msg
        Ctx LazySignature) (mparams : MParams) (pgen : Key → MParams → Params)
    (codec : Codec.Bytes (Key × Msg)) (nodes0 : Dafny.Map Key Node)
    (nodes : Dafny.Map Key Node) (sys : Runtime.Procedures Buffer LazySignature)
    (kctx : Key → Ctx) (evt : Event) (env : Buffer) (iter : List Key) :
    (JoinProgram.handleKey prog mparams pgen sys kctx evt nodes0 nodes env
      codec iter).1.keys ⊆ nodes.keys ∪ JoinProgram.setOf_ iter := by
  induction iter generalizing nodes env with
  | nil => rw [handleKey_nil]; simp
  | cons a t ih =>
    rw [handleKey_cons]
    refine (ih _ _).trans ?_
    intro x hx
    simp only [Finset.mem_union, Dafny.Map.mem_keys, JoinProgram.setOf_,
      Dafny.Seq.mem_set, List.mem_cons] at hx ⊢
    have hite : ∀ (c : Prop) [Decidable c] (v : Node),
        x ∈ (if c then nodes.erase a else nodes.insert a v) →
          x ∈ nodes ∨ x = a := by
      intro c _ v h; split at h <;> simp at h <;> tauto
    rcases hx with hx | hx
    · rcases hite _ _ hx with h | h <;> simp [h]
    · simp [hx]

theorem transmitsValid_handle {PP N C NN M : Type} (crypto : Cryptosystem NN)
    (codec : Codec.Bytes M) (prog : Network.Program PP N C)
    (h : TransmitsValid crypto codec prog) (node : N) (honest : List Bool)
    (signed shared : Finset EnumeratedNetwork.Envelope)
    (env : Buffer) (ctx : C) (evt : Event) : prog.handle node
        { sys := Network.procedures crypto honest signed shared, env :=
            env, ctx := ctx,
          evt := evt } =
      ((prog.handle node
          { sys := Network.procedures crypto honest signed shared,
              env := ∅, ctx := ctx,
            evt := evt }).1,
        env ∪ (prog.handle node
          { sys := Network.procedures crypto honest signed shared,
              env := ∅, ctx := ctx,
            evt := evt }).2) := by
  let input : Runtime.Input Buffer C LazySignature :=
    { sys := Network.procedures crypto honest signed shared, env := env,
      ctx := ctx, evt := evt }
  exact (h node input honest signed shared).1

theorem virtualHandle_representation_key_transmission
    {MParams Params Node Ctx Nonce Key Msg : Type} [DecidableEq Key]
    (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx LazySignature)
    (pgen : Key → MParams → Params) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Key × Msg))
    (nodes0 : JoinProgram.MapNode MParams Key Node) (nodes : Dafny.Map Key Node)
    (inputb : Runtime.Input Buffer (JoinProgram.MapContext Key Ctx)
      LazySignature) (env : Finset Network.Transmission)
    (honest : List Bool) (signed shared : Finset EnumeratedNetwork.Envelope)
    (tx : Network.Transmission) (iter : List Key)

    (h1 : (JoinProgram.setOf_ iter).card = iter.length)
    (h2 : ∀ k, TransmitsValid crypto (JoinProgram.codecAt codec k)
      (ProgramCodec.program prog (JoinProgram.codecAt codec k)))
    (h3 : ∀ k ∈ iter,
      if hk : k ∉ nodes then k ∉ nodes0.knode
      else ∃ h0 : k ∈ nodes0.knode, nodes0.knode.get k h0 =
                              nodes.get k (of_not_not hk))
    (h4 : tx ∈ (JoinProgram.handleKey prog nodes0.params pgen
      (Network.procedures crypto honest signed shared) inputb.ctx.kctx
        inputb.evt nodes0.knode
      nodes env codec iter).2) :
    tx ∈ env ∨ ∃ key, key ∈ iter ∧
      tx ∈ virtualHandleMessagesKey prog pgen codec nodes0
        (Network.procedures crypto honest signed shared) inputb.ctx.kctx
          inputb.evt ∅ key := by
  induction iter generalizing nodes env with
  | nil => rw [handleKey_nil] at h4; exact Or.inl h4
  | cons a t ih =>
    rw [handleKey_cons] at h4
    have hat : a ∉ t := head_not_in_tail a t h1
    have h1' : (JoinProgram.setOf_ t).card = t.length := tail_distinct a t h1
    have h3a := (key_cond_iff _ _ _).1 (h3 a (by simp))
    have hTV := transmitsValid_handle crypto (JoinProgram.codecAt codec a)
      (ProgramCodec.program prog (JoinProgram.codecAt codec a)) (h2 a)
      (if hk :
          a ∈ nodes then nodes.get a hk else prog.init (pgen a nodes0.params))
      honest signed shared env (inputb.ctx.kctx a)
        (JoinProgram.eventFor a codec.dec inputb.evt)
    simp only [ProgramCodec.program] at hTV
    rw [hTV] at h4
    have ih' := ih _ _ h1' (fun k hk => by
      rw [key_cond_iff, step_map_get? _ _ _ _ _
          (fun he => hat (by subst he; exact hk))]
      exact (key_cond_iff _ _ _).1 (h3 k (by simp [hk]))) h4
    rcases ih' with h | ⟨key, hk, hm⟩
    · rcases Finset.mem_union.1 h with h | h
      · exact Or.inl h
      · right
        refine ⟨a, by simp, ?_⟩
        simp only [virtualHandleMessagesKey, ProgramCodec.program]
        rw [map_get_dite, h3a, ← map_get_dite]
        exact h
    · exact Or.inr ⟨key, by simp [hk], hm⟩

theorem nodeOf_eq_getD {MParams Params Node Ctx Key Msg : Type}
    [DecidableEq Key] (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx
        LazySignature) (pgen : Key → MParams → Params) (mparams : MParams)
    (knode : Dafny.Map Key Node) (key : Key) :
    nodeOf prog pgen mparams knode key =
      (knode.get? key).getD (prog.init (pgen key mparams)) := by
  unfold nodeOf; exact map_get_dite _ _ _

theorem nodeOf_step_ne {MParams Params Node Ctx Key Msg : Type}
    [DecidableEq Key] (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx
        LazySignature)
    (pgen : Key → MParams → Params) (mparams : MParams) (m : Dafny.Map Key Node)
    (c : Prop) [Decidable c] (a k : Key) (v : Node) (hk : k ≠ a) :
    nodeOf prog pgen mparams (if c then m.erase a else m.insert a v) k =
      nodeOf prog pgen mparams m k := by
  rw [nodeOf_eq_getD, nodeOf_eq_getD, step_map_get? c m a k v hk]

theorem nodeOf_step_eq {MParams Params Node Ctx Key Msg : Type}
    [DecidableEq Key] (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx
        LazySignature)
    (pgen : Key → MParams → Params) (mparams : MParams) (m : Dafny.Map Key Node)
    (a : Key) (v : Node) (h : JoinNetwork.EmptyIsInit prog) :
    nodeOf prog pgen mparams
      (if prog.empty (pgen a mparams) v = true then m.erase a else m.insert a v)
        a = v := by
  rw [nodeOf_eq_getD]
  by_cases he : prog.empty (pgen a mparams) v = true
  · rw [ite_eq_left he, Dafny.Map.get?_erase]; exact (h _ _ he).symm
  · rw [ite_eq_right he, Dafny.Map.get?_insert]; rfl

theorem virtualHandleMessagesKey_env
    {MParams Params Node Ctx Nonce Key Msg : Type} [DecidableEq Key]
    (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx LazySignature)
    (pgen : Key → MParams → Params) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Key × Msg))
    (nodes0 : JoinProgram.MapNode MParams Key Node)
    (honest : List Bool) (signed shared : Finset EnumeratedNetwork.Envelope)
    (kctx : Key → Ctx) (evt : Event) (env : Buffer) (key : Key)
    (h : TransmitsValid crypto (JoinProgram.codecAt codec key)
      (ProgramCodec.program prog (JoinProgram.codecAt codec key))) :
    virtualHandleMessagesKey prog pgen codec nodes0
        (Network.procedures crypto honest signed shared)
        kctx evt env key = env ∪ virtualHandleMessagesKey prog pgen codec nodes0
        (Network.procedures crypto honest signed shared) kctx evt ∅ key := by
  simp only [virtualHandleMessagesKey]
  rw [transmitsValid_handle crypto _ _ h]

theorem virtualHandle_representation_key_node
    {MParams Params Node Ctx Nonce Key Msg : Type} [DecidableEq Key]
    (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx LazySignature)
    (pgen : Key → MParams → Params) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Key × Msg))
    (nodes0 : JoinProgram.MapNode MParams Key Node) (nodes : Dafny.Map Key Node)
    (sys : Runtime.Procedures Buffer LazySignature)
    (honest : List Bool) (signed shared : Finset EnumeratedNetwork.Envelope)
    (kctx : Key → Ctx) (evt : Event)
    (env : Buffer) (key0 : Key) (iter : List Key)

    (h1 : sys = Network.procedures crypto honest signed shared)
    (h2 : ∀ k, TransmitsValid crypto (JoinProgram.codecAt codec k)
      (ProgramCodec.program prog (JoinProgram.codecAt codec k)))
    (h3 : JoinNetwork.EmptyIsInit prog)
    (h4 : (JoinProgram.setOf_ iter).card = iter.length)

    (h5 : ∀ k ∈ iter,
      if hk : k ∉ nodes then k ∉ nodes0.knode
      else ∃ h0 : k ∈ nodes0.knode, nodes0.knode.get k h0 =
                              nodes.get k (of_not_not hk)) :
    (let nodes' := (JoinProgram.handleKey prog nodes0.params pgen sys kctx evt
       nodes0.knode nodes env codec iter).1
     key0 ∉ iter → nodeOf prog pgen nodes0.params nodes' key0 =
         nodeOf prog pgen nodes0.params nodes key0) ∧

    (let codeck := JoinProgram.codecAt codec key0
     let eprog := ProgramCodec.program prog codeck
     let node := nodeOf prog pgen nodes0.params nodes key0
     let nodes' := (JoinProgram.handleKey prog nodes0.params pgen sys kctx evt
       nodes0.knode nodes env codec iter).1
     let inputx : Runtime.Input Buffer Ctx LazySignature :=
       { sys := sys, env := ∅, ctx := kctx key0, evt := JoinProgram.eventFor
           key0 codec.dec evt }

     let txs0 :=
         virtualHandleMessagesKey prog pgen codec nodes0 sys kctx evt env key0
     let txs := (JoinProgram.handleKey prog nodes0.params pgen sys kctx evt
       nodes0.knode nodes env codec iter).2

     key0 ∈ iter → nodeOf prog pgen nodes0.params nodes' key0 =
         (eprog.handle node inputx).1 ∧ txs0 ⊆ txs) ∧

    (let txs := (JoinProgram.handleKey prog nodes0.params pgen sys kctx evt
       nodes0.knode nodes env codec iter).2
     env ⊆ txs) := by
  subst h1
  induction iter generalizing nodes env with
  | nil =>
    dsimp only
    rw [handleKey_nil]
    exact ⟨fun _ => rfl, fun h => absurd h (by simp), le_refl _⟩
  | cons a t ih =>
    have hat : a ∉ t := head_not_in_tail a t h4
    have h4' : (JoinProgram.setOf_ t).card = t.length := tail_distinct a t h4
    have h5a := (key_cond_iff _ _ _).1 (h5 a (by simp))
    have hstep := handleKey_cons prog nodes0.params pgen
      (Network.procedures crypto honest signed shared)
      kctx evt nodes0.knode nodes env codec a t
    set node := (if hk :
      a ∈ nodes then nodes.get a hk else prog.init (pgen a nodes0.params))
      with hnode
    set inputk : Runtime.Input Buffer Ctx LazySignature :=
      { sys := Network.procedures crypto honest signed shared, env :=
          env, ctx := kctx a,
        evt := JoinProgram.eventFor a codec.dec evt } with hinputk
    set r := prog.handle (JoinProgram.codecAt codec a) node inputk with hr
    set nodes' := (if prog.empty (pgen a nodes0.params) r.1 = true
      then nodes.erase a else nodes.insert a r.1) with hn'
    have hr0 := transmitsValid_handle crypto _ _ (h2 a) node honest signed
      shared env (kctx a) (JoinProgram.eventFor a codec.dec evt)
    simp only [ProgramCodec.program] at hr0
    rw [← hinputk, ← hr] at hr0
    have h5' : ∀ k ∈ t,
        if hk : k ∉ nodes' then k ∉ nodes0.knode
        else ∃ h0 : k ∈ nodes0.knode, nodes0.knode.get k h0 =
                                 nodes'.get k (of_not_not hk) := by
      intro k hk
      rw [key_cond_iff, hn', step_map_get? _ _ _ _ _
          (fun he => hat (by subst he; exact hk))]
      exact (key_cond_iff _ _ _).1 (h5 k (by simp [hk]))
    obtain ⟨i1, i2, i3⟩ := ih nodes' r.2 h4' h5'
    dsimp only at i1 i2 i3 ⊢
    rw [hstep]
    have hnodeOf : nodeOf prog pgen nodes0.params nodes a = node := rfl
    have henv : env ⊆ r.2 := by rw [hr0]; exact Finset.subset_union_left
    refine ⟨?_, ?_, henv.trans i3⟩
    · intro hk0
      have hka : key0 ≠ a := fun he => hk0 (by simp [he])
      have hkt : key0 ∉ t := fun he => hk0 (by simp [he])
      rw [i1 hkt, hn', nodeOf_step_ne _ _ _ _ _ _ _ _ hka]
    · intro hk0
      by_cases ha : a = key0
      · subst ha
        rw [i1 hat, hn', nodeOf_step_eq _ _ _ _ _ _ h3, hnodeOf]
        refine ⟨by rw [hr0]; rfl, ?_⟩
        rw [virtualHandleMessagesKey_env prog pgen crypto codec nodes0 honest
          signed shared kctx evt env a (h2 a)]
        refine Finset.union_subset (henv.trans i3) (Finset.Subset.trans ?_ i3)
        have hv : virtualHandleMessagesKey prog pgen codec nodes0
            (Network.procedures crypto honest signed shared) kctx evt ∅ a =
            (prog.handle (JoinProgram.codecAt codec a) node
              { sys := Network.procedures crypto honest signed shared,
                  env := ∅, ctx := kctx a,
                evt := JoinProgram.eventFor a codec.dec evt }).2 := by
          simp only [virtualHandleMessagesKey, ProgramCodec.program]
          rw [map_get_dite, h5a, ← map_get_dite]
        rw [hv, hr0]
        exact Finset.subset_union_right
      · have hkt : key0 ∈ t := by simpa [Ne.symm ha] using hk0
        obtain ⟨j1, j2⟩ := i2 hkt
        rw [hn', nodeOf_step_ne _ _ _ _ _ _ _ _ (Ne.symm ha)] at j1
        refine ⟨j1, Finset.Subset.trans ?_ j2⟩
        rw [virtualHandleMessagesKey_env prog pgen crypto codec nodes0 honest
          signed shared kctx evt
          env key0 (h2 key0), virtualHandleMessagesKey_env prog pgen crypto
            codec nodes0 honest
          signed shared kctx evt r.2 key0 (h2 key0)]
        exact Finset.union_subset_union henv (le_refl _)

theorem handleIter_of {MParams Node Key Msg : Type} [DecidableEq Key]
    (choice : Finset Key → Key) (h : ValidChoice choice)
    (dec : Runtime.Message → Option (Key × Msg)) (iter0 : List Key)
    (nodes : JoinProgram.MapNode MParams Key Node) (evt : Event) :
    JoinProgram.setOf_
      (JoinProgram.handleIter choice dec iter0 nodes.knode (evt)) =
      virtualIter dec iter0 nodes evt ∧ (JoinProgram.setOf_
      (JoinProgram.handleIter choice dec iter0 nodes.knode (evt))).card =
      (JoinProgram.handleIter choice dec iter0 nodes.knode (evt)).length := by
  have hx : (JoinProgram.setOf_
      (if iter0.length =
          (JoinProgram.setOf_ iter0).card then iter0 else [])).card =
      (if iter0.length =
          (JoinProgram.setOf_ iter0).card then iter0 else []).length := by
    split
    · rename_i hh; exact hh.symm
    · simp [JoinProgram.setOf_, Dafny.Seq.set_]
  simp only [JoinProgram.handleIter, virtualIter]
  generalize
      (if iter0.length = (JoinProgram.setOf_ iter0).card then iter0 else []) =
      I at hx ⊢
  cases evt with
  | interrupt => exact ⟨rfl, hx⟩
  | message msg sigs =>
    dsimp only
    cases dec msg with
    | none => exact ⟨rfl, hx⟩
    | some km =>
      dsimp only
      by_cases hk : km.1 ∈ I
      · simp only [hk, not_true_eq_false, ite_false]
        exact ⟨(by trivial), hx⟩
      · simp only [hk, not_false_eq_true, ite_true]
        rw [setOf_concat, setOf_singleton]
        refine ⟨rfl, ?_⟩
        rw [Finset.union_comm, set_size_append_new _ _
            (by simpa [JoinProgram.setOf_] using hk), hx]
        simp

theorem virtualHandle_representation
    {MParams Params Node Ctx Nonce Key Msg : Type}
    [DecidableEq Key] (choice : Finset Key → Key)
    (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx LazySignature)
    (pgen : Key → MParams → Params) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Key × Msg))
    (nodes : JoinProgram.MapNode MParams Key Node)
    (input : Runtime.Input Buffer (JoinProgram.MapContext Key Ctx)
        LazySignature) (honest : List Bool)
    (signed shared : Finset EnumeratedNetwork.Envelope)

    (h1 : input.sys = Network.procedures crypto honest signed shared)
    (h2 : ValidChoice choice)
    (h3 : ∀ k, TransmitsValid crypto (JoinProgram.codecAt codec k)
      (ProgramCodec.program prog (JoinProgram.codecAt codec k)))
    (h4 : JoinNetwork.EmptyIsInit prog)
    (h5 : input.env = ∅) :
    VirtualHandle choice prog pgen codec nodes input := by
  obtain ⟨hset, hcard⟩ :=
      handleIter_of choice h2 codec.dec input.ctx.iter nodes input.evt
  have h5' : ∀ k ∈ JoinProgram.handleIter choice codec.dec input.ctx.iter
      nodes.knode input.evt,
      if hk : k ∉ nodes.knode then k ∉ nodes.knode
      else ∃ h0 : k ∈ nodes.knode, nodes.knode.get k h0 =
                                    nodes.knode.get k (of_not_not hk) :=
    fun k _ => (key_cond_iff _ _ _).2 rfl
  have hmem : ∀ k, k ∈ virtualIter codec.dec input.ctx.iter nodes input.evt ↔
      k ∈ JoinProgram.handleIter choice codec.dec input.ctx.iter nodes.knode
        input.evt := by
    intro k; rw [← hset]; simp [JoinProgram.setOf_]
  have hKN := fun key => virtualHandle_representation_key_node prog pgen
    crypto codec nodes
    nodes.knode input.sys honest signed shared input.ctx.kctx input.evt ∅
    key
    (JoinProgram.handleIter choice codec.dec input.ctx.iter nodes.knode
        input.evt) h1 h3 h4 hcard h5'
  simp only [VirtualHandle, VirtualHandleNode, VirtualHandleMessages,
    VirtualHandleMessagesKeys,
    VirtualHandleMessagesTransmissions, JoinProgram.handleHelper, h5,
    JoinProgram.MapNode.knode_mk, Dafny.DescMap.toMap_ofMap]
  refine ⟨⟨(by trivial), ?_, ?_⟩, ?_, ?_⟩
  · rw [← hset]
    exact virtualHandle_representation_key_set prog nodes.params pgen codec
      nodes.knode nodes.knode input.sys input.ctx.kctx input.evt ∅ _
  · intro key
    simp only [VirtualHandleNodeKey]
    obtain ⟨k1, k2, _⟩ := hKN key
    split
    next hk => exact (k2 ((hmem key).1 hk)).1
    next hk => exact k1 (fun h => hk ((hmem key).2 h))
  · intro key hk
    exact (hKN key).2.1 ((hmem key).1 hk) |>.2
  · intro tx htx
    have := virtualHandle_representation_key_transmission prog pgen crypto codec
      nodes nodes.knode input ∅ honest signed shared tx
      (JoinProgram.handleIter choice codec.dec input.ctx.iter nodes.knode
          input.evt) hcard h3 h5'
      (by rw [← h1]; exact htx)
    rcases this with h | ⟨key, hk, hm⟩
    · simp at h
    · exact ⟨key, (hmem key).2 hk, by rw [h1]; exact hm⟩

theorem pendingAt_sum {K M : Type} [DecidableEq K] (codec : Codec.Bytes (K × M))
    (k : K) (pending1 : Finset Network.MessageEvent)
    (pending2 : Finset Network.MessageEvent) :
    JoinNetwork.pendingAt codec (pending1 ∪ pending2) k =
      JoinNetwork.pendingAt codec pending1 k ∪ JoinNetwork.pendingAt codec
        pending2 k := by
  simp [JoinNetwork.pendingAt, Finset.filter_union, Finset.image_union]

theorem nodesAt_eq_map {MPP PP K N M C : Type} [DecidableEq K]
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)
    (pgen : K → MPP → PP) (nodes : List (Option (JoinProgram.MapNode MPP K N)))
    (k : K) : JoinNetwork.nodesAt prog pgen nodes k = nodes.map
        (Option.map (fun nd => nodeOf prog pgen nd.params nd.knode k)) := by
  apply List.ext_getElem
  · simp [JoinNetwork.nodesAt]
  · intro i h1 h2
    simp [JoinNetwork.nodesAt, Dafny.Seq.gen]
    have hi : i < nodes.length := by simpa using h2
    generalize nodes[i] = o
    cases o with
    | none => simp
    | some nd => simp only [Option.map_some, nodeOf]; split <;> rfl

theorem pendingAt_eq_filter {K M : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M))
    (pending : Finset Network.MessageEvent) (k : K) :
    JoinNetwork.pendingAt codec pending k = pending.filter
        (fun evt => ((JoinProgram.codecAt codec k).dec evt.msg).isSome) := by
  have hid : (fun evt : Network.MessageEvent =>
      Network.MessageEvent.mk evt.dest evt.src evt.msg evt.sigs) = id := by
    funext evt; cases evt; rfl
  simp only [JoinNetwork.pendingAt, hid, Finset.image_id]

theorem schedHandle_other {C NN : Type} (sched : Network.Schedule)
    (b : Prop) [Decidable b] (dest : Nat) (ctx : C) : Network.schedHandle sched
      (if b then (Network.Transition.local_ dest ctx .interrupt :
                  Network.Transition C NN)
       else .global .noop) = sched := by
  split <;> rfl

theorem scheduleAt_schedHandle {K M C NN : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M)) (sched : Network.Schedule)
    (tr : Network.Transition (JoinProgram.MapContext K C) NN) (k : K) :
    JoinNetwork.scheduleAt codec (Network.schedHandle sched tr) k =
      Network.schedHandle (JoinNetwork.scheduleAt codec sched k)
        (JoinNetwork.baseTransitionAt codec tr k) := by
  cases tr with
  | global g => rfl
  | local_ dest ctx l =>
    cases l with
    | interrupt =>
      simp only [JoinNetwork.baseTransitionAt]
      split_ifs <;> rfl
    | message s m p =>
      have hpk :
          ∀ (P : Finset Network.MessageEvent) (mevt : Network.MessageEvent),
          mevt.msg = m → ((JoinProgram.codecAt codec k).dec m).isSome = false →
          JoinNetwork.pendingAt codec (P \ {mevt}) k =
            JoinNetwork.pendingAt codec P k := by
        intro P mevt hm hd
        rw [pendingAt_eq_filter, pendingAt_eq_filter]
        ext e
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨h1, ?_⟩, h2⟩
          rintro rfl
          rw [hm, hd] at h2
          exact Bool.false_ne_true h2
      simp only [JoinNetwork.baseTransitionAt]
      cases hd : codec.dec m with
      | none =>
        have hdk : ((JoinProgram.codecAt codec k).dec m).isSome = false := by
          simp [JoinProgram.codecAt, JoinProgram.decoderAt, hd]
        simp only
        rw [schedHandle_other]
        simp only [Network.schedHandle, JoinNetwork.scheduleAt]
        rw [hpk _ _ rfl hdk]
      | some km =>
        simp only
        by_cases hk : km.1 = k
        · simp only [hk, ite_true, Network.schedHandle, JoinNetwork.scheduleAt]
          rw [pendingAt_eq_filter, pendingAt_eq_filter]
          congr 1
          ext e
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
          tauto
        · have hdk : ((JoinProgram.codecAt codec k).dec m).isSome = false := by
            simp [JoinProgram.codecAt, JoinProgram.decoderAt, hd, hk]
          simp only [hk, ite_false]
          rw [schedHandle_other]
          simp only [Network.schedHandle, JoinNetwork.scheduleAt]
          rw [hpk _ _ rfl hdk]

theorem scheduleAt_schedTransmit {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members) {K M : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M))
    (sched : Network.Schedule) (buf bufk : Buffer) (dest : Nat) (k : K)
    (hs : JoinNetwork.signedAt codec (Network.sealMessages buf dest) k =
      Network.sealMessages bufk dest)
    (hsh : JoinNetwork.signedAt codec (Network.sealShares buf dest) k =
      Network.sealShares bufk dest) (hp : JoinNetwork.pendingAt codec
      (Network.transmitMessages crypto addr buf dest) k =
      Network.transmitMessages crypto addr bufk dest) :
    JoinNetwork.scheduleAt codec (Network.schedTransmit crypto addr sched buf
        dest) k =
      Network.schedTransmit crypto addr (JoinNetwork.scheduleAt codec sched k)
        bufk dest := by
  simp only [Network.schedTransmit, JoinNetwork.scheduleAt, signedAt_sum,
    signedAt_sum, pendingAt_sum, hs, hsh, hp]

theorem schedTransmit_empty {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members)
    (sched : Network.Schedule) (dest : Nat) :
    Network.schedTransmit crypto addr sched ∅ dest = sched := by
  cases sched
  simp only [Network.schedTransmit, Network.sealMessages, Network.sealShares,
    Network.transmitMessages,
    Finset.biUnion_empty, Finset.union_empty]

theorem nextState_local_nok {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : Network.Addresses crypto.members)
    (handle : Network.Handler Node Context Nonce)
    (st : Network.State Node) (dest : Nat)
    (ctx : Context) (l : Network.LocalTransition Nonce)
    (h : ¬ Network.TransitionOk st (Network.Transition.local_ dest ctx l)) :
    Network.nextState crypto addr handle st
      (Network.Transition.local_ dest ctx l) =
      { st with sched := Network.schedHandle st.sched
                 (Network.Transition.local_ dest ctx l) } := by
  unfold Network.nextState
  rw [dite_eq_left h]
  cases l <;> rfl

theorem nextState_local_ok {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : Network.Addresses crypto.members)
    (handle : Network.Handler Node Context Nonce)
    (st : Network.State Node) (dest : Nat)
    (ctx : Context) (l : Network.LocalTransition Nonce)
    (h : Network.TransitionOk st (Network.Transition.local_ dest ctx l)) :
    Network.nextState crypto addr handle st
        (Network.Transition.local_ dest ctx l) =
      let procs := Network.procedures crypto (Network.honestNodes st.nodes)
        st.sched.signed st.sched.shared
      let input : Runtime.Input Buffer Context LazySignature :=
        { sys := procs, env := ∅, ctx := ctx,
          evt := Network.transitionEvent crypto
            (Network.Transition.local_ dest ctx l) }
      let r := handle (st.nodes[dest]!.get h.2) input
      { sched := Network.schedTransmit crypto addr
          (Network.schedHandle st.sched (Network.Transition.local_ dest ctx l))
            r.2 dest,
        nodes := st.nodes.set dest (some r.1) } := by
  unfold Network.nextState
  rw [dite_eq_right (not_not.2 h)]

theorem baseTransitionAt_shape {K M C NN : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M))
    (dest : Nat) (ctx : JoinProgram.MapContext K C)
    (l : Network.LocalTransition NN) (k : K) :
    JoinNetwork.baseTransitionAt codec (Network.Transition.local_ dest ctx l)
      k = .global .noop ∨ ∃ lk, JoinNetwork.baseTransitionAt codec
        (Network.Transition.local_ dest ctx l) k =
        .local_ dest (ctx.kctx k) lk := by
  cases l with
  | interrupt =>
    simp only [JoinNetwork.baseTransitionAt]
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩
  | message s m p =>
    simp only [JoinNetwork.baseTransitionAt]
    split <;> split_ifs <;> first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩

theorem baseTransitionAt_local {MPP K N M C NN : Type} [DecidableEq K]
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (K × M)) (dest : Nat)
    (ctx : JoinProgram.MapContext K C) (l : Network.LocalTransition NN)
    (node : JoinProgram.MapNode MPP K N) (k : K) :
    (JoinNetwork.baseTransitionAt codec (Network.Transition.local_ dest ctx l)
      k = .global .noop ∧
      k ∉ virtualIter codec.dec ctx.iter node (Network.transitionEvent crypto
            (Network.Transition.local_ dest ctx l))) ∨
    ∃ lk, JoinNetwork.baseTransitionAt codec
        (Network.Transition.local_ dest ctx l) k =
        .local_ dest (ctx.kctx k) lk ∧ Network.transitionEvent crypto
          (Network.Transition.local_ dest (ctx.kctx k) lk :
              Network.Transition C NN) =
        JoinProgram.eventFor k codec.dec (Network.transitionEvent crypto
              (Network.Transition.local_ dest ctx l)) ∧
      k ∈ virtualIter codec.dec ctx.iter node (Network.transitionEvent crypto
              (Network.Transition.local_ dest ctx l)) := by
  cases l with
  | interrupt =>
    simp only [JoinNetwork.baseTransitionAt,
        Network.transitionEvent, virtualIter]
    generalize (if ctx.iter.length = (JoinProgram.setOf_ ctx.iter).card
      then ctx.iter else []) = I
    by_cases hk : k ∈ I
    · right
      refine ⟨.interrupt, by simp [hk], rfl, by simp [JoinProgram.setOf_, hk]⟩
    · left
      exact ⟨by simp [hk], by simp [JoinProgram.setOf_, hk]⟩
  | message s m p =>
    simp
      only [JoinNetwork.baseTransitionAt, Network.transitionEvent, virtualIter,
      JoinProgram.eventFor]
    generalize (if ctx.iter.length = (JoinProgram.setOf_ ctx.iter).card
      then ctx.iter else []) = I
    cases hd : codec.dec m with
    | none =>
      simp only
      by_cases hk : k ∈ I
      · right
        refine ⟨.interrupt, by simp [hk], rfl, by simp [JoinProgram.setOf_, hk]⟩
      · left
        exact ⟨by simp [hk], by simp [JoinProgram.setOf_, hk]⟩
    | some km =>
      simp only
      by_cases hkm : km.1 = k
      · right
        refine ⟨.message s m p, by simp [hkm], by simp [hkm], ?_⟩
        split <;> simp [JoinProgram.setOf_, hkm]; simp_all
      · by_cases hk : k ∈ I
        · right
          refine ⟨.interrupt, by simp [hkm, hk], by simp [hkm], ?_⟩
          split <;> simp [JoinProgram.setOf_, hk]
        · left
          refine ⟨by simp [hkm, hk], ?_⟩
          split <;> simp [JoinProgram.setOf_, hk, Ne.symm hkm]

theorem key_buffer {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members)
    {K M : Type} [DecidableEq K] (codec : Codec.Bytes (K × M))
    (hc : CodecPreservesKey codec) (k : K) (buf bufk : Buffer)
    (iterV : Finset K) (V : K → Buffer) (dest : Nat)
    (T1 : ∀ tx ∈ buf, ∃ key, key ∈ iterV ∧ tx ∈ V key)
    (T3 : ∀ key, NetworkAbstraction.TransmissionEncodingValidBuffer
      (JoinProgram.codecAt codec key) (V key)) (hk : k ∈ iterV → bufk = V k)
    (hsub : bufk ⊆ buf)
    (hbk : NetworkAbstraction.TransmissionEncodingValidBuffer
      (JoinProgram.codecAt codec k)
      bufk) : JoinNetwork.signedAt codec (Network.sealMessages buf dest) k =
      Network.sealMessages bufk dest ∧
    JoinNetwork.pendingAt codec (Network.transmitMessages crypto addr buf dest)
        k = Network.transmitMessages crypto addr bufk dest := by
  constructor
  · rw [signedAt_eq_filter]
    ext e
    simp only [Finset.mem_filter, Network.mem_sealMessages]
    constructor
    · rintro ⟨⟨hs, tx, htx, hm⟩, hd⟩
      obtain ⟨key, hkey, hv⟩ := T1 tx htx
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hm
      have henc := (T3 key tx hv).2 i hi
      rw [he] at henc
      have hkk : key = k := (decode_at_iff codec hc key k _ henc).1 hd
      subst hkk
      exact ⟨hs, tx, by rw [hk hkey]; exact hv, hm⟩
    · rintro ⟨hs, tx, htx, hm⟩
      refine ⟨⟨hs, tx, hsub htx, hm⟩, ?_⟩
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hm
      have henc := (hbk tx htx).2 i hi
      rw [he] at henc
      exact (decode_at_iff codec hc k k _ henc).2 rfl
  · rw [pendingAt_eq_filter]
    ext e
    simp only [Finset.mem_filter, Network.mem_transmitMessages]
    constructor
    · rintro ⟨⟨tx, htx, d, hd', rfl⟩, hd⟩
      obtain ⟨key, hkey, hv⟩ := T1 tx htx
      have hkk : key = k :=
          (decode_at_iff codec hc key k _ (T3 key tx hv).1).1 hd
      subst hkk
      exact ⟨tx, by rw [hk hkey]; exact hv, d, hd', rfl⟩
    · rintro ⟨tx, htx, d, hd', rfl⟩
      exact ⟨⟨tx, hsub htx, d, hd', rfl⟩,
          (decode_at_iff codec hc k k _ (hbk tx htx).1).2 rfl⟩

theorem key_buffer_shared {K M : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M))
    (hc : CodecPreservesKey codec) (k : K) (buf bufk : Buffer)
    (iterV : Finset K) (V : K → Buffer) (dest : Nat)
    (T1 : ∀ tx ∈ buf, ∃ key, key ∈ iterV ∧ tx ∈ V key)
    (T3 : ∀ key, NetworkAbstraction.TransmissionEncodingValidBuffer
      (JoinProgram.codecAt codec key) (V key)) (hk : k ∈ iterV → bufk = V k)
    (hsub : bufk ⊆ buf)
    (hbk : NetworkAbstraction.TransmissionEncodingValidBuffer
      (JoinProgram.codecAt codec k)
      bufk) : JoinNetwork.signedAt codec (Network.sealShares buf dest) k =
      Network.sealShares bufk dest := by
  rw [signedAt_eq_filter]
  ext e
  simp only [Finset.mem_filter, Network.mem_sealShares]
  constructor
  · rintro ⟨⟨hs, tx, htx, hm⟩, hd⟩
    obtain ⟨key, hkey, hv⟩ := T1 tx htx
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hm
    have henc := (T3 key tx hv).2 i hi
    rw [he] at henc
    have hkk : key = k := (decode_at_iff codec hc key k _ henc).1 hd
    subst hkk
    exact ⟨hs, tx, by rw [hk hkey]; exact hv, hm⟩
  · rintro ⟨hs, tx, htx, hm⟩
    refine ⟨⟨hs, tx, hsub htx, hm⟩, ?_⟩
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hm
    have henc := (hbk tx htx).2 i hi
    rw [he] at henc
    exact (decode_at_iff codec hc k k _ henc).2 rfl

theorem nextState_noop {Node Context Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members)
    (handle : Network.Handler Node Context Nonce) (st : Network.State Node) :
    Network.nextState crypto addr handle st
      (Network.Transition.global .noop : Network.Transition Context Nonce) =
        st := by
  unfold Network.nextState
  rw [dite_eq_right (by simp [Network.TransitionOk])]

theorem transmitsValid_signed {K M PP N C NN : Type} [DecidableEq K]
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (K × M)) (k : K)
    (prog : Network.Program PP N C)
    (h : TransmitsValid crypto (JoinProgram.codecAt codec k) prog) (node : N)
    (honest : List Bool) (signed shared : Finset EnumeratedNetwork.Envelope)
    (env : Buffer) (ctx : C) (evt : Event) : prog.handle node
        { sys := Network.procedures crypto honest signed shared, env :=
            env, ctx := ctx,
          evt := evt } =
      prog.handle node
        { sys := Network.procedures crypto honest
            (JoinNetwork.signedAt codec signed k)
            (JoinNetwork.signedAt codec shared k),
          env := env, ctx := ctx, evt := evt } := by
  let input : Runtime.Input Buffer C LazySignature :=
    { sys := Network.procedures crypto honest signed shared, env := env,
      ctx := ctx, evt := evt }
  exact (h node input honest signed shared).2.1

theorem transmitsValid_enc {PP N C NN M : Type} (crypto : Cryptosystem NN)
    (codec : Codec.Bytes M) (prog : Network.Program PP N C)
    (h : TransmitsValid crypto codec prog) (node : N) (honest : List Bool)
    (signed shared : Finset EnumeratedNetwork.Envelope) (ctx : C)
    (evt : Event) :
    NetworkAbstraction.TransmissionEncodingValidBuffer codec (prog.handle node
        { sys := Network.procedures crypto honest signed shared, env := ∅,
            ctx := ctx,
          evt := evt }).2 := by
  let input : Runtime.Input Buffer C LazySignature :=
    { sys := Network.procedures crypto honest signed shared, env := ∅,
      ctx := ctx, evt := evt }
  exact (h node input honest signed shared).2.2

theorem composition_next_k {MPP PP N M C NN K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes (K × M))

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (st : Network.State (JoinProgram.MapNode MPP K N))
    (tr : Network.Transition (JoinProgram.MapContext K C) NN)
    (k : K)

    (h1 : CodecPreservesKey codec)
    (h2 : ValidChoice choice)
    (h3 : ∀ k, TransmitsValid crypto (JoinProgram.codecAt codec k)
      (ProgramCodec.program prog (JoinProgram.codecAt codec k)))
    (h4 : JoinNetwork.EmptyIsInit prog) :
    let mprog := JoinProgram.compile choice prog pgen
    let eprog := ProgramCodec.program (prog := mprog) (codec := codec)
    let cspec := SimpleNetwork.spec eprog crypto addr keys

    let trk := JoinNetwork.baseTransitionAt codec tr k
    let codeck := JoinProgram.codecAt codec k
    let paramsk := JoinNetwork.computeParams keys pgen k
    let eprogk := ProgramCodec.program prog codeck
    let cspeck := SimpleNetwork.spec eprogk crypto addr paramsk

    let st' := cspec.next st tr
    let stk := JoinNetwork.stateAt codec prog pgen st k
    let stk' := JoinNetwork.stateAt codec prog pgen st' k

    stk' = cspeck.next stk trk := by
  dsimp only
  simp only [SimpleNetwork.spec, Network.next]
  cases tr with
  | global g =>
    cases g with
    | noop =>
      simp only [JoinNetwork.baseTransitionAt]
      rw [nextState_noop, nextState_noop]
  | local_ dest ctx l =>
    have hstkn : (JoinNetwork.stateAt codec prog pgen st k).nodes = st.nodes.map
          (Option.map (fun nd => nodeOf prog pgen nd.params nd.knode k)) :=
      nodesAt_eq_map prog pgen st.nodes k
    have hlen : (JoinNetwork.stateAt codec prog pgen st k).nodes.length =
        st.nodes.length := by rw [hstkn, List.length_map]
    have hhon :
        Network.honestNodes (JoinNetwork.stateAt codec prog pgen st k).nodes =
        Network.honestNodes st.nodes := by
      rw [hstkn, honestNodes_map]
    have hE1 := scheduleAt_schedHandle codec st.sched
        (Network.Transition.local_ dest ctx l) k
    by_cases hok :
        Network.TransitionOk st (Network.Transition.local_ dest ctx l)
    · obtain ⟨node, hnode⟩ := Option.isSome_iff_exists.1 hok.2
      have hdl : dest < st.nodes.length := hok.1
      have hget : (st.nodes[dest]!).get hok.2 = node :=
          option_get_eq _ _ _ hnode
      have hstkd : (JoinNetwork.stateAt codec prog pgen st k).nodes[dest]! =
          some (nodeOf prog pgen node.params node.knode k) := by
        rw [hstkn, List.getElem!_map_optionMap, hnode]; rfl
      rw [nextState_local_ok _ _ _ _ _ _ _ hok]
      dsimp only
      rw [hget]
      set procs := Network.procedures crypto (Network.honestNodes st.nodes)
        st.sched.signed st.sched.shared
        with hprocs
      set evt := Network.transitionEvent crypto
          (Network.Transition.local_ dest ctx l) with hevt0
      set iterV := virtualIter codec.dec ctx.iter node evt with hiterV
      set r := ((ProgramCodec.program
        (JoinProgram.compile choice prog pgen) codec)).handle node
        { sys := procs, env := ∅, ctx := ctx, evt := evt } with hr
      have hVH :=
        virtualHandle_representation choice prog pgen crypto codec node
        { sys := procs, env := ∅, ctx := ctx, evt := evt }
          (Network.honestNodes st.nodes)
        st.sched.signed st.sched.shared rfl h2 h3 h4 rfl
      obtain ⟨⟨hpar, -, hnk⟩, hmk, hmt⟩ := hVH
      have hpar' : r.1.params = node.params := hpar
      have hnkk : nodeOf prog pgen r.1.params r.1.knode k =
          if k ∈ iterV then
            (((ProgramCodec.program prog (JoinProgram.codecAt codec k))).handle
              (nodeOf prog pgen node.params node.knode k)
              { sys := procs, env := ∅, ctx := ctx.kctx k,
                evt := JoinProgram.eventFor k codec.dec evt }).1
          else nodeOf prog pgen node.params node.knode k := by
        have := hnk k
        change VirtualHandleNodeKey prog pgen codec node
          { sys := procs, env := ∅, ctx := ctx, evt := evt } k
          (nodeOf prog pgen r.1.params r.1.knode k) at this
        unfold VirtualHandleNodeKey at this
        dsimp only at this
        split_ifs at this ⊢ <;> exact this
      let V : K → Buffer := fun key =>
        virtualHandleMessagesKey prog pgen codec node procs ctx.kctx evt ∅ key
      have T1 : ∀ tx ∈ r.2, ∃ key, key ∈ iterV ∧ tx ∈ V key := hmt
      have T2 : ∀ key ∈ iterV, V key ⊆ r.2 := hmk
      have T3 : ∀ key, NetworkAbstraction.TransmissionEncodingValidBuffer
          (JoinProgram.codecAt codec key) (V key) := fun key =>
        transmitsValid_enc crypto _ _ (h3 key) _ _ _ _ _ _
      have hnodes :
          ∀ x, JoinNetwork.nodesAt prog pgen (st.nodes.set dest (some x)) k =
          (JoinNetwork.stateAt codec prog pgen st k).nodes.set dest
            (some (nodeOf prog pgen x.params x.knode k)) := by
        intro x
        rw [hstkn, nodesAt_eq_map, List.map_set]
        rfl
      rcases baseTransitionAt_local crypto codec dest ctx l node k with
        ⟨hN, hkV⟩ | ⟨lk, hL, hevt, hkV⟩
      ·
        rw [hN, nextState_noop]
        have KB := key_buffer crypto addr codec h1 k r.2 ∅ iterV V dest T1 T3
          (fun h => absurd h hkV) (Finset.empty_subset _)
            (fun tx h => by simp at h)
        have KBs := key_buffer_shared codec h1 k r.2 ∅ iterV V dest T1 T3
          (fun h => absurd h hkV) (Finset.empty_subset _)
            (fun tx h => by simp at h)
        simp only [JoinNetwork.stateAt] at hE1 hnodes ⊢
        rw [scheduleAt_schedTransmit crypto addr codec _ r.2 ∅ dest
          k KB.1 KBs KB.2, schedTransmit_empty, hE1, hN, hnodes]
        have hk1 : nodeOf prog pgen r.1.params r.1.knode k =
            nodeOf prog pgen node.params node.knode k := by
          rw [hnkk, ite_eq_right hkV]
        rw [hk1]
        congr 1
        apply list_set_self _ _ _ (by
          have := hlen; simp only [JoinNetwork.stateAt]
              at this; rw [this]; exact hdl)
        have := hstkd
        simp only [JoinNetwork.stateAt] at this
        exact this
      · rw [hL]
        have hokk :
            Network.TransitionOk (JoinNetwork.stateAt codec prog pgen st k)
            (Network.Transition.local_ dest (ctx.kctx k) lk) :=
          ⟨hlen.symm ▸ hdl, by rw [hstkd]; rfl⟩
        rw [nextState_local_ok _ _ _ _ _ _ _ hokk]
        dsimp only
        rw [option_get_eq _ _ _ hstkd, hhon]
        have hRK :
            ((ProgramCodec.program prog (JoinProgram.codecAt codec k))).handle
            (nodeOf prog pgen node.params node.knode k)
            { sys := Network.procedures crypto (Network.honestNodes st.nodes)
                (JoinNetwork.stateAt codec prog pgen st k).sched.signed
                (JoinNetwork.stateAt codec prog pgen st k).sched.shared,
              env := ∅, ctx := ctx.kctx k,
              evt := Network.transitionEvent crypto
                  (Network.Transition.local_ dest (ctx.kctx k) lk) } =
            ((ProgramCodec.program prog (JoinProgram.codecAt codec k))).handle
              (nodeOf prog pgen node.params node.knode k)
              { sys := procs, env := ∅, ctx := ctx.kctx k,
                evt := JoinProgram.eventFor k codec.dec evt } := by
          rw [hevt]
          exact (transmitsValid_signed crypto codec k _ (h3 k) _ _ _ _ _ _
            _).symm
        rw [hRK]
        set bufk :=
          (((ProgramCodec.program prog (JoinProgram.codecAt codec k))).handle
          (nodeOf prog pgen node.params node.knode k)
          { sys := procs, env := ∅, ctx := ctx.kctx k,
            evt := JoinProgram.eventFor k codec.dec evt }).2 with hbufk
        have hbV : bufk = V k := rfl
        have hsub : bufk ⊆ r.2 := by rw [hbV]; exact T2 k hkV
        have KB := key_buffer crypto addr codec h1 k r.2 bufk iterV V dest T1 T3
          (fun _ => hbV) hsub (hbV ▸ T3 k)
        have KBs := key_buffer_shared codec h1 k r.2 bufk iterV V dest T1 T3
          (fun _ => hbV) hsub (hbV ▸ T3 k)
        simp only [JoinNetwork.stateAt] at hE1 hnodes ⊢
        rw [scheduleAt_schedTransmit crypto addr codec _ r.2 bufk dest
            k KB.1 KBs KB.2, hE1, hL, hnodes]
        congr 3
        rw [hnkk, ite_eq_left hkV]
    · rw [nextState_local_nok _ _ _ _ _ _ _ hok]
      rcases baseTransitionAt_shape codec dest ctx l k with hN | ⟨lk, hL⟩
      · rw [hN, nextState_noop]
        simp only [JoinNetwork.stateAt] at hE1 ⊢
        rw [hE1, hN]
        rfl
      · have hnok :
            ¬ Network.TransitionOk (JoinNetwork.stateAt codec prog pgen st k)
            (Network.Transition.local_ dest (ctx.kctx k) lk) := by
          intro hk
          apply hok
          refine ⟨hlen ▸ hk.1, ?_⟩
          have := hk.2
          rw [hstkn, List.getElem!_map_optionMap] at this
          simpa using this
        rw [hL, nextState_local_nok _ _ _ _ _ _ _ hnok]
        simp only [JoinNetwork.stateAt] at hE1 ⊢
        rw [hE1, hL]

def MapCond {K M C NN AS AT : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M))
    (cond : K → AS → AbstractNetwork.Transition C NN AT → Prop)
    (ast : K → Option AS)
    (atr : AbstractNetwork.Transition (JoinProgram.MapContext K C) NN
      (K → AT)) : Prop :=
  ∀ k, ∀ h : Dafny.IMap.Mem ast k,
    cond k (Dafny.IMap.get ast k h) (JoinNetwork.transitionAt codec atr k)

theorem mapCond_at {MPP PP N M C NN AS AT AF P K : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M)) (prog : ProgramCodec.ProgramT PP N Buffer M
        C LazySignature) (pgen : K → MPP → PP)
    (ref0 : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)
    (cond : K → AS → AbstractNetwork.Transition C NN AT → Prop)
    (st : Network.State (JoinProgram.MapNode MPP K N))
    (tr : Network.Transition (JoinProgram.MapContext K C) NN) (k : K)
    (h : MapCond codec cond ((JoinNetwork.compose prog pgen ref0 codec).st st)
      (NetworkAbstraction.interpretTransition
        (JoinNetwork.compose prog pgen ref0 codec).tr st tr)) :
    cond k ((ref0 k (JoinProgram.codecAt codec k)).st
        (JoinNetwork.stateAt codec prog pgen st k))
      (NetworkAbstraction.interpretTransition
        (ref0 k (JoinProgram.codecAt codec k)).tr
        (JoinNetwork.stateAt codec prog pgen st k)
        (JoinNetwork.baseTransitionAt codec tr k)) := by
  have := h k (show Dafny.IMap.Mem
    (JoinNetwork.interpretState codec prog pgen ref0 st) k from rfl)
  simp only [NetworkAbstraction.interpretTransition]
  simp only [JoinNetwork.compose, JoinNetwork.interpretState,
    JoinNetwork.interpretTransition, JoinNetwork.transitionAt,
    NetworkAbstraction.interpretTransition, Dafny.IMap.get, Option.get_some]
    at this
  exact this

theorem composition_invarOkNext {MPP PP N M C NN AS AT AF P K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes (K × M))
    (eqv : K → C → C → Prop)

    (ref0 : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (spec : K → Codec.Bytes M → SimpleSpec.T AS
        (AbstractNetwork.Transition C NN AT) AF)
    (xinvar : K → Codec.Bytes M → Network.State N → AS → Prop)
    (cond : K → AS → AbstractNetwork.Transition C NN AT → Prop)

    (h1 : ∀ k, NetworkAbstraction.SoundnessConditions crypto
      addr (JoinProgram.codecAt codec k)
      (eqv k) (JoinNetwork.computeParams keys pgen k) (ref0 k) prog
        (spec k) (xinvar k) (cond k))

    (h2 : CodecPreservesKey codec)
    (h3 : ValidChoice choice)
    (h4 : ∀ k, TransmitsValid crypto (JoinProgram.codecAt codec k)
      ((ProgramCodec.program prog (JoinProgram.codecAt codec k))))
    (h5 : JoinNetwork.EmptyIsInit prog) :
    let mref := JoinNetwork.compose prog pgen ref0
    let eref := mref codec

    let mspec := mapAbstractSpec spec
    let aspec := mspec codec

    let mprog := JoinProgram.compile choice prog pgen
    let eprog := (ProgramCodec.program (prog := mprog) (codec := codec))

    let mxinvar := MapCrossInvar codec prog pgen xinvar

    ∀ st tr, NetworkAbstraction.InvarOkNextAt crypto addr codec eref.st eref.tr
        eref.Invar aspec.next eprog.handle mxinvar (MapCond codec cond)
        st tr := by
  dsimp only
  intro st tr
  simp only [NetworkAbstraction.InvarOkNextAt]
  rintro ⟨hinv, hx, hcond⟩
  simp only [MapCrossInvar]
  intro k hk
  have hN := (h1 k).2.2.1 (JoinNetwork.stateAt codec prog pgen st k)
    (JoinNetwork.baseTransitionAt codec tr k)
  have hinvk : (ref0 k (JoinProgram.codecAt codec k)).Invar
      (JoinNetwork.stateAt codec prog pgen st k) := hinv k
  have hxk : xinvar k (JoinProgram.codecAt codec k)
      (JoinNetwork.stateAt codec prog pgen st k)
      ((ref0 k (JoinProgram.codecAt codec k)).st
          (JoinNetwork.stateAt codec prog pgen st k)) :=
    hx k rfl
  have := hN ⟨hinvk, hxk, mapCond_at codec prog pgen ref0 cond st tr k hcond⟩
  simp only [AbstractNetwork.nextHelper, NetworkAbstraction.interpretState,
    NetworkAbstraction.interpretTransition] at this hk ⊢
  have hS : JoinNetwork.stateAt codec prog pgen
      (Network.next crypto addr (ProgramCodec.program
          (JoinProgram.compile choice prog pgen) codec).handle st tr) k =
      Network.next crypto addr
        (ProgramCodec.program prog (JoinProgram.codecAt codec k)).handle
        (JoinNetwork.stateAt codec prog pgen st k)
        (JoinNetwork.baseTransitionAt codec tr k) :=
    composition_next_k choice keys pgen crypto addr codec prog st tr k h2 h3 h4
      h5
  convert this using 2
  simp [Dafny.IMap.get, Dafny.IMap.Mem, mapAbstractSpec, JoinNetwork.next,
    JoinNetwork.compose,
    JoinNetwork.interpretState, JoinNetwork.interpretTransition,
      JoinNetwork.transitionAt]

noncomputable def PartialSoundnessConditionsInit
    {MPP PP N M C NN AS AT AF P K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes (K × M))

    (ref0 : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (spec : K → Codec.Bytes M → SimpleSpec.T AS
        (AbstractNetwork.Transition C NN AT) AF) :
    Prop :=
  let mref := JoinNetwork.compose prog pgen ref0
  let mprog := JoinProgram.compile choice prog pgen
  let mspec := mapAbstractSpec spec

  let eref := mref codec
  let eprog := (ProgramCodec.program (prog := mprog) (codec := codec))

  let ref := NetworkAbstraction.innerRefinement eref
  let cspec := SimpleNetwork.spec eprog crypto addr keys
  let aspec := mspec codec

  (∀ st, SimpleInductive.RefinesInit ref cspec aspec st)

noncomputable def PartialSoundnessConditionsNext
    {MPP PP N M C NN AS AT AF P K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes (K × M))

    (ref0 : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (spec : K → Codec.Bytes M → SimpleSpec.T AS
        (AbstractNetwork.Transition C NN AT) AF)
    (cond : K → AS → AbstractNetwork.Transition C NN AT → Prop) :
    Prop :=
  let mref := JoinNetwork.compose prog pgen ref0
  let mprog := JoinProgram.compile choice prog pgen
  let mspec := mapAbstractSpec spec

  let eref := mref codec
  let eprog := (ProgramCodec.program (prog := mprog) (codec := codec))

  let ref := NetworkAbstraction.innerSemirefinement (MapCond codec cond) eref
  let cspec := SimpleNetwork.spec eprog crypto addr keys
  let aspec := mspec codec

  (∀ st tr, SimpleInductive.SemirefinesLocal ref cspec aspec st tr)

noncomputable def PartialSoundnessConditionsFair
    {MPP PP N M C NN AS AT AF P K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes (K × M))

    (ref0 : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (spec : K → Codec.Bytes M → SimpleSpec.T AS
        (AbstractNetwork.Transition C NN AT) AF)
    (cond : K → AS → AbstractNetwork.Transition C NN AT → Prop) :
    Prop :=
  let mref := JoinNetwork.compose prog pgen ref0
  let mprog := JoinProgram.compile choice prog pgen
  let mspec := mapAbstractSpec spec

  let eref := mref codec
  let eprog := (ProgramCodec.program (prog := mprog) (codec := codec))

  let ref := NetworkAbstraction.innerSemirefinement (MapCond codec cond) eref
  let cspec := SimpleNetwork.spec eprog crypto addr keys
  let aspec := mspec codec

  (∀ atask st tr, SimpleInductive.SemirefinesTask ref cspec aspec atask st tr)

noncomputable def PartialSoundnessConditionsInvarInit
    {MPP PP N M C NN AS AT AF P K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN)
    (codec : Codec.Bytes (K × M))

    (ref0 : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (xinvar : K → Codec.Bytes M → Network.State N → AS → Prop) : Prop :=
  let mref := JoinNetwork.compose prog pgen ref0
  let mprog := JoinProgram.compile choice prog pgen
  let mxinvar := MapCrossInvar codec prog pgen xinvar

  let eref := mref codec
  let eprog := (ProgramCodec.program (prog := mprog) (codec := codec))

  (∀ st, NetworkAbstraction.InvarOkInitAt codec keys eref.st
      eprog.init mxinvar st)

noncomputable def PartialSoundnessConditionsInvarNext
    {MPP PP N M C NN AS AT AF P K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes (K × M))

    (ref0 : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (spec : K → Codec.Bytes M → SimpleSpec.T AS
        (AbstractNetwork.Transition C NN AT) AF)
    (xinvar : K → Codec.Bytes M → Network.State N → AS → Prop)
    (cond : K → AS → AbstractNetwork.Transition C NN AT → Prop) : Prop :=
  let mref := JoinNetwork.compose prog pgen ref0
  let mprog := JoinProgram.compile choice prog pgen
  let mspec := mapAbstractSpec spec
  let mxinvar := MapCrossInvar codec prog pgen xinvar

  let eref := mref codec
  let eprog := (ProgramCodec.program (prog := mprog) (codec := codec))

  let aspec := mspec codec

  (∀ st tr, NetworkAbstraction.InvarOkNextAt crypto addr codec eref.st eref.tr
      eref.Invar aspec.next eprog.handle mxinvar (MapCond codec cond) st tr)

noncomputable def PartialSoundnessConditions
    {MPP PP N M C NN AS AT AF P K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes (K × M))
    (eqv : K → C → C → Prop)

    (ref0 : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (spec : K → Codec.Bytes M → SimpleSpec.T AS
        (AbstractNetwork.Transition C NN AT) AF)
    (xinvar : K → Codec.Bytes M → Network.State N → AS → Prop)
    (cond : K → AS → AbstractNetwork.Transition C NN AT → Prop) : Prop :=
  let mref := JoinNetwork.compose prog pgen ref0
  let eref := mref codec
  let ref := NetworkAbstraction.innerRefinement eref

  let mprog := JoinProgram.compile choice prog pgen
  let eprog := (ProgramCodec.program (prog := mprog) (codec := codec))

  Order.WellFounded ref.Less ∧
  NetworkAbstraction.ProgramHandleValid eprog.handle crypto codec
      (JoinNetwork.MapContextEquiv eqv) ∧
  PartialSoundnessConditionsInit choice keys pgen crypto addr codec
      ref0 prog spec ∧
  PartialSoundnessConditionsNext choice keys pgen crypto addr
      codec ref0 prog spec cond ∧
  PartialSoundnessConditionsFair choice keys pgen crypto addr
      codec ref0 prog spec cond ∧
  PartialSoundnessConditionsInvarInit choice keys pgen crypto codec
      ref0 prog xinvar ∧
  PartialSoundnessConditionsInvarNext choice keys pgen crypto addr codec ref0
      prog spec xinvar cond

theorem programHandleValid_at {N C NN M : Type}
    (handle : Runtime.Handler N Buffer C LazySignature)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (eqv : C → C → Prop)
    (h : NetworkAbstraction.ProgramHandleValid handle crypto codec eqv)
    (node : N) (honest : List Bool)
    (signed shared : Finset EnumeratedNetwork.Envelope)
    (env : Buffer) (ctx ctx' : C) (evt : Event) :
    let sys := Network.procedures crypto honest signed shared
    let sysv := { sys with
      verify := Network.verifyKey crypto honest
                   (NetworkAbstraction.signedFilter codec signed),
      threshold := (Network.procedures crypto honest signed
                   (NetworkAbstraction.signedFilter codec shared)).threshold }
    handle node { sys := sys, env := env, ctx := ctx, evt := evt } =
      ((handle node { sys := sys, env := ∅, ctx := ctx, evt := evt }).1, env ∪
          (handle node { sys := sys, env := ∅, ctx := ctx, evt := evt }).2) ∧
    NetworkAbstraction.TransmissionEncodingValidBuffer codec
      (handle node { sys := sys, env := ∅, ctx := ctx, evt := evt }).2 ∧
    handle node { sys := sys, env := env, ctx := ctx, evt := evt } =
      handle node { sys := sysv, env := env, ctx := ctx, evt := evt } ∧
    (eqv ctx ctx' →
      handle node { sys := sys, env := env, ctx := ctx, evt := evt } =
        handle node { sys := sys, env := env, ctx := ctx', evt := evt }) := by
  intro sys sysv
  let input : Runtime.Input Buffer C LazySignature :=
    { sys := sys, env := env, ctx := ctx, evt := evt }
  exact h node input ctx' honest signed shared

theorem convert_programTransmitsValid {PP N C NN M : Type}
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M)
    (eqv : C → C → Prop) (prog : Network.Program PP N C)

    (h : NetworkAbstraction.ProgramHandleValid prog.handle crypto codec eqv) :
    TransmitsValid crypto codec prog := by
  intro node input honest signed shared
  obtain ⟨h1, h2, h3, _⟩ := h node input input.ctx honest signed shared
  exact ⟨h1, h3, h2⟩

theorem join_programTransmitsValid_handleKey
    {MParams Params Node Ctx Nonce Key Msg : Type}
    [DecidableEq Key] (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Key × Msg)) (eqv : Key → Ctx → Ctx → Prop)
    (honest : List Bool) (signed shared : Finset EnumeratedNetwork.Envelope)

    (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx LazySignature)
    (pgen : Key → MParams → Params)
    (sys : Runtime.Procedures Buffer LazySignature)
    (kctx : Key → Ctx)
    (evt : Event)
    (nodes0 : JoinProgram.MapNode MParams Key Node)
    (nodes : Dafny.Map Key Node)
    (env : Buffer)
    (iter : List Key)

    (h1 : sys = Network.procedures crypto honest signed shared)
    (h2 : ∀ k, NetworkAbstraction.ProgramHandleValid
      (ProgramCodec.program prog (JoinProgram.codecAt codec k)).handle crypto
      (JoinProgram.codecAt codec k) (eqv k)) :
    let lhs := JoinProgram.handleKey prog nodes0.params pgen sys kctx evt
      nodes0.knode nodes env codec iter
    let rhs := JoinProgram.handleKey prog nodes0.params pgen sys kctx evt
      nodes0.knode nodes ∅ codec iter
    lhs.1 = rhs.1 ∧
    lhs.2 = env ∪ rhs.2 := by
  subst h1
  induction iter generalizing nodes env with
  | nil => simp [handleKey_nil]
  | cons a t ih =>
    dsimp only at ih ⊢
    rw [handleKey_cons, handleKey_cons]
    set node := (if hk :
      a ∈ nodes then nodes.get a hk else prog.init (pgen a nodes0.params))
      with hnode
    set r0 := prog.handle (JoinProgram.codecAt codec a) node
      { sys := Network.procedures crypto honest signed shared, env :=
          ∅, ctx := kctx a,
        evt := JoinProgram.eventFor a codec.dec evt } with hr0
    have hA := (programHandleValid_at _ crypto _ _ (h2 a) node honest signed
      shared env (kctx a) (kctx a)
      (JoinProgram.eventFor a codec.dec evt)).1
    simp only [ProgramCodec.program] at hA
    rw [hA]
    dsimp only
    obtain ⟨i1, i2⟩ := ih (if prog.empty (pgen a nodes0.params) r0.1 = true
      then nodes.erase a else nodes.insert a r0.1) (env ∪ r0.2)
    obtain ⟨j1, j2⟩ := ih (if prog.empty (pgen a nodes0.params) r0.1 = true
      then nodes.erase a else nodes.insert a r0.1) r0.2
    exact ⟨i1.trans j1.symm, by rw [i2, j2, Finset.union_assoc]⟩

theorem join_program_contextValid_handleKey
    {MParams Params Node Ctx Nonce Key Msg : Type}
    [DecidableEq Key] (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Key × Msg)) (eqv : Key → Ctx → Ctx → Prop)
    (honest : List Bool) (signed shared : Finset EnumeratedNetwork.Envelope)

    (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx LazySignature)
    (pgen : Key → MParams → Params)
    (sys : Runtime.Procedures Buffer LazySignature)
    (kctx : JoinProgram.MapContext Key Ctx)
    (kctx' : JoinProgram.MapContext Key Ctx)
    (evt : Event)
    (nodes0 : JoinProgram.MapNode MParams Key Node)
    (nodes : Dafny.Map Key Node)
    (env : Buffer)
    (iter : List Key)

    (h1 : sys = Network.procedures crypto honest signed shared)
    (h2 : ∀ k, NetworkAbstraction.ProgramHandleValid
      (ProgramCodec.program prog (JoinProgram.codecAt codec k)).handle crypto
      (JoinProgram.codecAt codec k) (eqv k))
    (h3 : JoinNetwork.MapContextEquiv eqv kctx kctx') :
    let lhs := JoinProgram.handleKey prog nodes0.params pgen sys kctx.kctx evt
      nodes0.knode nodes env codec iter
    let rhs := JoinProgram.handleKey prog nodes0.params pgen sys kctx'.kctx evt
      nodes0.knode nodes env codec iter
    lhs = rhs := by
  subst h1
  induction iter generalizing nodes env with
  | nil => simp [handleKey_nil]
  | cons a t ih =>
    dsimp only at ih ⊢
    rw [handleKey_cons, handleKey_cons]
    have hA := (programHandleValid_at _ crypto _ _ (h2 a)
      (if hk :
          a ∈ nodes then nodes.get a hk else prog.init (pgen a nodes0.params))
      honest signed shared env (kctx.kctx a) (kctx'.kctx a)
      (JoinProgram.eventFor a codec.dec evt)).2.2.2 (h3.2 a)
    simp only [ProgramCodec.program] at hA
    rw [hA]
    exact ih _ _

theorem child_encoding_valid {K M : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M)) (buf : Buffer) (key : K)
    (h : NetworkAbstraction.TransmissionEncodingValidBuffer
        (JoinProgram.codecAt codec key) buf) :
    NetworkAbstraction.TransmissionEncodingValidBuffer codec buf := by
  intro tx htx
  obtain ⟨h1, h2⟩ := h tx htx
  refine ⟨?_, fun i hi => ?_⟩
  · obtain ⟨m, hm⟩ := h1
    exact ⟨(key, m), hm⟩
  · obtain ⟨m, hm⟩ := h2 i hi
    exact ⟨(key, m), hm⟩

theorem sum_encoding_valid {M : Type} (codec : Codec.Bytes M)
    (buf1 : Buffer) (buf2 : Buffer)
    (h1 : NetworkAbstraction.TransmissionEncodingValidBuffer codec buf1)
    (h2 : NetworkAbstraction.TransmissionEncodingValidBuffer codec buf2) :
    NetworkAbstraction.TransmissionEncodingValidBuffer codec (buf1 ∪ buf2) := by
  intro tx htx
  rcases Finset.mem_union.1 htx with h | h
  · exact h1 tx h
  · exact h2 tx h

theorem handle_sysv_eq {K M N C NN : Type} [DecidableEq K]
    (handle : Runtime.Handler N Buffer C LazySignature)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (K × M)) (k : K)
    (eqv : C → C → Prop)
    (h : NetworkAbstraction.ProgramHandleValid handle crypto
        (JoinProgram.codecAt codec k) eqv) (node : N) (honest : List Bool)
    (signed shared : Finset EnumeratedNetwork.Envelope)
    (env : Buffer) (ctx : C) (evt : Event) : handle node
        { sys := Network.procedures crypto honest signed shared, env :=
            env, ctx := ctx,
          evt := evt } =
      handle node
        { sys := { Network.procedures crypto honest signed shared with
            verify := Network.verifyKey crypto honest
                    (NetworkAbstraction.signedFilter codec signed),
            threshold := (Network.procedures crypto honest signed
                    (NetworkAbstraction.signedFilter codec shared)).threshold },
          env := env, ctx := ctx, evt := evt } := by
  have a := (programHandleValid_at handle crypto _ _ h node honest signed shared
    env ctx ctx evt).2.2.1
  have b := (programHandleValid_at handle crypto _ _ h node honest
    (NetworkAbstraction.signedFilter codec signed)
    (NetworkAbstraction.signedFilter codec shared) env ctx ctx evt).2.2.1
  rw [signedFilter_at, signedFilter_at] at b
  rw [a]
  exact b.symm

theorem join_programCodecValid_handleKey_aux
    {MParams Params Node Ctx Nonce Key Msg : Type}
    [DecidableEq Key] (crypto : Cryptosystem Nonce)
    (eqv : Key → Ctx → Ctx → Prop) (honest : List Bool)
    (signed shared : Finset EnumeratedNetwork.Envelope)
    (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx
        LazySignature) (pgen : Key → MParams → Params)
    (nodes0 : JoinProgram.MapNode MParams Key Node)
    (codec : Codec.Bytes (Key × Msg)) (kctx : Key → Ctx) (evt : Event)
    (h : ∀ k, NetworkAbstraction.ProgramHandleValid
      (ProgramCodec.program prog (JoinProgram.codecAt codec k)).handle crypto
      (JoinProgram.codecAt codec k) (eqv k)) :
    ∀ (iter : List Key) (nodes : Dafny.Map Key Node) (env : Buffer),
    JoinProgram.handleKey prog nodes0.params pgen
        (Network.procedures crypto honest signed shared)
        kctx evt nodes0.knode nodes env codec iter =
      JoinProgram.handleKey prog nodes0.params pgen
        { Network.procedures crypto honest signed shared with
          verify := Network.verifyKey crypto honest
              (NetworkAbstraction.signedFilter codec signed),
          threshold := (Network.procedures crypto honest signed
              (NetworkAbstraction.signedFilter codec shared)).threshold }
        kctx evt nodes0.knode nodes env codec iter ∧
    (NetworkAbstraction.TransmissionEncodingValidBuffer codec env →
      NetworkAbstraction.TransmissionEncodingValidBuffer codec
        (JoinProgram.handleKey prog nodes0.params pgen
          (Network.procedures crypto honest signed shared) kctx evt
            nodes0.knode nodes env codec
          iter).2) := by
  intro iter
  induction iter with
  | nil => intro nodes env; simp [handleKey_nil]
  | cons a t ih =>
    intro nodes env
    rw [handleKey_cons, handleKey_cons]
    refine ⟨?_, ?_⟩
    · have e := handle_sysv_eq _ crypto codec a _ (h a)
        (if hk :
            a ∈ nodes then nodes.get a hk else prog.init (pgen a nodes0.params))
        honest signed shared env (kctx a)
        (JoinProgram.eventFor a codec.dec evt)
      simp only [ProgramCodec.program] at e
      rw [e]
      exact (ih _ _).1
    · intro hv
      have hP := programHandleValid_at _ crypto _ _ (h a)
        (if hk :
            a ∈ nodes then nodes.get a hk else prog.init (pgen a nodes0.params))
        honest signed shared env (kctx a) (kctx a)
          (JoinProgram.eventFor a codec.dec evt)
      simp only [ProgramCodec.program] at hP
      obtain ⟨hA, hE, _⟩ := hP
      rw [hA]
      apply (ih _ _).2
      exact sum_encoding_valid codec _ _ hv (child_encoding_valid codec _ a hE)

theorem join_programHandleValidAt {MPP PP N M C NN K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (pgen : K → MPP → PP) (crypto : Cryptosystem NN)
    (codec : Codec.Bytes (K × M)) (eqv : K → C → C → Prop)
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (node : JoinProgram.MapNode MPP K N)
    (inputb : Runtime.Input Buffer (JoinProgram.MapContext K C) LazySignature)
    (ctx : JoinProgram.MapContext K C)
    (honest : List Bool)
    (signed shared : Finset EnumeratedNetwork.Envelope)

    (h : ∀ k, NetworkAbstraction.ProgramHandleValid
      (ProgramCodec.program prog (JoinProgram.codecAt codec k)).handle crypto
      (JoinProgram.codecAt codec k) (eqv k)) :
    let mprog :=
        ProgramCodec.program (JoinProgram.compile choice prog pgen) codec
    let meqv := JoinNetwork.MapContextEquiv eqv
    NetworkAbstraction.ProgramHandleValidAt mprog.handle crypto codec meqv node
      inputb ctx honest signed shared := by
  intro mprog meqv
  simp only [mprog, meqv, NetworkAbstraction.ProgramHandleValidAt,
    ProgramCodec.program,
    JoinProgram.compile, JoinProgram.handle, JoinProgram.handleHelper]
  have hc : ∀ k, NetworkAbstraction.ProgramHandleValid
      (ProgramCodec.program prog (JoinProgram.codecAt codec k)).handle crypto
      (JoinProgram.codecAt codec k) (eqv k) := h
  obtain ⟨t1, t2⟩ :=
    join_programTransmitsValid_handleKey crypto codec eqv honest
    signed shared prog
    pgen (Network.procedures crypto honest signed shared) inputb.ctx.kctx
      inputb.evt node node.knode
    inputb.env (JoinProgram.handleIter choice codec.dec inputb.ctx.iter
        node.knode inputb.evt)
    rfl hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [t1, t2]
  · exact (join_programCodecValid_handleKey_aux crypto eqv honest signed shared
      prog pgen node codec inputb.ctx.kctx inputb.evt hc _ node.knode ∅).2
        (by intro tx htx; simp at htx)
  · rw [(join_programCodecValid_handleKey_aux crypto eqv honest signed shared
      prog pgen node codec inputb.ctx.kctx inputb.evt hc _ node.knode
      inputb.env).1]
  · rintro ⟨hiter, hk⟩
    rw [← hiter]
    have := join_program_contextValid_handleKey crypto codec eqv honest
      signed shared prog pgen
      (Network.procedures crypto honest signed shared) inputb.ctx ctx
        inputb.evt node node.knode
      inputb.env
        (JoinProgram.handleIter choice codec.dec inputb.ctx.iter
          node.knode inputb.evt)
      rfl hc ⟨hiter, hk⟩
    dsimp only at this
    rw [this]

theorem join_programHandleValid {MPP PP N M C NN K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (pgen : K → MPP → PP) (crypto : Cryptosystem NN)
    (codec : Codec.Bytes (K × M)) (eqv : K → C → C → Prop)
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (h : ∀ k, NetworkAbstraction.ProgramHandleValid
      (ProgramCodec.program prog (JoinProgram.codecAt codec k)).handle crypto
      (JoinProgram.codecAt codec k) (eqv k)) :
    NetworkAbstraction.ProgramHandleValid
      (ProgramCodec.program (JoinProgram.compile choice prog pgen) codec).handle
        crypto codec
      (JoinNetwork.MapContextEquiv eqv) := by
  intro node inputb ctx honest signed shared
  exact join_programHandleValidAt choice pgen crypto codec eqv prog node inputb
    ctx honest signed shared h

noncomputable def compositionLessFn {N M C NN AS AT AF P K : Type}
    [DecidableEq K] (codec : Codec.Bytes (K × M))
    (ref0 : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)
    (trace : Trace.T (K × P)) : Trace.T Nat :=
  { states := fun (k : Nat) =>
      let tracek : Trace.T P :=
        { states := fun (k : Nat) =>
            let x : K × P := Trace.at_ trace k; x.2, offset := 0 }
      let x : K × P := Trace.at_ trace k
      let lessk := (ref0 x.1 (JoinProgram.codecAt codec x.1)).Less
      let fnk := measureTrace lessk tracek
      Trace.at_ (fnk tracek) k,
    offset := 0 }

theorem composition_less_at {N M C NN AS AT AF P K : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M))
    (ref0 : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)
    (trace : Trace.T (K × P)) (k : Nat)

    (h1 : ∀ k, Order.WellFounded (ref0 k (JoinProgram.codecAt codec k)).Less)
    (h2 : Order.TraceLess (JoinNetwork.Less codec ref0) trace k) :
    Order.TraceLess Order.NatLess (compositionLessFn codec ref0 trace) k := by
  let tracek : Trace.T P :=
    { states := fun (k : Nat) =>
        let x : K × P := Trace.at_ trace k; x.2, offset := 0 }
  have e : ∀ j, Trace.at_ (compositionLessFn codec ref0 trace) j =
      Trace.at_ (measureTrace (ref0 (Trace.at_ trace j).1
        (JoinProgram.codecAt codec (Trace.at_ trace j).1)).Less tracek
          tracek) j := by
    intro j
    show (compositionLessFn codec ref0 trace).states (0 + j) = _
    rw [Nat.zero_add]
    rfl
  obtain ⟨hkey, hl⟩ := h2
  have hW := h1 (Trace.at_ trace k).1 tracek
  have hM : measureTrace (ref0 (Trace.at_ trace k).1
      (JoinProgram.codecAt codec (Trace.at_ trace k).1)).Less tracek =
        Classical.choose hW := by
    unfold measureTrace; rw [dite_eq_left hW]
  have hl' : Order.TraceLess (ref0 (Trace.at_ trace k).1
      (JoinProgram.codecAt codec (Trace.at_ trace k).1)).Less tracek k := by
    show (ref0 (Trace.at_ trace k).1
      (JoinProgram.codecAt codec (Trace.at_ trace k).1)).Less
      (tracek.states (0 + (k + 1))) (tracek.states (0 + k))
    rw [Nat.zero_add, Nat.zero_add]
    rw [← hkey]
    exact hl
  have hs := Classical.choose_spec hW k hl'
  show Order.NatLess (Trace.at_ (compositionLessFn codec ref0 trace) (k + 1))
    (Trace.at_ (compositionLessFn codec ref0 trace) k)
  rw [e, e, hkey, hM]
  exact hs

theorem composition_less_for {N M C NN AS AT AF P K : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M))
    (ref0 : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)
    (trace : Trace.T (K × P))

    (h : ∀ k, Order.WellFounded (ref0 k (JoinProgram.codecAt codec k)).Less) :
    Order.WellFoundedTraceMeasure (JoinNetwork.Less codec ref0) trace
      (compositionLessFn codec ref0) := by
  intro k hk
  exact composition_less_at codec ref0 trace k h hk

theorem composition_less {N M C NN AS AT AF P K : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M))
    (ref0 : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)

    (h : ∀ k, Order.WellFounded (ref0 k (JoinProgram.codecAt codec k)).Less) :
    Order.WellFounded (JoinNetwork.Less codec ref0) := by
  intro trace
  exact ⟨compositionLessFn codec ref0, composition_less_for codec ref0 trace h⟩

theorem fair_at {MPP PP K N M C NN : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M)) (prog : ProgramCodec.ProgramT PP N Buffer M
        C LazySignature)
    (pgen : K → MPP → PP) (st : Network.State (JoinProgram.MapNode MPP K N))
    (tr : Network.Transition (JoinProgram.MapContext K C) NN) (k : K)
    (ctask : Network.Task) (h : SimpleNetwork.Fair ctask st tr) :
    SimpleNetwork.Fair ctask (JoinNetwork.stateAt codec prog pgen st k)
      (JoinNetwork.baseTransitionAt codec tr k) := by
  cases ctask with
  | messageF mevt =>
    intro hm
    simp only [JoinNetwork.stateAt, JoinNetwork.scheduleAt, pendingAt_eq_filter,
      Finset.mem_filter] at hm
    have h' := h hm.1
    cases tr with
    | global g => exact absurd h' id
    | local_ dest ctx l =>
      cases l with
      | message s m p =>
        obtain ⟨h1, h2, h3, h4⟩ := h'
        have hd := hm.2
        rw [← h3] at hd
        simp only [JoinProgram.codecAt, JoinProgram.decoderAt] at hd
        simp only [JoinNetwork.baseTransitionAt]
        revert hd
        cases codec.dec m with
        | none => simp
        | some km =>
          intro hd
          have hk : km.1 = k := by
            by_contra hne; simp [hne] at hd
          simp only [hk, ite_true]
          exact ⟨h1, h2, h3, h4⟩
      | interrupt => exact absurd h' id

theorem composition {MPP PP N M C NN AS AT AF P K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes (K × M))
    (eqv : K → C → C → Prop)

    (ref0 : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (spec : K → Codec.Bytes M → SimpleSpec.T AS
        (AbstractNetwork.Transition C NN AT) AF)
    (xinvar : K → Codec.Bytes M → Network.State N → AS → Prop)
    (cond : K → AS → AbstractNetwork.Transition C NN AT → Prop)

    (h1 : ∀ k, NetworkAbstraction.SoundnessConditions crypto
      addr (JoinProgram.codecAt codec k)
      (eqv k) (JoinNetwork.computeParams keys pgen k) (ref0 k) prog
        (spec k) (xinvar k) (cond k))

    (h2 : CodecPreservesKey codec)
    (h3 : ValidChoice choice)
    (h4 : JoinNetwork.EmptyIsInit prog) :
    VirtualHandleEverywhere crypto choice prog pgen codec ∧
    PartialSoundnessConditions choice keys pgen crypto addr codec eqv ref0 prog
        spec xinvar cond := by
  have hTV : ∀ k, TransmitsValid crypto (JoinProgram.codecAt codec k)
      ((ProgramCodec.program prog (JoinProgram.codecAt codec k))) := fun k =>
    convert_programTransmitsValid crypto _ (eqv k) _ (h1 k).2.2.2
  refine ⟨?_, ?_⟩
  · rintro nodes input honest signed shared ⟨hs, he⟩
    exact virtualHandle_representation choice prog pgen crypto codec nodes input
      honest signed shared hs h3 hTV h4 he
  simp only [PartialSoundnessConditions, PartialSoundnessConditionsInit,
    PartialSoundnessConditionsNext, PartialSoundnessConditionsFair,
    PartialSoundnessConditionsInvarInit, PartialSoundnessConditionsInvarNext]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact composition_less codec ref0 (fun k => (h1 k).1.1)
  · exact join_programHandleValid choice pgen crypto codec eqv prog
        (fun k => (h1 k).2.2.2)
  · intro st hinit
    obtain ⟨hs, hn⟩ := hinit
    have hRI := fun k => (h1 k).1.2.1 (JoinNetwork.stateAt codec prog pgen st k)
      (composition_init_k choice keys pgen crypto addr codec prog
          st k hn.symm hs)
    exact ⟨fun k => (hRI k).1, fun k => ⟨rfl, (hRI k).2⟩⟩
  · rintro st tr ⟨hcond, hinv⟩
    have hloc :=
      fun k => (h1 k).1.2.2.1 (JoinNetwork.stateAt codec prog pgen st k)
      (JoinNetwork.baseTransitionAt codec tr k)
      ⟨mapCond_at codec prog pgen ref0 cond st tr k hcond, hinv k⟩
    have hnk :=
      fun k => composition_next_k choice keys pgen crypto addr codec prog st
      tr k h2 h3 hTV h4
    dsimp only at hnk hloc ⊢
    refine ⟨fun k => ?_, ?_⟩
    · rw [hnk k]; exact (hloc k).1
    · funext k
      have e := (hloc k).2
      simp only [NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
          NetworkAbstraction.interpretTransition] at e
      simp only [NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        JoinNetwork.compose,
        JoinNetwork.interpretState, mapAbstractSpec, JoinNetwork.next]
      rw [dite_eq_left
        (show Dafny.IMap.Mem
          (JoinNetwork.interpretState codec prog pgen ref0 st) k
        from rfl), hnk k]
      congr 1
  · rintro ⟨k, af⟩ st tr ⟨hcond, hinv⟩
    have hT := (h1 k).1.2.2.2 af (JoinNetwork.stateAt codec prog pgen st k)
      (JoinNetwork.baseTransitionAt codec tr k)
      ⟨mapCond_at codec prog pgen ref0 cond st tr k hcond, hinv k⟩
    have hnk :=
        composition_next_k choice keys pgen crypto addr codec prog st tr k h2
        h3 hTV h4
    dsimp only at hT hnk
    rw [← hnk] at hT
    simp only [NetworkAbstraction.innerRefinement,
      NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
      NetworkAbstraction.interpretTransition] at hT
    simp only [NetworkAbstraction.innerRefinement,
      NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
      NetworkAbstraction.interpretTransition,
      JoinNetwork.compose, JoinNetwork.measure_, JoinNetwork.Less,
        mapAbstractSpec, JoinNetwork.Fair]
    rcases hT with hf | hl | ⟨hnf, he1, he2⟩
    · left
      rw [dite_eq_left
        (show Dafny.IMap.Mem
          (JoinNetwork.interpretState codec prog pgen ref0 st) k
        from rfl)]
      exact hf
    · right; left
      exact ⟨trivial, hl⟩
    · right; right
      refine ⟨fun hf => hnf (fair_at codec prog pgen st tr k _ hf), by
          rw [he1], he2⟩
  · intro st hi
    simp only [MapCrossInvar]
    intro k _
    have hI := composition_init_k choice keys pgen crypto addr codec prog st k
        hi.1.2.symm hi.2
    exact (h1 k).2.1 _ ⟨hI, hI.1⟩
  · exact composition_invarOkNext choice keys pgen crypto addr
      codec eqv ref0 prog spec xinvar cond h1 h2 h3 hTV h4

theorem inertial_composition {MPP PP N M C NN AS AT AF P K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (pgen : K → MPP → PP)
    (params : List (Option MPP))

    (choice : Finset K → K)

    (crypto : Cryptosystem NN) (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes (K × M))
    (eqv : K → C → C → Prop)

    (ref0 : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (spec : K → Codec.Bytes M → SimpleSpec.T AS
        (AbstractNetwork.Transition C NN AT) AF)
    (xinvar : K → Codec.Bytes M → Network.State N → AS → Prop)
    (cond : K → AS → AbstractNetwork.Transition C NN AT → Prop)

    (h1 : ∀ k, NetworkAbstraction.SoundnessConditions crypto
      addr (JoinProgram.codecAt codec k)
      (eqv k) (JoinNetwork.computeParams params pgen k) (ref0 k) prog
        (spec k) (xinvar k) (cond k))

    (h3 : JoinNetwork.EmptyIsInit prog)
    (h4 : CodecPreservesKey codec)
    (h5 : ValidChoice choice) :
    let mref := JoinNetwork.compose prog pgen ref0
    let mprog := JoinProgram.compile choice prog pgen
    let mspec := mapAbstractSpec spec
    let mxinvar := MapCrossInvar codec prog pgen xinvar

    NetworkAbstraction.SoundnessConditions crypto addr codec
      (JoinNetwork.MapContextEquiv eqv) params mref mprog mspec mxinvar
      (MapCond codec cond) := by
  obtain ⟨-, hP⟩ :=
    composition choice params pgen crypto addr codec eqv ref0 prog spec
    xinvar cond h1 h4 h5 h3
  simp only [PartialSoundnessConditions, PartialSoundnessConditionsInit,
    PartialSoundnessConditionsNext, PartialSoundnessConditionsFair,
    PartialSoundnessConditionsInvarInit,
      PartialSoundnessConditionsInvarNext] at hP
  obtain ⟨hwf, hphv, hinit, hnext, hfair, hii, hin⟩ := hP
  exact ⟨⟨hwf, hinit, hnext, hfair⟩, hii, hin, hphv⟩

end Async.JoinNetworkImplementation
