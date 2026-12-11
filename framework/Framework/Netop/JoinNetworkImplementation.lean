import Framework.Netop.Spec.JoinNetwork
import Framework.Link.Reduction
import Framework.Netaux.NetworkAbstractionProof
import Framework.Std.Lemmas

open Runtime (Time Event)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace JoinNetworkImplementation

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
    (codec : Codec.Bytes (K × M))
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)
    (pgen : K → MPP → PP)
    (xinvar : K → Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop) :
    Codec.Bytes (K × M) → EnumeratedNetwork.State (JoinProgram.MapNode MPP K N) →
      (K → Option AS) → Prop :=
  fun (codec : Codec.Bytes (K × M))
      (st : EnumeratedNetwork.State (JoinProgram.MapNode MPP K N))
      (ast : K → Option AS) =>
    ∀ k, ∀ h : Dafny.IMap.Mem ast k, xinvar k (JoinProgram.codecAt codec k)
        (JoinNetwork.stateAt codec prog pgen st k) (Dafny.IMap.get ast k h)

theorem composition_init_k {MPP PP N M C NN K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes (K × M))

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (st : EnumeratedNetwork.State (JoinProgram.MapNode MPP K N))
    (k : K)

    (h1 : EnumeratedNetwork.initNodes (JoinProgram.compile choice prog pgen).init
        keys = st.nodes)
    (h2 : EnumeratedNetwork.InitSched keys.length st.sched) :
    (SimpleNetwork.spec
      (ProgramCodec.program prog (JoinProgram.codecAt codec k)) crypto
      addr (JoinNetwork.computeParams keys pgen k)).Init
        (JoinNetwork.stateAt codec prog pgen st k) := by
  obtain ⟨ht, hs, hp, hd⟩ := h2
  have hs' : st.sched.signed = ∅ := Finset.card_eq_zero.1 hs
  have hp' : st.sched.pendingm = ∅ := Finset.card_eq_zero.1 hp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ht
  · simp [JoinNetwork.stateAt, JoinNetwork.scheduleAt, JoinNetwork.signedAt,
      NetworkAbstraction.signedFilter, hs']
  · simp [JoinNetwork.stateAt, JoinNetwork.scheduleAt,
        JoinNetwork.pendingAt, hp']
  · exact hd
  · simp only [JoinNetwork.stateAt, ProgramCodec.program]
    rw [← h1]
    apply List.ext_getElem
    · simp [JoinNetwork.nodesAt, EnumeratedNetwork.initNodes, JoinNetwork.computeParams]
    · intro i hi1 hi2
      simp [JoinNetwork.nodesAt, EnumeratedNetwork.initNodes,
          JoinNetwork.computeParams, Dafny.Seq.gen]
      have hik : i < keys.length := by
        simpa [JoinNetwork.nodesAt, EnumeratedNetwork.initNodes] using hi1
      generalize keys[i] = o
      cases o <;> simp [JoinProgram.compile, JoinProgram.init, Dafny.Map.empty]

def ValidChoice {Key : Type} (choice : Finset Key → Key) : Prop :=
  ∀ keys : Finset Key, keys ≠ ∅ → choice keys ∈ keys

theorem setOf_concat {T : Type} [DecidableEq T] (xs ys : List T) :
    JoinProgram.setOf_ (xs ++ ys) =
      JoinProgram.setOf_ xs ∪ JoinProgram.setOf_ ys := by
  simp [JoinProgram.setOf_, Dafny.Seq.set_, List.toFinset_append]

theorem setOf_singleton {X : Type} [DecidableEq X] (x : X) :
    JoinProgram.setOf_ [x] = {x} := by
  simp [JoinProgram.setOf_, Dafny.Seq.set_]

theorem iterFromKeySet_of {Key : Type} [DecidableEq Key]
    (choice : Finset Key → Key) (keys : Finset Key) (h : ValidChoice choice) :
    (JoinProgram.iterFromKeySet choice keys).length = keys.card ∧
    JoinProgram.setOf_ (JoinProgram.iterFromKeySet choice keys) = keys := by
  induction hn : keys.card generalizing keys with
  | zero =>
    have hk : keys = ∅ := Finset.card_eq_zero.1 hn
    subst hk
    rw [JoinProgram.iterFromKeySet]
    simp [JoinProgram.setOf_, Dafny.Seq.set_]
  | succ n ih =>
    have hne : keys ≠ ∅ := by
      intro he; subst he; simp at hn
    have hpick : choice keys ∈ keys := h keys hne
    have hc : (keys \ {choice keys}).card = n := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hpick];
          omega
    obtain ⟨ih1, ih2⟩ := ih (keys \ {choice keys}) hc
    rw [JoinProgram.iterFromKeySet]
    simp only [hne, ite_false, hpick, dite_true]
    refine ⟨by simp [ih1], ?_⟩
    rw [setOf_concat, ih2, setOf_singleton]
    ext x
    by_cases hx : x = choice keys
    · subst hx; simp [hpick]
    · simp [hx]

def virtualIter {MParams Node Key Msg : Type} [DecidableEq Key]
    (dec : Runtime.Message → Option (Key × Msg)) (iter0 : List Key)
    (nodes : JoinProgram.MapNode MParams Key Node) (evt : Event) : Finset Key :=
  let iter := if iter0.length = (JoinProgram.setOf_ iter0).card then iter0 else []
  match evt with
  | .message msg _ =>
    match dec msg with
    | some kmsg =>
      if kmsg.1 ∉ iter then
        {kmsg.1} ∪ JoinProgram.setOf_ iter
      else
        JoinProgram.setOf_ iter
    | none => JoinProgram.setOf_ iter
  | .timeout _ =>
    if JoinProgram.setOf_ iter ≠ nodes.knode.keys then
      nodes.knode.keys
    else
      JoinProgram.setOf_ iter
  | .interrupt => JoinProgram.setOf_ iter

def nodeOf {MParams Params Node Ctx Key Msg : Type} [DecidableEq Key]
    (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx LazySignature)
    (pgen : Key → MParams → Params) (mparams : MParams)
    (knode : Dafny.Map Key Node) (key : Key) : Node :=
  if h : key ∈ knode then knode.get key h else prog.init (pgen key mparams)

def VirtualHandleNodeKey {MParams Params Node Ctx Key Msg : Type}
    [DecidableEq Key] (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx
        LazySignature)
    (pgen : Key → MParams → Params) (codec : Codec.Bytes (Key × Msg))
    (nodes : JoinProgram.MapNode MParams Key Node)
    (input : Runtime.Input Buffer (JoinProgram.MapContext Key Ctx)
        LazySignature) (key : Key) (node' : Node) : Prop :=
  let codeck := JoinProgram.codecAt codec key
  let eprog := ProgramCodec.program prog codeck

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
    [DecidableEq Key] (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx
        LazySignature)
    (pgen : Key → MParams → Params) (codec : Codec.Bytes (Key × Msg))
    (nodes : JoinProgram.MapNode MParams Key Node)
    (sys : Runtime.Procedures Buffer LazySignature)
    (kctx : Key → Ctx) (evt : Event) (env' : Buffer)
    (key : Key) : Finset EnumeratedNetwork.Transmission :=
  let codeck := JoinProgram.codecAt codec key
  let eprog := ProgramCodec.program prog codeck
  let node :=
    if h : key ∈ nodes.knode then nodes.knode.get key h else eprog.init (pgen
                                                              key nodes.params)
  let input : Runtime.Input Buffer Ctx LazySignature :=
    { sys := sys, env := env', ctx := kctx key, evt := JoinProgram.eventFor key
        codec.dec evt }
  (eprog.handle node input).2

def VirtualHandleMessagesKeys {MParams Params Node Ctx Key Msg : Type}
    [DecidableEq Key] (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx
        LazySignature)
    (pgen : Key → MParams → Params) (codec : Codec.Bytes (Key × Msg))
    (nodes : JoinProgram.MapNode MParams Key Node)
    (input : Runtime.Input Buffer (JoinProgram.MapContext Key Ctx)
        LazySignature) (env : Buffer) : Prop :=
  let iter := virtualIter codec.dec input.ctx.iter nodes input.evt
  ∀ key ∈ iter,
    virtualHandleMessagesKey prog pgen codec nodes input.sys input.ctx.kctx
      input.evt ∅ key ⊆ env

def VirtualHandleMessagesTransmissions {MParams Params Node Ctx Key Msg : Type}
    [DecidableEq Key] (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx
        LazySignature)
    (pgen : Key → MParams → Params) (codec : Codec.Bytes (Key × Msg))
    (nodes : JoinProgram.MapNode MParams Key Node)
    (input : Runtime.Input Buffer (JoinProgram.MapContext Key Ctx)
        LazySignature) (env : Buffer) : Prop :=
  let iter := virtualIter codec.dec input.ctx.iter nodes input.evt
  ∀ tx ∈ env, ∃ key, key ∈ iter ∧
    tx ∈ virtualHandleMessagesKey prog pgen codec nodes input.sys input.ctx.kctx
      input.evt ∅ key

def VirtualHandleMessages {MParams Params Node Ctx Key Msg : Type}
    [DecidableEq Key] (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx
        LazySignature)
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
  let nodes' := (JoinProgram.handleHelper choice prog pgen codec nodes input).1
  let env := (JoinProgram.handleHelper choice prog pgen codec nodes input).2
  VirtualHandleNode prog pgen codec nodes input nodes' ∧
  VirtualHandleMessages prog pgen codec nodes input env

def VirtualHandleEverywhere {MParams Params Node Ctx Nonce Key Msg : Type}
    [DecidableEq Key] (crypto : Cryptosystem Nonce) (choice : Finset Key → Key)
    (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx LazySignature)
    (pgen : Key → MParams → Params) (codec : Codec.Bytes (Key × Msg)) : Prop :=
  ∀ (nodes : JoinProgram.MapNode MParams Key Node)
    (input : Runtime.Input Buffer (JoinProgram.MapContext Key Ctx)
        LazySignature)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope) (time : Time),
    input.sys = EnumeratedNetwork.procedures crypto honest signed time ∧
    input.env = ∅
    →
    VirtualHandle choice prog pgen codec nodes input

def TransmitsValidAt {PP N C NN M : Type} (prog : EnumeratedNetwork.Program PP N C)
    (node : N) (inputb : Runtime.Input Buffer C LazySignature)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope)
    (time : Time) : Prop :=
  let sys := EnumeratedNetwork.procedures crypto honest signed time
  let input := { inputb with sys := sys }
  let input0 := { input with env := ∅ }
  let sys1 :=
    { input.sys with verify := EnumeratedNetwork.verifyKey crypto honest signed }
  let sys2 := { input.sys with
    verify := EnumeratedNetwork.verifyKey crypto honest
                 (NetworkAbstraction.signedFilter codec signed) }
  let input1 := { input with sys := sys1 }
  let input2 := { input with sys := sys2 }
  (prog.handle node input =
      ((prog.handle node input0).1, input.env ∪ (prog.handle node input0).2)) ∧
  (prog.handle node input1 = prog.handle node input2) ∧

  NetworkAbstraction.TransmissionEncodingValidBuffer codec
      (prog.handle node input0).2

def TransmitsValid {PP N C NN M : Type} (crypto : Cryptosystem NN)
    (codec : Codec.Bytes M) (prog : EnumeratedNetwork.Program PP N C) : Prop :=
  ∀ node input honest signed time, TransmitsValidAt prog node input crypto codec
    honest signed time

theorem handleKey_nil {MParams Params Node Env Ctx LazySig Key Msg : Type}
    [DecidableEq Key]
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (mparams : MParams) (pgen : Key → MParams → Params)
    (sys : Runtime.Procedures Env LazySig)
    (kctx : Key → Ctx) (evt : Event) (nodes0 nodes : Dafny.Map Key Node)
    (env : Env) (codec : Codec.Bytes (Key × Msg)) :
    JoinProgram.handleKey prog mparams pgen sys kctx evt nodes0
      nodes env codec [] = (nodes, env) := by
  rw [JoinProgram.handleKey]; simp

theorem handleKey_cons {MParams Params Node Env Ctx LazySig Key Msg : Type}
    [DecidableEq Key]
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (mparams : MParams) (pgen : Key → MParams → Params)
    (sys : Runtime.Procedures Env LazySig)
    (kctx : Key → Ctx) (evt : Event) (nodes0 nodes : Dafny.Map Key Node)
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
    (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx LazySignature)
    (mparams : MParams) (pgen : Key → MParams → Params)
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

theorem pop_setOf_size {X : Type} [DecidableEq X] (xs : List X) :
    (JoinProgram.setOf_ xs).card ≤ xs.length :=
  List.toFinset_card_le xs

theorem set_size_append_new {X : Type} [DecidableEq X] (xs : Finset X) (x : X)
    (h : x ∉ xs) : (xs ∪ {x}).card = xs.card + 1 := by
  rw [Finset.union_comm, ← Finset.insert_eq, Finset.card_insert_of_notMem h]

theorem pop_setOf_unique {X : Type} [DecidableEq X] (x : X) (xs : List X)
    (h : x ∈ xs) :
    (JoinProgram.setOf_ ([x] ++ xs)).card < ([x] ++ xs).length := by
  have h1 : JoinProgram.setOf_ ([x] ++ xs) = JoinProgram.setOf_ xs := by
    ext y; simp [JoinProgram.setOf_, Dafny.Seq.set_]; rintro rfl; exact h
  rw [h1]
  have := pop_setOf_size xs
  simp; omega

theorem pop_setOf {T : Type} [DecidableEq T] (iter : List T)
    (h1 : iter.length > 0) (h2 : (JoinProgram.setOf_ iter).card = iter.length) :
    (JoinProgram.setOf_ (iter.drop 1)).card = (iter.drop 1).length := by
  match iter, h1 with
  | a :: t, _ =>
    simp only [List.drop_one, List.tail_cons]
    have h3 : JoinProgram.setOf_ (a :: t) =
        insert a (JoinProgram.setOf_ t) := by
      ext y; simp [JoinProgram.setOf_, Dafny.Seq.set_]
    rw [h3] at h2
    have := Finset.card_insert_le a (JoinProgram.setOf_ t)
    have := pop_setOf_size t
    simp at h2
    omega

theorem map_get_dite {K V : Type} [DecidableEq K] (m : Dafny.Map K V)
    (k : K) (d : V) :
    (if hk : k ∈ m then m.get k hk else d) = (m.get? k).getD d := by
  split
  · rename_i hk; rw [Dafny.Map.get_eq_get? m k hk]; rfl
  · rename_i hk; rw [(Dafny.Map.get?_eq_none_iff m k).2 hk]; rfl

theorem key_cond_iff {K V : Type} [DecidableEq K]
    (m0 m : Dafny.Map K V) (k : K) : (if hk :
      k ∉ m then k ∉ m0 else ∃ h0 : k ∈ m0, m0.get k h0 = m.get k
                              (of_not_not hk)) ↔ m0.get? k = m.get? k := by
  by_cases hk : k ∈ m
  · rw [dite_eq_right (not_not.2 hk), Dafny.Map.get_eq_get? m k hk]
    constructor
    · rintro ⟨h0, he⟩; rw [Dafny.Map.get_eq_get? m0 k h0, he]
    · intro he
      have h0 : k ∈ m0 := by rw [Dafny.Map.mem_iff_get?_isSome, he]; rfl
      refine ⟨h0, ?_⟩
      rw [Dafny.Map.get_eq_get? m0 k h0] at he
      exact Option.some.inj he
  · rw [dite_eq_left hk, (Dafny.Map.get?_eq_none_iff m k).2 hk,
        Dafny.Map.get?_eq_none_iff]

theorem transmitsValid_handle {PP N C NN M : Type} (crypto : Cryptosystem NN)
    (codec : Codec.Bytes M) (prog : EnumeratedNetwork.Program PP N C)
    (h : TransmitsValid crypto codec prog) (node : N) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (env : Buffer) (ctx : C) (evt : Event) : prog.handle node
        { sys := EnumeratedNetwork.procedures crypto honest signed time, env :=
            env, ctx := ctx,
          evt := evt } =
      ((prog.handle node
          { sys := EnumeratedNetwork.procedures crypto honest signed time,
              env := ∅, ctx := ctx,
            evt := evt }).1,
        env ∪ (prog.handle node
          { sys := EnumeratedNetwork.procedures crypto honest signed time,
              env := ∅, ctx := ctx,
            evt := evt }).2) := by
  let input : Runtime.Input Buffer C LazySignature :=
    { sys := EnumeratedNetwork.procedures crypto honest signed time, env := env, ctx :=
        ctx, evt := evt }
  exact (h node input honest signed time).1

theorem head_not_in_tail {X : Type} [DecidableEq X] (a : X) (t : List X)
    (h : (JoinProgram.setOf_ (a :: t)).card = (a :: t).length) : a ∉ t := by
  intro hm
  have := pop_setOf_unique a t hm
  simp only [List.singleton_append] at this
  omega

theorem tail_distinct {X : Type} [DecidableEq X] (a : X) (t : List X)
    (h : (JoinProgram.setOf_ (a :: t)).card = (a :: t).length) :
    (JoinProgram.setOf_ t).card = t.length := by
  have := pop_setOf (a :: t) (by simp) h
  simpa using this

theorem step_map_get? {K V : Type} [DecidableEq K] (c : Prop) [Decidable c]
    (m : Dafny.Map K V) (a k : K) (v : V) (hk : k ≠ a) :
    (if c then m.erase a else m.insert a v).get? k = m.get? k := by
  split
  · exact Dafny.Map.get?_erase_of_ne m a k hk
  · exact Dafny.Map.get?_insert_of_ne m a k v hk

theorem virtualHandle_representation_key_transmission
    {MParams Params Node Ctx Nonce Key Msg : Type} [DecidableEq Key]
    (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx LazySignature)
    (pgen : Key → MParams → Params) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Key × Msg))
    (nodes0 : JoinProgram.MapNode MParams Key Node) (nodes : Dafny.Map Key Node)
    (inputb : Runtime.Input Buffer (JoinProgram.MapContext Key Ctx)
      LazySignature) (env : Finset EnumeratedNetwork.Transmission)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope)
    (time : Time) (tx : EnumeratedNetwork.Transmission) (iter : List Key)

    (h1 : (JoinProgram.setOf_ iter).card = iter.length)
    (h2 : ∀ k, TransmitsValid crypto (JoinProgram.codecAt codec k)
      (ProgramCodec.program prog (JoinProgram.codecAt codec k)))
    (h3 : ∀ k ∈ iter,
      if hk : k ∉ nodes then k ∉ nodes0.knode
      else ∃ h0 : k ∈ nodes0.knode, nodes0.knode.get k h0 =
                              nodes.get k (of_not_not hk))
    (h4 : tx ∈ (JoinProgram.handleKey prog nodes0.params pgen
      (EnumeratedNetwork.procedures crypto honest signed time) inputb.ctx.kctx
        inputb.evt nodes0.knode
      nodes env codec iter).2) :
    tx ∈ env ∨ ∃ key, key ∈ iter ∧
      tx ∈ virtualHandleMessagesKey prog pgen codec nodes0
        (EnumeratedNetwork.procedures crypto honest signed time) inputb.ctx.kctx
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
      honest signed time env (inputb.ctx.kctx a)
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
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (kctx : Key → Ctx) (evt : Event) (env : Buffer) (key : Key)
    (h : TransmitsValid crypto (JoinProgram.codecAt codec key)
      (ProgramCodec.program prog (JoinProgram.codecAt codec key))) :
    virtualHandleMessagesKey prog pgen codec nodes0
        (EnumeratedNetwork.procedures crypto honest signed time)
        kctx evt env key = env ∪ virtualHandleMessagesKey prog pgen codec nodes0
        (EnumeratedNetwork.procedures crypto honest signed time) kctx evt ∅ key := by
  simp only [virtualHandleMessagesKey]
  rw [transmitsValid_handle crypto _ _ h]

theorem virtualHandle_representation_key_node
    {MParams Params Node Ctx Nonce Key Msg : Type} [DecidableEq Key]
    (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx LazySignature)
    (pgen : Key → MParams → Params) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Key × Msg))
    (nodes0 : JoinProgram.MapNode MParams Key Node) (nodes : Dafny.Map Key Node)
    (sys : Runtime.Procedures Buffer LazySignature)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope)
    (time : Time) (kctx : Key → Ctx) (evt : Event)
    (env : Buffer) (key0 : Key) (iter : List Key)

    (h1 : sys = EnumeratedNetwork.procedures crypto honest signed time)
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
      (EnumeratedNetwork.procedures crypto honest signed time)
      kctx evt nodes0.knode nodes env codec a t
    set node := (if hk :
      a ∈ nodes then nodes.get a hk else prog.init (pgen a nodes0.params))
      with hnode
    set inputk : Runtime.Input Buffer Ctx LazySignature :=
      { sys := EnumeratedNetwork.procedures crypto honest signed time, env :=
          env, ctx := kctx a,
        evt := JoinProgram.eventFor a codec.dec evt } with hinputk
    set r := prog.handle (JoinProgram.codecAt codec a) node inputk with hr
    set nodes' := (if prog.empty (pgen a nodes0.params) r.1 = true then nodes.erase a
      else nodes.insert a r.1) with hn'
    have hr0 := transmitsValid_handle crypto _ _ (h2 a) node honest signed
      time env (kctx a) (JoinProgram.eventFor a codec.dec evt)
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
          signed time kctx evt env a (h2 a)]
        refine Finset.union_subset (henv.trans i3) (Finset.Subset.trans ?_ i3)
        have hv : virtualHandleMessagesKey prog pgen codec nodes0
            (EnumeratedNetwork.procedures crypto honest signed time) kctx evt ∅ a =
            (prog.handle (JoinProgram.codecAt codec a) node
              { sys := EnumeratedNetwork.procedures crypto honest signed time, env :=
                  ∅, ctx := kctx a,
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
          signed time kctx evt
          env key0 (h2 key0), virtualHandleMessagesKey_env prog pgen crypto
            codec nodes0 honest
          signed time kctx evt r.2 key0 (h2 key0)]
        exact Finset.union_subset_union henv (le_refl _)

theorem handleIter_of {MParams Node Key Msg : Type} [DecidableEq Key]
    (choice : Finset Key → Key) (h : ValidChoice choice)
    (dec : Runtime.Message → Option (Key × Msg)) (iter0 : List Key)
    (nodes : JoinProgram.MapNode MParams Key Node) (evt : Event) :
    JoinProgram.setOf_
      (JoinProgram.handleIter choice dec iter0 nodes.knode evt) =
      virtualIter dec iter0 nodes evt ∧ (JoinProgram.setOf_
      (JoinProgram.handleIter choice dec iter0 nodes.knode evt)).card =
      (JoinProgram.handleIter choice dec iter0 nodes.knode evt).length := by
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
  | timeout t =>
    dsimp only
    by_cases hs : JoinProgram.setOf_ I = nodes.knode.keys
    · simp only [hs, ne_eq, not_true_eq_false, ite_false]
      exact ⟨(by trivial), hs ▸ hx⟩
    · simp only [hs, ne_eq, not_false_eq_true, ite_true]
      obtain ⟨h1, h2⟩ := iterFromKeySet_of choice nodes.knode.keys h
      exact ⟨h2, by rw [h2, h1]⟩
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
        LazySignature) (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope)
    (time : Time)

    (h1 : input.sys = EnumeratedNetwork.procedures crypto honest signed time)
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
    nodes.knode input.sys honest signed time input.ctx.kctx input.evt ∅ key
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
      nodes nodes.knode input ∅ honest signed time tx
      (JoinProgram.handleIter choice codec.dec input.ctx.iter nodes.knode
          input.evt) hcard h3 h5'
      (by rw [← h1]; exact htx)
    rcases this with h | ⟨key, hk, hm⟩
    · simp at h
    · exact ⟨key, (hmem key).2 hk, by rw [h1]; exact hm⟩

theorem signedAt_sum {K M : Type} [DecidableEq K] (codec : Codec.Bytes (K × M))
    (k : K) (signed1 : Finset EnumeratedNetwork.Envelope)
    (signed2 : Finset EnumeratedNetwork.Envelope) :
    JoinNetwork.signedAt codec (signed1 ∪ signed2) k =
      JoinNetwork.signedAt codec signed1 k ∪ JoinNetwork.signedAt codec
        signed2 k := by
  simp [JoinNetwork.signedAt, NetworkAbstraction.signedFilter,
    Finset.filter_union, Finset.image_union]

theorem pendingAt_sum {K M : Type} [DecidableEq K] (codec : Codec.Bytes (K × M))
    (k : K) (pending1 : Finset EnumeratedNetwork.MessageEvent)
    (pending2 : Finset EnumeratedNetwork.MessageEvent) :
    JoinNetwork.pendingAt codec (pending1 ∪ pending2) k =
      JoinNetwork.pendingAt codec pending1 k ∪ JoinNetwork.pendingAt codec
        pending2 k := by
  simp [JoinNetwork.pendingAt, Finset.filter_union, Finset.image_union]

def CodecPreservesKey {K M : Type} (codec : Codec.Bytes (K × M)) : Prop :=
  ∀ msg : K × M,
    let msg' := codec.dec (codec.enc msg)
    match msg' with
    | some v => msg.1 = v.1
    | none => False

noncomputable def ParameterizationConditionTransmission
    {MPP PP N M C NN K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes (K × M))

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (st : EnumeratedNetwork.State (JoinProgram.MapNode MPP K N))
    (tr : EnumeratedNetwork.Transition (JoinProgram.MapContext K C) NN)
    (k : K) : Prop :=
  let stk := JoinNetwork.stateAt codec prog pgen st k

  let trk := JoinNetwork.baseTransitionAt codec
      (NetworkAbstraction.filterTransition st tr) k
  let codeck := JoinProgram.codecAt codec k
  let eprogk := ProgramCodec.program prog codeck

  let honest := EnumeratedNetwork.honestNodes st.nodes
  let evtk := EnumeratedNetwork.transitionEvent crypto trk

  let mprog := JoinProgram.compile choice prog pgen
  let eprog := ProgramCodec.program (prog := mprog) (codec := codec)
  let cspec := SimpleNetwork.spec eprog crypto addr keys
  let _st' := cspec.next st tr

  let evt := EnumeratedNetwork.transitionEvent crypto tr

  match tr with
  | .local_ dest ctx (.timeout _) =>
    ∀ h : EnumeratedNetwork.TransitionOk st tr ∧ stk.nodes[dest]!.isSome =
        true,
    let time := if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0
    let procsk := EnumeratedNetwork.procedures crypto honest stk.sched.signed time
    let procs := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed time
    match st.nodes[dest]! with
    | some node =>
      (let inputk : Runtime.Input Buffer C LazySignature :=
         { sys := procsk, env := ∅, ctx := ctx.kctx k, evt := evtk }
       VirtualHandle choice prog pgen codec node
         { sys := procs, env := ∅, ctx := ctx, evt := evt }
           ∧
       (eprogk.handle (stk.nodes[dest]!.get h.2) inputk).2.card > 0
       →
       k ∈ node.knode)
    | none => True
  | _ => True

noncomputable def ParameterizationConditionNodeAt {MPP PP N M C NN K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes (K × M))

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (st : EnumeratedNetwork.State (JoinProgram.MapNode MPP K N))
    (tr : EnumeratedNetwork.Transition (JoinProgram.MapContext K C) NN)
    (k : K)

    (id : Nat) : Prop :=
  let mprog := JoinProgram.compile choice prog pgen
  let eprog := ProgramCodec.program (prog := mprog) (codec := codec)
  let cspec := SimpleNetwork.spec eprog crypto addr keys

  let st' := cspec.next st tr
  let stk := JoinNetwork.stateAt codec prog pgen st k

  let trk := JoinNetwork.baseTransitionAt codec
      (NetworkAbstraction.filterTransition st tr) k
  let codeck := JoinProgram.codecAt codec k
  let eprogk := ProgramCodec.program prog codeck

  let honest := EnumeratedNetwork.honestNodes st.nodes
  let evtk := EnumeratedNetwork.transitionEvent crypto trk

  match tr, st.nodes[id]!, st'.nodes[id]! with
  | .local_ dest ctx _, some node, some node' =>
    dest = id ∧
    EnumeratedNetwork.TransitionOk st tr ∧
    k ∉ node.knode ∧
    k ∉ virtualIter codec.dec ctx.iter node (EnumeratedNetwork.transitionEvent crypto tr)
    →
    let time := if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0
    let procsk := EnumeratedNetwork.procedures crypto honest stk.sched.signed time
    let nodek := eprogk.init (pgen k node.params)
    let nodek' := eprogk.init (pgen k node'.params)
    match trk with
    | .local_ _ trkctx (.timeout _) =>
      let inputk : Runtime.Input Buffer C LazySignature :=
        { sys := procsk, env := ∅, ctx := trkctx, evt := evtk }
      (eprogk.handle nodek inputk).1 = nodek'
    | _ => nodek = nodek'
  | _, _, _ => True

noncomputable def ParameterizationConditionNode {MPP PP N M C NN K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes (K × M))

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (st : EnumeratedNetwork.State (JoinProgram.MapNode MPP K N))
    (tr : EnumeratedNetwork.Transition (JoinProgram.MapContext K C) NN)
    (k : K) : Prop :=
  ∀ id : Nat, ParameterizationConditionNodeAt choice keys pgen crypto addr codec
      prog st tr k id

noncomputable def ParameterizationConditionNextAt {MPP PP N M C NN K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes (K × M))

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (st : EnumeratedNetwork.State (JoinProgram.MapNode MPP K N))
    (tr : EnumeratedNetwork.Transition (JoinProgram.MapContext K C) NN)
    (k : K) : Prop :=
  ParameterizationConditionTransmission choice keys pgen crypto
      addr codec prog st tr k ∧
  ParameterizationConditionNode choice keys pgen crypto addr codec prog st tr k

noncomputable def ParameterizationConditionNext {MPP PP N M C NN K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes (K × M))

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (st : EnumeratedNetwork.State (JoinProgram.MapNode MPP K N))
    (tr : EnumeratedNetwork.Transition (JoinProgram.MapContext K C) NN) : Prop :=
  ∀ k, ParameterizationConditionNextAt choice keys pgen crypto
      addr codec prog st tr k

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

theorem honestNodes_map {α β : Type} (l : List (Option α)) (g : α → β) :
    EnumeratedNetwork.honestNodes (l.map (Option.map g)) = EnumeratedNetwork.honestNodes l := by
  apply List.ext_getElem
  · simp [EnumeratedNetwork.honestNodes]
  · intro i h1 h2
    simp [EnumeratedNetwork.honestNodes, List.getElem_map]

theorem pendingAt_eq_filter {K M : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M))
    (pending : Finset EnumeratedNetwork.MessageEvent) (k : K) :
    JoinNetwork.pendingAt codec pending k = pending.filter
        (fun evt => ((JoinProgram.codecAt codec k).dec evt.msg).isSome) := by
  have hid : (fun evt : EnumeratedNetwork.MessageEvent =>
      EnumeratedNetwork.MessageEvent.mk evt.created evt.dest evt.src evt.msg evt.sigs) =
          id := by
    funext evt; cases evt; rfl
  simp only [JoinNetwork.pendingAt, hid, Finset.image_id]

theorem signedAt_eq_filter {K M : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M)) (signed : Finset EnumeratedNetwork.Envelope) (k : K) :
    JoinNetwork.signedAt codec signed k = signed.filter
        (fun env => ((JoinProgram.codecAt codec k).dec env.msg).isSome) := by
  have hid :
      (fun env : EnumeratedNetwork.Envelope => EnumeratedNetwork.Envelope.mk env.src env.msg) =
      id := by funext env; cases env; rfl
  simp only [JoinNetwork.signedAt, NetworkAbstraction.signedFilter, hid,
      Finset.image_id]

theorem decode_at_iff {K M : Type} [DecidableEq K] (codec : Codec.Bytes (K × M))
    (hc : CodecPreservesKey codec) (key k : K) (m : EnumeratedNetwork.Message)
    (h : NetworkAbstraction.ValidEncoding (JoinProgram.codecAt codec key) m) :
    ((JoinProgram.codecAt codec k).dec m).isSome = true ↔ key = k := by
  obtain ⟨msg, rfl⟩ := h
  have := hc (key, msg)
  simp only [JoinProgram.codecAt, JoinProgram.encoderAt, JoinProgram.decoderAt]
      at this ⊢
  revert this
  cases codec.dec (codec.enc (key, msg)) with
  | none => simp
  | some v =>
    intro hv
    simp only at hv
    subst hv
    by_cases hk : v.1 = k <;> simp [hk]

theorem schedHandle_other {C NN : Type} (sched : EnumeratedNetwork.Schedule)
    (b : Prop) [Decidable b] (dest : Nat) (ctx : C) : EnumeratedNetwork.schedHandle sched
      (if b then (EnumeratedNetwork.Transition.local_ dest ctx .interrupt :
                  EnumeratedNetwork.Transition C NN)
       else .global .noop) = sched := by
  split <;> rfl

theorem scheduleAt_schedHandle {K M C NN : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M)) (sched : EnumeratedNetwork.Schedule)
    (tr : EnumeratedNetwork.Transition (JoinProgram.MapContext K C) NN) (k : K) :
    JoinNetwork.scheduleAt codec (EnumeratedNetwork.schedHandle sched tr) k =
      EnumeratedNetwork.schedHandle (JoinNetwork.scheduleAt codec sched k)
        (JoinNetwork.baseTransitionAt codec tr k) := by
  cases tr with
  | global g => rfl
  | local_ dest ctx l =>
    cases l with
    | interrupt =>
      simp only [JoinNetwork.baseTransitionAt]
      split_ifs <;> rfl
    | timeout t =>
      simp only [JoinNetwork.baseTransitionAt, EnumeratedNetwork.schedHandle,
          JoinNetwork.scheduleAt]
      by_cases h1 : t ≤ sched.time <;>
        by_cases h2 : (dest ∉ sched.donet ∨ t > sched.donet.get! dest) <;>
        simp only [h1, h2, ite_true, ite_false]
    | message c s m p =>
      have hpk :
          ∀ (P : Finset EnumeratedNetwork.MessageEvent) (mevt : EnumeratedNetwork.MessageEvent),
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
        simp only [EnumeratedNetwork.schedHandle, JoinNetwork.scheduleAt]
        rw [hpk _ _ rfl hdk]
      | some km =>
        simp only
        by_cases hk : km.1 = k
        · simp only [hk, ite_true, EnumeratedNetwork.schedHandle, JoinNetwork.scheduleAt]
          rw [pendingAt_eq_filter, pendingAt_eq_filter]
          congr 1
          ext e
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
          tauto
        · have hdk : ((JoinProgram.codecAt codec k).dec m).isSome = false := by
            simp [JoinProgram.codecAt, JoinProgram.decoderAt, hd, hk]
          simp only [hk, ite_false]
          rw [schedHandle_other]
          simp only [EnumeratedNetwork.schedHandle, JoinNetwork.scheduleAt]
          rw [hpk _ _ rfl hdk]

theorem scheduleAt_schedTransmit {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    {K M : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M))
    (sched : EnumeratedNetwork.Schedule) (buf bufk : Buffer) (dest : Nat) (k : K)
    (hs : JoinNetwork.signedAt codec (EnumeratedNetwork.sealMessages buf dest) k =
      EnumeratedNetwork.sealMessages bufk dest) (hp : JoinNetwork.pendingAt codec
      (EnumeratedNetwork.transmitMessages crypto addr buf dest sched.time) k =
      EnumeratedNetwork.transmitMessages crypto addr bufk dest sched.time) :
    JoinNetwork.scheduleAt codec (EnumeratedNetwork.schedTransmit crypto addr sched buf dest)
        k =
      EnumeratedNetwork.schedTransmit crypto addr (JoinNetwork.scheduleAt codec sched k)
        bufk dest := by
  by_cases hst : sched.stable = true
  · simp only [EnumeratedNetwork.schedTransmit, JoinNetwork.scheduleAt, hst,
      ite_true, signedAt_sum, pendingAt_sum, hs, hp]
  · have hst' : sched.stable = false := by simpa using hst
    simp [EnumeratedNetwork.schedTransmit, JoinNetwork.scheduleAt, hst', signedAt_sum, hs]

theorem schedTransmit_empty {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (sched : EnumeratedNetwork.Schedule) (dest : Nat) :
    EnumeratedNetwork.schedTransmit crypto addr sched ∅ dest = sched := by
  cases sched
  simp only [EnumeratedNetwork.schedTransmit, EnumeratedNetwork.sealMessages,
    EnumeratedNetwork.transmitMessages,
    Finset.biUnion_empty, Finset.union_empty]
  split <;> rfl

theorem tickOk_at {MPP PP K N M C : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M))
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)
    (pgen : K → MPP → PP) (st : EnumeratedNetwork.State (JoinProgram.MapNode MPP K N))
    (k : K) (h : EnumeratedNetwork.TickOk st.sched st.nodes.length) :
    EnumeratedNetwork.TickOk (JoinNetwork.stateAt codec prog pgen st k).sched
      (JoinNetwork.stateAt codec prog pgen st k).nodes.length := by
  have hlen : (JoinNetwork.stateAt codec prog pgen st k).nodes.length =
      st.nodes.length := by simp [JoinNetwork.stateAt, JoinNetwork.nodesAt]
  rw [hlen]
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun evt ⟨he, hd⟩ => ?_, fun id => h2 id⟩
  simp only [JoinNetwork.stateAt, JoinNetwork.scheduleAt, pendingAt_eq_filter,
    Finset.mem_filter] at he ⊢
  exact h1 evt ⟨he.1, hd⟩

theorem nextState_local_nok {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (handle : EnumeratedNetwork.Handler Node Context Nonce)
    (st : EnumeratedNetwork.State Node) (dest : Nat)
    (ctx : Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : ¬ EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l)) :
    EnumeratedNetwork.nextState crypto addr handle st (EnumeratedNetwork.Transition.local_ dest ctx l) =
      { st with sched := EnumeratedNetwork.schedHandle st.sched
                 (EnumeratedNetwork.Transition.local_ dest ctx l) } := by
  unfold EnumeratedNetwork.nextState
  rw [dite_eq_left h]
  cases l <;> rfl

theorem nextState_local_ok {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (handle : EnumeratedNetwork.Handler Node Context Nonce)
    (st : EnumeratedNetwork.State Node) (dest : Nat)
    (ctx : Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l)) :
    EnumeratedNetwork.nextState crypto addr handle st (EnumeratedNetwork.Transition.local_ dest ctx l) =
      let time := if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0
      let procs := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
                                                                               st.sched.signed time
      let input : Runtime.Input Buffer Context LazySignature :=
        { sys := procs, env := ∅, ctx := ctx,
          evt := EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ dest ctx l) }
      let r := handle (st.nodes[dest]!.get h.2.1) input
      { sched := EnumeratedNetwork.schedTransmit crypto
          addr (EnumeratedNetwork.schedHandle st.sched (EnumeratedNetwork.Transition.local_ dest ctx l))
            r.2 dest,
        nodes := st.nodes.set dest (some r.1) } := by
  unfold EnumeratedNetwork.nextState
  rw [dite_eq_right (not_not.2 h)]

def TimeoutOk {Nonce : Type} (l : EnumeratedNetwork.LocalTransition Nonce) (T : Nat) :
    Prop :=
  match l with
  | .timeout t => t ≤ T
  | _ => True

theorem transitionOk_local_iff {Node Context Nonce : Type}
    (st : EnumeratedNetwork.State Node)
    (dest : Nat) (ctx : Context) (l : EnumeratedNetwork.LocalTransition Nonce) :
    EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l) ↔
      dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
        TimeoutOk l st.sched.time := by
  cases l <;> exact Iff.rfl

theorem baseTransitionAt_shape {K M C NN : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M))
    (dest : Nat) (ctx : JoinProgram.MapContext K C)
    (l : EnumeratedNetwork.LocalTransition NN) (k : K) :
    JoinNetwork.baseTransitionAt codec (EnumeratedNetwork.Transition.local_ dest ctx l)
      k = .global .noop ∨ ∃ lk, JoinNetwork.baseTransitionAt codec
        (EnumeratedNetwork.Transition.local_ dest ctx l) k =
        .local_ dest (ctx.kctx k) lk ∧ ∀ T, TimeoutOk lk T ↔ TimeoutOk l T := by
  cases l with
  | interrupt =>
    simp only [JoinNetwork.baseTransitionAt]
    split_ifs <;>
        first | exact Or.inl rfl | exact Or.inr ⟨_, rfl, fun T => Iff.rfl⟩
  | timeout t => exact Or.inr ⟨.timeout t, rfl, fun T => Iff.rfl⟩
  | message c s m p =>
    simp only [JoinNetwork.baseTransitionAt]
    split <;> split_ifs <;>
        first | exact Or.inl rfl | exact Or.inr ⟨_, rfl, fun T => Iff.rfl⟩

theorem baseTransitionAt_local {MPP K N M C NN : Type} [DecidableEq K]
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (K × M)) (dest : Nat)
    (ctx : JoinProgram.MapContext K C) (l : EnumeratedNetwork.LocalTransition NN)
    (node : JoinProgram.MapNode MPP K N) (k : K) :
    (JoinNetwork.baseTransitionAt codec (EnumeratedNetwork.Transition.local_ dest ctx l)
      k = .global .noop ∧
      k ∉ virtualIter codec.dec ctx.iter node (EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ dest ctx l))) ∨
    ∃ lk, JoinNetwork.baseTransitionAt codec
        (EnumeratedNetwork.Transition.local_ dest ctx l) k =
        .local_ dest (ctx.kctx k) lk ∧ EnumeratedNetwork.transitionEvent crypto
          (EnumeratedNetwork.Transition.local_ dest (ctx.kctx k) lk :
              EnumeratedNetwork.Transition C NN) =
        JoinProgram.eventFor k codec.dec (EnumeratedNetwork.transitionEvent crypto
              (EnumeratedNetwork.Transition.local_ dest ctx l)) ∧
      (k ∈ virtualIter codec.dec ctx.iter node (EnumeratedNetwork.transitionEvent crypto
              (EnumeratedNetwork.Transition.local_ dest ctx l)) ∨
        ((∃ t, l = .timeout t) ∧ k ∉ node.knode)) ∧
      (∀ T, TimeoutOk lk T ↔ TimeoutOk l T) := by
  cases l with
  | interrupt =>
    simp only [JoinNetwork.baseTransitionAt,
        EnumeratedNetwork.transitionEvent, virtualIter]
    generalize (if ctx.iter.length = (JoinProgram.setOf_ ctx.iter).card then ctx.iter
      else []) = I
    by_cases hk : k ∈ I
    · right
      refine ⟨.interrupt, by simp [hk], rfl,
                              Or.inl (by simp [JoinProgram.setOf_, hk]),
        fun T => Iff.rfl⟩
    · left
      exact ⟨by simp [hk], by simp [JoinProgram.setOf_, hk]⟩
  | timeout t =>
    right
    refine ⟨.timeout t, rfl, rfl, ?_, fun T => Iff.rfl⟩
    by_cases hk : k ∈ node.knode
    · left
      simp only [EnumeratedNetwork.transitionEvent, virtualIter]
      generalize (if ctx.iter.length = (JoinProgram.setOf_ ctx.iter).card then ctx.iter
        else []) = I
      by_cases hs : JoinProgram.setOf_ I = node.knode.keys
      · simp [hs, hk]
      · simp [hs, hk]
    · exact Or.inr ⟨⟨t, rfl⟩, hk⟩
  | message c s m p =>
    simp
      only [JoinNetwork.baseTransitionAt, EnumeratedNetwork.transitionEvent, virtualIter,
      JoinProgram.eventFor]
    generalize (if ctx.iter.length = (JoinProgram.setOf_ ctx.iter).card then ctx.iter
      else []) = I
    cases hd : codec.dec m with
    | none =>
      simp only
      by_cases hk : k ∈ I
      · right
        refine ⟨.interrupt, by simp [hk], rfl,
                                Or.inl (by simp [JoinProgram.setOf_, hk]),
          fun T => Iff.rfl⟩
      · left
        exact ⟨by simp [hk], by simp [JoinProgram.setOf_, hk]⟩
    | some km =>
      simp only
      by_cases hkm : km.1 = k
      · right
        refine ⟨.message c s m p, by simp [hkm], by simp [hkm], ?_,
          fun T => Iff.rfl⟩
        left
        split <;> simp [JoinProgram.setOf_, hkm]; simp_all
      · by_cases hk : k ∈ I
        · right
          refine ⟨.interrupt, by simp [hkm, hk], by simp [hkm], ?_,
            fun T => Iff.rfl⟩
          left
          split <;> simp [JoinProgram.setOf_, hk]
        · left
          refine ⟨by simp [hkm, hk], ?_⟩
          split <;> simp [JoinProgram.setOf_, hk, Ne.symm hkm]

theorem key_buffer {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    {K M : Type} [DecidableEq K] (codec : Codec.Bytes (K × M))
    (hc : CodecPreservesKey codec) (k : K) (buf bufk : Buffer)
    (iterV : Finset K) (V : K → Buffer) (dest time : Nat)
    (T1 : ∀ tx ∈ buf, ∃ key, key ∈ iterV ∧ tx ∈ V key)
    (T3 : ∀ key, NetworkAbstraction.TransmissionEncodingValidBuffer
      (JoinProgram.codecAt codec key) (V key)) (hk : k ∈ iterV → bufk = V k)
    (hsub : bufk ⊆ buf)
    (hbk : NetworkAbstraction.TransmissionEncodingValidBuffer
      (JoinProgram.codecAt codec k)
      bufk) : JoinNetwork.signedAt codec (EnumeratedNetwork.sealMessages buf dest) k =
      EnumeratedNetwork.sealMessages bufk dest ∧
    JoinNetwork.pendingAt codec (EnumeratedNetwork.transmitMessages crypto addr buf dest time)
        k =
      EnumeratedNetwork.transmitMessages crypto addr bufk dest time := by
  constructor
  · rw [signedAt_eq_filter]
    ext e
    simp only [Finset.mem_filter, EnumeratedNetwork.sealMessages, Finset.mem_biUnion,
      Dafny.Set.mem_ofFn]
    constructor
    · rintro ⟨⟨tx, htx, i, hi, rfl⟩, hd⟩
      obtain ⟨key, hkey, hv⟩ := T1 tx htx
      have henc := (T3 key tx hv).2 i hi
      have hkk : key = k := by
        rw [← decode_at_iff codec hc key k _ henc]
        simpa [hi] using hd
      subst hkk
      exact ⟨tx, by rw [hk hkey]; exact hv, i, hi, rfl⟩
    · rintro ⟨tx, htx, i, hi, rfl⟩
      refine ⟨⟨tx, hsub htx, i, hi, rfl⟩, ?_⟩
      have := (decode_at_iff codec hc k k _ ((hbk tx htx).2 i hi)).2 rfl
      simpa [hi] using this
  · rw [pendingAt_eq_filter]
    ext e
    simp only [Finset.mem_filter, EnumeratedNetwork.mem_transmitMessages]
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

theorem list_set_self {α : Type} [Inhabited α] (l : List α) (i : Nat) (a : α)
    (h : i < l.length) (ha : l[i]! = a) : l.set i a = l := by
  subst ha
  rw [getElem!_pos l i h]
  exact List.set_getElem_self h

theorem nextState_noop {Node Context Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node) :
    EnumeratedNetwork.nextState crypto addr handle st
      (EnumeratedNetwork.Transition.global .noop : EnumeratedNetwork.Transition Context Nonce) =
        st := by
  unfold EnumeratedNetwork.nextState
  rw [dite_eq_right (by simp [EnumeratedNetwork.TransitionOk])]

theorem nextState_stabilize {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node) :
    EnumeratedNetwork.nextState crypto addr handle st
      (EnumeratedNetwork.Transition.global .stabilize : EnumeratedNetwork.Transition
          Context Nonce) =
      { st with sched := { st.sched with stable := true } } := by
  unfold EnumeratedNetwork.nextState
  rw [dite_eq_right (by simp [EnumeratedNetwork.TransitionOk])]

theorem nextState_tick_ok {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (h : EnumeratedNetwork.TickOk st.sched st.nodes.length) :
    EnumeratedNetwork.nextState crypto addr handle st
      (EnumeratedNetwork.Transition.global .tick : EnumeratedNetwork.Transition Context Nonce) =
      { st with sched := { st.sched with time := st.sched.time + 1 } } := by
  unfold EnumeratedNetwork.nextState
  rw [dite_eq_right (by simp [EnumeratedNetwork.TransitionOk, h])]

theorem nextState_tick_nok {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (h : ¬ EnumeratedNetwork.TickOk st.sched st.nodes.length) :
    EnumeratedNetwork.nextState crypto addr handle st
      (EnumeratedNetwork.Transition.global .tick : EnumeratedNetwork.Transition Context Nonce) =
        st := by
  unfold EnumeratedNetwork.nextState
  rw [dite_eq_left (by simp [EnumeratedNetwork.TransitionOk, h])]

theorem transmitsValid_signed {K M PP N C NN : Type} [DecidableEq K]
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (K × M)) (k : K)
    (prog : EnumeratedNetwork.Program PP N C)
    (h : TransmitsValid crypto (JoinProgram.codecAt codec k) prog) (node : N)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (env : Buffer) (ctx : C) (evt : Event) : prog.handle node
        { sys := EnumeratedNetwork.procedures crypto honest signed time, env :=
            env, ctx := ctx,
          evt := evt } =
      prog.handle node
        { sys := EnumeratedNetwork.procedures crypto honest
            (JoinNetwork.signedAt codec signed k) time,
          env := env, ctx := ctx, evt := evt } := by
  let input : Runtime.Input Buffer C LazySignature :=
    { sys := EnumeratedNetwork.procedures crypto honest signed time, env := env, ctx :=
        ctx, evt := evt }
  exact (h node input honest signed time).2.1

theorem transmitsValid_enc {PP N C NN M : Type} (crypto : Cryptosystem NN)
    (codec : Codec.Bytes M) (prog : EnumeratedNetwork.Program PP N C)
    (h : TransmitsValid crypto codec prog) (node : N) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time) (ctx : C) (evt : Event) :
    NetworkAbstraction.TransmissionEncodingValidBuffer codec (prog.handle node
        { sys := EnumeratedNetwork.procedures crypto honest signed time,
            env := ∅, ctx := ctx,
          evt := evt }).2 := by
  let input : Runtime.Input Buffer C LazySignature :=
    { sys := EnumeratedNetwork.procedures crypto honest signed time, env := ∅, ctx :=
        ctx, evt := evt }
  exact (h node input honest signed time).2.2

theorem option_get_eq {α : Type} (o : Option α) (h : o.isSome = true) (x : α)
    (hx : o = some x) : o.get h = x := by
  subst hx; rfl

theorem composition_next_k {MPP PP N M C NN K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes (K × M))

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (st : EnumeratedNetwork.State (JoinProgram.MapNode MPP K N))
    (tr : EnumeratedNetwork.Transition (JoinProgram.MapContext K C) NN)
    (k : K)

    (h1 : CodecPreservesKey codec)
    (h2 : ValidChoice choice)
    (h3 : ∀ k, TransmitsValid crypto (JoinProgram.codecAt codec k)
      (ProgramCodec.program prog (JoinProgram.codecAt codec k)))
    (h4 : JoinNetwork.EmptyIsInit prog)
    (h5 : ParameterizationConditionNextAt choice keys pgen crypto addr codec
        prog st tr k) :
    let mprog := JoinProgram.compile choice prog pgen
    let eprog := ProgramCodec.program (prog := mprog) (codec := codec)
    let cspec := SimpleNetwork.spec eprog crypto addr keys

    let trk := JoinNetwork.baseTransitionAt codec
        (NetworkAbstraction.filterTransition st tr) k
    let codeck := JoinProgram.codecAt codec k
    let paramsk := JoinNetwork.computeParams keys pgen k
    let eprogk := ProgramCodec.program prog codeck
    let cspeck := SimpleNetwork.spec eprogk crypto addr paramsk

    let st' := cspec.next st tr
    let stk := JoinNetwork.stateAt codec prog pgen st k
    let stk' := JoinNetwork.stateAt codec prog pgen st' k

    stk' = cspeck.next stk trk := by
  dsimp only
  simp only [SimpleNetwork.spec, EnumeratedNetwork.next]
  cases tr with
  | global g =>
    cases g with
    | stabilize =>
      simp only [NetworkAbstraction.filterTransition]
      rw [ite_eq_right (by simp)]
      simp only [JoinNetwork.baseTransitionAt, nextState_stabilize]
      rfl
    | tick =>
      simp only [NetworkAbstraction.filterTransition]
      by_cases hT : EnumeratedNetwork.TickOk st.sched st.nodes.length
      · rw [ite_eq_right (by simp [hT])]
        simp only [JoinNetwork.baseTransitionAt]
        rw [nextState_tick_ok _ _ _ _ hT, nextState_tick_ok _ _ _ _
            (tickOk_at codec prog pgen st k hT)]
        rfl
      · rw [ite_eq_left (by simp [hT])]
        simp only [JoinNetwork.baseTransitionAt]
        rw [nextState_tick_nok _ _ _ _ hT, nextState_noop]
    | noop =>
      simp only [NetworkAbstraction.filterTransition]
      rw [ite_eq_right (by simp)]
      simp only [JoinNetwork.baseTransitionAt]
      rw [nextState_noop, nextState_noop]
  | local_ dest ctx l =>
    simp only [NetworkAbstraction.filterTransition]
    rw [ite_eq_right (by simp)]
    have hstkn : (JoinNetwork.stateAt codec prog pgen st k).nodes = st.nodes.map
          (Option.map (fun nd => nodeOf prog pgen nd.params nd.knode k)) :=
      nodesAt_eq_map prog pgen st.nodes k
    have hlen : (JoinNetwork.stateAt codec prog pgen st k).nodes.length =
        st.nodes.length := by rw [hstkn, List.length_map]
    have hhon :
        EnumeratedNetwork.honestNodes (JoinNetwork.stateAt codec prog pgen st k).nodes =
        EnumeratedNetwork.honestNodes st.nodes := by
      rw [hstkn, honestNodes_map]
    have hE1 := scheduleAt_schedHandle codec st.sched
        (EnumeratedNetwork.Transition.local_ dest ctx l) k
    by_cases hok :
        EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l)
    · obtain ⟨node, hnode⟩ := Option.isSome_iff_exists.1 hok.2.1
      have hdl : dest < st.nodes.length := hok.1
      have hget : (st.nodes[dest]!).get hok.2.1 = node :=
          option_get_eq _ _ _ hnode
      have hstkd : (JoinNetwork.stateAt codec prog pgen st k).nodes[dest]! =
          some (nodeOf prog pgen node.params node.knode k) := by
        rw [hstkn, List.getElem!_map_optionMap, hnode]; rfl
      have hPT := h5.1
      have hPN := h5.2 dest
      simp only [ParameterizationConditionTransmission,
        ParameterizationConditionNodeAt,
        NetworkAbstraction.filterTransition, SimpleNetwork.spec,
          EnumeratedNetwork.next] at hPT hPN
      rw [ite_eq_right (by simp)] at hPT hPN
      rw [nextState_local_ok _ _ _ _ _ _ _ hok] at hPN
      dsimp only at hPN
      rw [hget] at hPN
      have hset : ∀ x, (st.nodes.set dest (some x))[dest]! = some x :=
          fun x => by simp [hdl]
      rw [hset, hnode] at hPN
      simp only at hPN
      rw [nextState_local_ok _ _ _ _ _ _ _ hok]
      dsimp only
      rw [hget]
      set time :=
          (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0) with
        htime
      set procs := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed time
        with hprocs
      set evt := EnumeratedNetwork.transitionEvent crypto
          (EnumeratedNetwork.Transition.local_ dest ctx l) with hevt0
      set iterV := virtualIter codec.dec ctx.iter node evt with hiterV
      set r := (ProgramCodec.program (JoinProgram.compile choice prog pgen)
        codec).handle node
        { sys := procs, env := ∅, ctx := ctx, evt := evt } with hr
      have hVH :=
        virtualHandle_representation choice prog pgen crypto codec node
        { sys := procs, env := ∅, ctx := ctx, evt := evt }
          (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed time rfl h2 h3 h4 rfl
      obtain ⟨⟨hpar, -, hnk⟩, hmk, hmt⟩ := hVH
      have hpar' : r.1.params = node.params := hpar
      have hnkk : nodeOf prog pgen r.1.params r.1.knode k =
          if k ∈ iterV then
            (prog.handle (JoinProgram.codecAt codec k)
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
      have hFnode : nodeOf prog pgen node.params node.knode k =
          nodeOf prog pgen node.params node.knode k := rfl
      have hnodes :
          ∀ x, JoinNetwork.nodesAt prog pgen (st.nodes.set dest (some x)) k =
          (JoinNetwork.stateAt codec prog pgen st k).nodes.set dest
            (some (nodeOf prog pgen x.params x.knode k)) := by
        intro x
        rw [hstkn, nodesAt_eq_map, List.map_set]
        rfl
      rcases baseTransitionAt_local crypto codec dest ctx l node k with
        ⟨hN, hkV⟩ | ⟨lk, hL, hevt, hkV, htm⟩
      ·
        rw [hN, nextState_noop]
        have KB := key_buffer crypto addr codec h1 k r.2 ∅ iterV V dest
          (EnumeratedNetwork.schedHandle st.sched
              (EnumeratedNetwork.Transition.local_ dest ctx l)).time T1 T3
          (fun h => absurd h hkV) (Finset.empty_subset _)
            (fun tx h => by simp at h)
        simp only [JoinNetwork.stateAt] at hE1 hnodes ⊢
        rw [scheduleAt_schedTransmit crypto addr codec _ r.2 ∅ dest k KB.1 KB.2,
          schedTransmit_empty, hE1, hN, hnodes]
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
        have hok' := (transitionOk_local_iff _ _ _ _).1 hok
        have hokk :
            EnumeratedNetwork.TransitionOk (JoinNetwork.stateAt codec prog pgen st k)
            (EnumeratedNetwork.Transition.local_ dest (ctx.kctx k) lk) := by
          rw [transitionOk_local_iff]
          exact ⟨hlen.symm ▸ hdl, by rw [hstkd]; rfl, (htm _).2 hok'.2.2⟩
        rw [nextState_local_ok _ _ _ _ _ _ _ hokk]
        dsimp only
        rw [option_get_eq _ _ _ hstkd, hhon]
        have hRK :
            (ProgramCodec.program prog (JoinProgram.codecAt codec k)).handle
            (nodeOf prog pgen node.params node.knode k)
            { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
                (JoinNetwork.stateAt codec prog pgen st k).sched.signed
                (if dest ∈
                    (JoinNetwork.stateAt codec prog pgen st k).sched.donet then
                  (JoinNetwork.stateAt codec prog pgen st k).sched.donet.get!
                      dest else 0),
              env := ∅, ctx := ctx.kctx k,
              evt := EnumeratedNetwork.transitionEvent crypto
                  (EnumeratedNetwork.Transition.local_ dest (ctx.kctx k) lk) } =
            prog.handle (JoinProgram.codecAt codec k)
              (nodeOf prog pgen node.params node.knode k)
              { sys := procs, env := ∅, ctx := ctx.kctx k,
                evt := JoinProgram.eventFor k codec.dec evt } := by
          rw [hevt]
          exact
              (transmitsValid_signed crypto codec k _ (h3 k) _ _ _ _ _ _ _).symm
        rw [hRK]
        set bufk := (prog.handle (JoinProgram.codecAt codec k)
          (nodeOf prog pgen node.params node.knode k)
          { sys := procs, env := ∅, ctx := ctx.kctx k,
            evt := JoinProgram.eventFor k codec.dec evt }).2 with hbufk
        have hbV : bufk = V k := rfl
        have hsub : bufk ⊆ r.2 := by
          by_cases hk : k ∈ iterV
          · rw [hbV]; exact T2 k hk
          · obtain ⟨⟨t, rfl⟩, hkn⟩ := hkV.resolve_left hk
            simp only at hPT
            have := hPT ⟨hok, by rw [hstkd]; rfl⟩
            rw [hnode] at this
            simp only at this
            have hc : ((ProgramCodec.program prog
                (JoinProgram.codecAt codec k)).handle
                (nodeOf prog pgen node.params node.knode k)
                { sys := EnumeratedNetwork.procedures crypto
                    (EnumeratedNetwork.honestNodes st.nodes)
                    (JoinNetwork.stateAt codec prog pgen st k).sched.signed
                    (if dest ∈
                        st.sched.donet then st.sched.donet.get! dest else 0),
                  env := ∅, ctx := ctx.kctx k,
                  evt := EnumeratedNetwork.transitionEvent crypto
                    (JoinNetwork.baseTransitionAt codec
                      (EnumeratedNetwork.Transition.local_ dest ctx
                          (EnumeratedNetwork.LocalTransition.timeout t)) k) }).2
                = bufk := by
              rw [hL, hevt]
              exact congrArg Prod.snd
                  (transmitsValid_signed crypto codec k _ (h3 k) _ _
                  _ _ _ _ _).symm
            rw [option_get_eq _ _ _ hstkd, hc] at this
            have hVH2 :=
              virtualHandle_representation choice prog pgen crypto codec node
              { sys := procs, env := ∅, ctx := ctx, evt := evt }
                (EnumeratedNetwork.honestNodes st.nodes)
              st.sched.signed time rfl h2 h3 h4 rfl
            have hcard : bufk.card = 0 := by
              by_contra hne
              exact hkn (this ⟨hVH2, Nat.pos_of_ne_zero hne⟩)
            rw [Finset.card_eq_zero.1 hcard]
            exact Finset.empty_subset _
        have KB := key_buffer crypto addr codec h1 k r.2 bufk iterV V dest
          (EnumeratedNetwork.schedHandle st.sched
              (EnumeratedNetwork.Transition.local_ dest ctx l)).time T1 T3
          (fun _ => hbV) hsub (hbV ▸ T3 k)
        simp only [JoinNetwork.stateAt] at hE1 hnodes ⊢
        rw [scheduleAt_schedTransmit crypto addr codec _ r.2 bufk dest k KB.1 KB.2,
            hE1, hL, hnodes]
        congr 3
        by_cases hk : k ∈ iterV
        · rw [hnkk, ite_eq_left hk]
        · obtain ⟨⟨t, rfl⟩, hkn⟩ := hkV.resolve_left hk
          rw [hnkk, ite_eq_right hk]
          have := hPN ⟨trivial, hok, hkn, hk⟩
          simp only [JoinNetwork.baseTransitionAt] at this
          have hF : nodeOf prog pgen node.params node.knode k =
              prog.init (pgen k node.params) := by simp [nodeOf, hkn]
          have hc2 :
              (ProgramCodec.program prog (JoinProgram.codecAt codec k)).handle
              (prog.init (pgen k node.params))
              { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
                  (JoinNetwork.stateAt codec prog pgen st k).sched.signed
                  (if dest ∈
                      st.sched.donet then st.sched.donet.get! dest else 0),
                env := ∅, ctx := ctx.kctx k,
                evt := EnumeratedNetwork.transitionEvent crypto
                  (EnumeratedNetwork.Transition.local_ dest (ctx.kctx k)
                    (EnumeratedNetwork.LocalTransition.timeout t) :
                    EnumeratedNetwork.Transition C NN) } =
              prog.handle (JoinProgram.codecAt codec k)
                (prog.init (pgen k node.params))
                { sys := procs, env := ∅, ctx := ctx.kctx k,
                  evt := JoinProgram.eventFor k codec.dec evt } :=
            (transmitsValid_signed crypto codec k _ (h3 k) _ _ _ _ _ _ _).symm
          rw [hF]
          calc prog.init (pgen k node.params) = prog.init (pgen k r.1.params) := by rw [hpar']
            _ = _ := this.symm
            _ = _ := congrArg Prod.fst hc2
    · rw [nextState_local_nok _ _ _ _ _ _ _ hok]
      rcases baseTransitionAt_shape codec dest ctx l k with hN | ⟨lk, hL, htm⟩
      · rw [hN, nextState_noop]
        simp only [JoinNetwork.stateAt] at hE1 ⊢
        rw [hE1, hN]
        rfl
      · have hnok :
            ¬ EnumeratedNetwork.TransitionOk (JoinNetwork.stateAt codec prog pgen st k)
            (EnumeratedNetwork.Transition.local_ dest (ctx.kctx k) lk) := by
          intro hk
          rw [transitionOk_local_iff] at hk
          apply hok
          rw [transitionOk_local_iff]
          refine ⟨hlen ▸ hk.1, ?_, (htm _).1 hk.2.2⟩
          have := hk.2.1
          rw [hstkn, List.getElem!_map_optionMap] at this
          simpa using this
        rw [hL, nextState_local_nok _ _ _ _ _ _ _ hnok]
        simp only [JoinNetwork.stateAt] at hE1 ⊢
        rw [hE1, hL]

theorem filterTransition_at {MPP PP K N M C NN : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M))
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)
    (pgen : K → MPP → PP) (st : EnumeratedNetwork.State (JoinProgram.MapNode MPP K N))
    (tr : EnumeratedNetwork.Transition (JoinProgram.MapContext K C) NN) (k : K) :
    NetworkAbstraction.filterTransition
        (JoinNetwork.stateAt codec prog pgen st k)
        (JoinNetwork.baseTransitionAt codec
            (NetworkAbstraction.filterTransition st tr) k) =
      JoinNetwork.baseTransitionAt codec
        (NetworkAbstraction.filterTransition st tr) k := by
  have key : ∀ x : EnumeratedNetwork.Transition C NN,
      (x = .global .tick → EnumeratedNetwork.TickOk
        (JoinNetwork.stateAt codec prog pgen st k).sched
        (JoinNetwork.stateAt codec prog pgen st k).nodes.length) →
      NetworkAbstraction.filterTransition
        (JoinNetwork.stateAt codec prog pgen st k) x = x := by
    intro x hx
    unfold NetworkAbstraction.filterTransition
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact h1 (hx h2)
  apply key
  cases tr with
  | global g =>
    by_cases hT : EnumeratedNetwork.TickOk st.sched st.nodes.length
    · intro _
      exact tickOk_at codec prog pgen st k hT
    · intro h
      unfold NetworkAbstraction.filterTransition at h
      split at h
      · simp [JoinNetwork.baseTransitionAt] at h
      next hc =>
        simp only [JoinNetwork.baseTransitionAt] at h
        have hg : g = .tick := by simpa using h
        exact absurd ⟨hT, by rw [hg]⟩ hc
  | local_ dest ctx l =>
    intro h
    unfold NetworkAbstraction.filterTransition at h
    rw [ite_eq_right (by simp)] at h
    rcases baseTransitionAt_shape codec dest ctx l k with h' | ⟨lk, h', _⟩ <;> rw [h'] at h <;>
      simp at h

def MapCond {K M C NN AS AT : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M))
    (cond : K → AS → AbstractNetwork.Transition C NN AT → Prop)
    (ast : K → Option AS)
    (atr : AbstractNetwork.Transition (JoinProgram.MapContext K C) NN
      (K → AT)) : Prop :=
  ∀ k, ∀ h : Dafny.IMap.Mem ast k,
    cond k (Dafny.IMap.get ast k h) (JoinNetwork.transitionAt codec atr k)

theorem mapCond_at {MPP PP N M C NN AS AT AF P K : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M))
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)
    (pgen : K → MPP → PP)
    (ref0 : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)
    (cond : K → AS → AbstractNetwork.Transition C NN AT → Prop)
    (st : EnumeratedNetwork.State (JoinProgram.MapNode MPP K N))
    (tr : EnumeratedNetwork.Transition (JoinProgram.MapContext K C) NN) (k : K)
    (h : MapCond codec cond ((JoinNetwork.compose prog pgen ref0 codec).st st)
      (NetworkAbstraction.interpretTransition
        (JoinNetwork.compose prog pgen ref0 codec).tr st tr)) :
    cond k ((ref0 k (JoinProgram.codecAt codec k)).st
        (JoinNetwork.stateAt codec prog pgen st k))
      (NetworkAbstraction.interpretTransition
        (ref0 k (JoinProgram.codecAt codec k)).tr
        (JoinNetwork.stateAt codec prog pgen st k)
        (JoinNetwork.baseTransitionAt codec
          (NetworkAbstraction.filterTransition st tr) k)) := by
  have := h k (show Dafny.IMap.Mem
    (JoinNetwork.interpretState codec prog pgen ref0 st) k from rfl)
  simp only [NetworkAbstraction.interpretTransition, filterTransition_at]
  simp only [JoinNetwork.compose, JoinNetwork.interpretState,
    JoinNetwork.interpretTransition, JoinNetwork.transitionAt,
    NetworkAbstraction.interpretTransition, Dafny.IMap.get, Option.get_some]
    at this
  exact this

theorem composition_invarOkNext {MPP PP N M C NN AS AT AF P K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes (K × M))
    (eqv : K → C → C → Prop)

    (ref0 : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (spec : K → Codec.Bytes M → SimpleSpec.T AS
        (AbstractNetwork.Transition C NN AT) AF)
    (xinvar : K → Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop)
    (cond : K → AS → AbstractNetwork.Transition C NN AT → Prop)

    (h1 : ∀ k, NetworkAbstraction.SoundnessConditions crypto
      addr (JoinProgram.codecAt codec k)
      (eqv k) (JoinNetwork.computeParams keys pgen k) (ref0 k) prog
        (spec k) (xinvar k) (cond k))

    (h2 : CodecPreservesKey codec)
    (h3 : ValidChoice choice)
    (h4 : ∀ k, TransmitsValid crypto (JoinProgram.codecAt codec k)
      (ProgramCodec.program prog (JoinProgram.codecAt codec k)))
    (h5 : JoinNetwork.EmptyIsInit prog) :
    let mref := JoinNetwork.compose prog pgen ref0
    let eref := mref codec

    let mspec := mapAbstractSpec spec
    let aspec := mspec codec

    let mprog := JoinProgram.compile choice prog pgen
    let eprog := ProgramCodec.program (prog := mprog) (codec := codec)

    let mxinvar := MapCrossInvar codec prog pgen xinvar

    ∀ st tr, ParameterizationConditionNext choice keys pgen crypto
      addr codec prog st tr →
      NetworkAbstraction.InvarOkNextAt crypto addr codec eref.st eref.tr
        eref.Invar aspec.next eprog.handle mxinvar (MapCond codec cond)
        st tr := by
  dsimp only
  intro st tr hpc
  simp only [NetworkAbstraction.InvarOkNextAt]
  rintro ⟨hinv, hx, hcond⟩
  simp only [MapCrossInvar]
  intro k hk
  have hN := (h1 k).2.2.1 (JoinNetwork.stateAt codec prog pgen st k)
    (JoinNetwork.baseTransitionAt codec
        (NetworkAbstraction.filterTransition st tr) k)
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
  rw [filterTransition_at] at this
  have hS : JoinNetwork.stateAt codec prog pgen
      (EnumeratedNetwork.next crypto
        addr (ProgramCodec.program (JoinProgram.compile choice prog pgen)
        codec).handle st (NetworkAbstraction.filterTransition st tr)) k =
      EnumeratedNetwork.next crypto
        addr (ProgramCodec.program prog (JoinProgram.codecAt codec k)).handle
        (JoinNetwork.stateAt codec prog pgen st k)
        (JoinNetwork.baseTransitionAt codec
            (NetworkAbstraction.filterTransition st tr) k) := by
    simp only [EnumeratedNetwork.next]
    rw [ProofBuilder.nextState_filterTransition]
    exact composition_next_k choice keys pgen crypto addr codec prog st tr k h2
        h3 h4 h5 (hpc k)
  convert this using 2
  simp [Dafny.IMap.get, Dafny.IMap.Mem, mapAbstractSpec, JoinNetwork.next,
    JoinNetwork.compose,
    JoinNetwork.interpretState, JoinNetwork.interpretTransition,
      JoinNetwork.transitionAt]

noncomputable def PartialSoundnessConditionsInit
    {MPP PP N M C NN AS AT AF P K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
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
  let eprog := ProgramCodec.program (prog := mprog) (codec := codec)

  let ref := NetworkAbstraction.innerRefinement eref
  let cspec := SimpleNetwork.spec eprog crypto addr keys
  let aspec := mspec codec

  (∀ st, SimpleInductive.RefinesInit ref cspec aspec st)

noncomputable def PartialSoundnessConditionsNext
    {MPP PP N M C NN AS AT AF P K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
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
  let eprog := ProgramCodec.program (prog := mprog) (codec := codec)

  let ref := NetworkAbstraction.innerSemirefinement (MapCond codec cond) eref
  let cspec := SimpleNetwork.spec eprog crypto addr keys
  let aspec := mspec codec

  (∀ st tr, ParameterizationConditionNext choice keys pgen crypto
    addr codec prog st tr → SimpleInductive.SemirefinesLocal ref cspec aspec st tr)

noncomputable def PartialSoundnessConditionsFair
    {MPP PP N M C NN AS AT AF P K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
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
  let eprog := ProgramCodec.program (prog := mprog) (codec := codec)

  let ref := NetworkAbstraction.innerSemirefinement (MapCond codec cond) eref
  let cspec := SimpleNetwork.spec eprog crypto addr keys
  let aspec := mspec codec

  (∀ atask st tr, ParameterizationConditionNext choice keys pgen crypto
    addr codec prog st tr →
    SimpleInductive.SemirefinesTask ref cspec aspec atask st tr)

noncomputable def PartialSoundnessConditionsInvarInit
    {MPP PP N M C NN AS AT AF P K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN)
    (codec : Codec.Bytes (K × M))

    (ref0 : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (xinvar : K → Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop) : Prop :=
  let mref := JoinNetwork.compose prog pgen ref0
  let mprog := JoinProgram.compile choice prog pgen
  let mxinvar := MapCrossInvar codec prog pgen xinvar

  let eref := mref codec
  let eprog := ProgramCodec.program (prog := mprog) (codec := codec)

  (∀ st, NetworkAbstraction.InvarOkInitAt codec keys eref.st
      eprog.init mxinvar st)

noncomputable def PartialSoundnessConditionsInvarNext
    {MPP PP N M C NN AS AT AF P K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes (K × M))

    (ref0 : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (spec : K → Codec.Bytes M → SimpleSpec.T AS
        (AbstractNetwork.Transition C NN AT) AF)
    (xinvar : K → Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop)
    (cond : K → AS → AbstractNetwork.Transition C NN AT → Prop) : Prop :=
  let mref := JoinNetwork.compose prog pgen ref0
  let mprog := JoinProgram.compile choice prog pgen
  let mspec := mapAbstractSpec spec
  let mxinvar := MapCrossInvar codec prog pgen xinvar

  let eref := mref codec
  let eprog := ProgramCodec.program (prog := mprog) (codec := codec)

  let aspec := mspec codec

  (∀ st tr, ParameterizationConditionNext choice keys pgen crypto
    addr codec prog st tr →
    NetworkAbstraction.InvarOkNextAt crypto addr codec eref.st eref.tr
      eref.Invar aspec.next eprog.handle mxinvar (MapCond codec cond) st tr)

noncomputable def PartialSoundnessConditions
    {MPP PP N M C NN AS AT AF P K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes (K × M))
    (eqv : K → C → C → Prop)

    (ref0 : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (spec : K → Codec.Bytes M → SimpleSpec.T AS
        (AbstractNetwork.Transition C NN AT) AF)
    (xinvar : K → Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop)
    (cond : K → AS → AbstractNetwork.Transition C NN AT → Prop) : Prop :=
  let mref := JoinNetwork.compose prog pgen ref0
  let eref := mref codec
  let ref := NetworkAbstraction.innerRefinement eref

  let mprog := JoinProgram.compile choice prog pgen
  let eprog := ProgramCodec.program (prog := mprog) (codec := codec)

  Order.WellFounded ref.Less ∧
  NetworkAbstraction.ProgramHandleValid eprog.handle crypto codec
      (JoinNetwork.MapContextEquiv eqv) ∧
  PartialSoundnessConditionsInit choice keys pgen crypto addr codec ref0 prog spec ∧
  PartialSoundnessConditionsNext choice keys pgen crypto addr codec ref0 prog spec
      cond ∧
  PartialSoundnessConditionsFair choice keys pgen crypto addr codec ref0 prog spec
      cond ∧
  PartialSoundnessConditionsInvarInit choice keys pgen crypto codec
      ref0 prog xinvar ∧
  PartialSoundnessConditionsInvarNext choice keys pgen crypto addr codec ref0
      prog spec xinvar cond

theorem programHandleValid_at {N C NN M : Type}
    (handle : Runtime.Handler N Buffer C LazySignature)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (eqv : C → C → Prop)
    (h : NetworkAbstraction.ProgramHandleValid handle crypto codec eqv)
    (node : N) (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope)
    (time : Time) (env : Buffer) (ctx ctx' : C) (evt : Event) :
    let sys := EnumeratedNetwork.procedures crypto honest signed time
    let sysv := { sys with
      verify := EnumeratedNetwork.verifyKey crypto honest
                   (NetworkAbstraction.signedFilter codec signed) }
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
  exact h node input ctx' honest signed time

theorem convert_programTransmitsValid {PP N C NN M : Type}
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M)
    (eqv : C → C → Prop) (prog : EnumeratedNetwork.Program PP N C)

    (h : NetworkAbstraction.ProgramHandleValid prog.handle crypto codec eqv) :
    TransmitsValid crypto codec prog := by
  intro node input honest signed time
  obtain ⟨h1, h2, h3, _⟩ := h node input input.ctx honest signed time
  exact ⟨h1, h3, h2⟩

theorem join_programTransmitsValid_handleKey
    {MParams Params Node Ctx Nonce Key Msg : Type}
    [DecidableEq Key] (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Key × Msg)) (eqv : Key → Ctx → Ctx → Prop)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope) (time : Time)

    (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx LazySignature)
    (pgen : Key → MParams → Params)
    (sys : Runtime.Procedures Buffer LazySignature)
    (kctx : Key → Ctx)
    (evt : Event)
    (nodes0 : JoinProgram.MapNode MParams Key Node)
    (nodes : Dafny.Map Key Node)
    (env : Buffer)
    (iter : List Key)

    (h1 : sys = EnumeratedNetwork.procedures crypto honest signed time)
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
      { sys := EnumeratedNetwork.procedures crypto honest signed time, env :=
          ∅, ctx := kctx a,
        evt := JoinProgram.eventFor a codec.dec evt } with hr0
    have hA := (programHandleValid_at _ crypto _ _ (h2 a) node honest signed
      time env (kctx a) (kctx a) (JoinProgram.eventFor a codec.dec evt)).1
    simp only [ProgramCodec.program] at hA
    rw [hA]
    dsimp only
    obtain ⟨i1, i2⟩ := ih (if prog.empty (pgen a nodes0.params) r0.1 = true then nodes.erase a
      else nodes.insert a r0.1) (env ∪ r0.2)
    obtain ⟨j1, j2⟩ := ih (if prog.empty (pgen a nodes0.params) r0.1 = true then nodes.erase a
      else nodes.insert a r0.1) r0.2
    exact ⟨i1.trans j1.symm, by rw [i2, j2, Finset.union_assoc]⟩

theorem join_program_contextValid_handleKey
    {MParams Params Node Ctx Nonce Key Msg : Type}
    [DecidableEq Key] (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Key × Msg)) (eqv : Key → Ctx → Ctx → Prop)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope) (time : Time)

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

    (h1 : sys = EnumeratedNetwork.procedures crypto honest signed time)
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
      honest signed time env (kctx.kctx a) (kctx'.kctx a)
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

theorem signedFilter_at {K M : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M)) (k : K) (signed : Finset EnumeratedNetwork.Envelope) :
    NetworkAbstraction.signedFilter (JoinProgram.codecAt codec k)
        (NetworkAbstraction.signedFilter codec signed) =
      NetworkAbstraction.signedFilter (JoinProgram.codecAt codec k) signed := by
  have hid :
      (fun env : EnumeratedNetwork.Envelope => EnumeratedNetwork.Envelope.mk env.src env.msg) =
      id := by funext env; cases env; rfl
  simp only [NetworkAbstraction.signedFilter, hid, Finset.image_id,
      Finset.filter_filter]
  congr 1
  funext env
  simp only [JoinProgram.codecAt, JoinProgram.decoderAt]
  cases codec.dec env.msg with
  | none => simp
  | some km => simp

theorem handle_sysv_eq {K M N C NN : Type} [DecidableEq K]
    (handle : Runtime.Handler N Buffer C LazySignature)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (K × M)) (k : K)
    (eqv : C → C → Prop)
    (h : NetworkAbstraction.ProgramHandleValid handle crypto
        (JoinProgram.codecAt codec k) eqv)
    (node : N) (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope)
    (time : Time) (env : Buffer) (ctx : C) (evt : Event) : handle node
        { sys := EnumeratedNetwork.procedures crypto honest signed time, env :=
            env, ctx := ctx,
          evt := evt } =
      handle node
        { sys := { EnumeratedNetwork.procedures crypto honest signed time with
            verify := EnumeratedNetwork.verifyKey crypto honest
                    (NetworkAbstraction.signedFilter codec signed) },
          env := env, ctx := ctx, evt := evt } := by
  have a := (programHandleValid_at handle crypto _ _ h node honest signed
    time env ctx ctx evt).2.2.1
  have b := (programHandleValid_at handle crypto _ _ h node honest
    (NetworkAbstraction.signedFilter codec signed) time env ctx ctx evt).2.2.1
  rw [signedFilter_at] at b
  rw [a]
  exact b.symm

theorem join_programCodecValid_handleKey_aux
    {MParams Params Node Ctx Nonce Key Msg : Type}
    [DecidableEq Key] (crypto : Cryptosystem Nonce)
    (eqv : Key → Ctx → Ctx → Prop) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (prog : ProgramCodec.ProgramT Params Node Buffer Msg Ctx
        LazySignature) (pgen : Key → MParams → Params)
    (nodes0 : JoinProgram.MapNode MParams Key Node)
    (codec : Codec.Bytes (Key × Msg)) (kctx : Key → Ctx) (evt : Event)
    (h : ∀ k, NetworkAbstraction.ProgramHandleValid
      (ProgramCodec.program prog (JoinProgram.codecAt codec k)).handle crypto
      (JoinProgram.codecAt codec k) (eqv k)) :
    ∀ (iter : List Key) (nodes : Dafny.Map Key Node) (env : Buffer),
    JoinProgram.handleKey prog nodes0.params pgen
        (EnumeratedNetwork.procedures crypto honest signed time)
        kctx evt nodes0.knode nodes env codec iter =
      JoinProgram.handleKey prog nodes0.params pgen
        { EnumeratedNetwork.procedures crypto honest signed time with
          verify := EnumeratedNetwork.verifyKey crypto honest
              (NetworkAbstraction.signedFilter codec signed) }
        kctx evt nodes0.knode nodes env codec iter ∧
    (NetworkAbstraction.TransmissionEncodingValidBuffer codec env →
      NetworkAbstraction.TransmissionEncodingValidBuffer codec
        (JoinProgram.handleKey prog nodes0.params pgen
          (EnumeratedNetwork.procedures crypto honest signed time) kctx evt nodes0.knode
            nodes env codec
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
        honest signed time env (kctx a) (JoinProgram.eventFor a codec.dec evt)
      simp only [ProgramCodec.program] at e
      rw [e]
      exact (ih _ _).1
    · intro hv
      have hP := programHandleValid_at _ crypto _ _ (h a)
        (if hk :
            a ∈ nodes then nodes.get a hk else prog.init (pgen a nodes0.params))
        honest signed time env (kctx a) (kctx a)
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
    (signed : Finset EnumeratedNetwork.Envelope)
    (time : Time)

    (h : ∀ k, NetworkAbstraction.ProgramHandleValid
      (ProgramCodec.program prog (JoinProgram.codecAt codec k)).handle crypto
      (JoinProgram.codecAt codec k) (eqv k)) :
    let mprog :=
        ProgramCodec.program (JoinProgram.compile choice prog pgen) codec
    let meqv := JoinNetwork.MapContextEquiv eqv
    NetworkAbstraction.ProgramHandleValidAt mprog.handle crypto codec meqv node
      inputb ctx honest signed time := by
  intro mprog meqv
  simp only [mprog, meqv, NetworkAbstraction.ProgramHandleValidAt,
    ProgramCodec.program,
    JoinProgram.compile, JoinProgram.handle, JoinProgram.handleHelper]
  have hc : ∀ k, NetworkAbstraction.ProgramHandleValid
      (ProgramCodec.program prog (JoinProgram.codecAt codec k)).handle crypto
      (JoinProgram.codecAt codec k) (eqv k) := h
  obtain ⟨t1, t2⟩ :=
    join_programTransmitsValid_handleKey crypto codec eqv honest
    signed time prog
    pgen (EnumeratedNetwork.procedures crypto honest signed time) inputb.ctx.kctx
      inputb.evt node node.knode
    inputb.env (JoinProgram.handleIter choice codec.dec inputb.ctx.iter
        node.knode inputb.evt)
    rfl hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [t1, t2]
  · exact (join_programCodecValid_handleKey_aux crypto eqv honest signed time
      prog pgen node codec inputb.ctx.kctx inputb.evt hc _ node.knode ∅).2
        (by intro tx htx; simp at htx)
  · rw [(join_programCodecValid_handleKey_aux crypto eqv honest signed time prog
      pgen node codec inputb.ctx.kctx inputb.evt hc _ node.knode inputb.env).1]
  · rintro ⟨hiter, hk⟩
    rw [← hiter]
    have := join_program_contextValid_handleKey crypto codec eqv honest
      signed time prog pgen
      (EnumeratedNetwork.procedures crypto honest signed time) inputb.ctx ctx inputb.evt
        node node.knode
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
  intro node inputb ctx honest signed time
  exact join_programHandleValidAt choice pgen crypto codec eqv prog node inputb
    ctx honest signed time h

noncomputable def measureTrace {Carrier : Type} (less : Order.T Carrier)
    (trace : Trace.T Carrier) : Trace.T Carrier → Trace.T Nat :=
  if h : Order.WellFoundedTrace less trace then
    let fn : Trace.T Carrier → Trace.T Nat := Classical.choose h
    fn
  else
    let fn : Trace.T Carrier → Trace.T Nat := fun (_trace : Trace.T Carrier) =>
        { states := fun (_k : Nat) => 0, offset := 0 }
    fn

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
    (codec : Codec.Bytes (K × M))
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)
    (pgen : K → MPP → PP) (st : EnumeratedNetwork.State (JoinProgram.MapNode MPP K N))
    (tr : EnumeratedNetwork.Transition (JoinProgram.MapContext K C) NN) (k : K)
    (ctask : EnumeratedNetwork.Task) (h : SimpleNetwork.Fair ctask st tr) :
    SimpleNetwork.Fair ctask (JoinNetwork.stateAt codec prog pgen st k)
      (JoinNetwork.baseTransitionAt codec
          (NetworkAbstraction.filterTransition st tr) k) := by
  have hlen : (JoinNetwork.stateAt codec prog pgen st k).nodes.length =
      st.nodes.length := by simp [JoinNetwork.stateAt, JoinNetwork.nodesAt]
  have hloc : ∀ dest ctx l, NetworkAbstraction.filterTransition st
      (EnumeratedNetwork.Transition.local_ dest ctx l : EnumeratedNetwork.Transition
          (JoinProgram.MapContext K C) NN) =
      EnumeratedNetwork.Transition.local_ dest ctx l := by
    intro dest ctx l
    unfold NetworkAbstraction.filterTransition
    rw [ite_eq_right (by simp)]
  cases ctask with
  | stabilizeF =>
    cases tr with
    | global g =>
      cases g with
      | stabilize =>
        unfold NetworkAbstraction.filterTransition
        rw [ite_eq_right (by simp)]
        trivial
      | tick => exact absurd h id
      | noop => exact absurd h id
    | local_ dest ctx l => exact absurd h id
  | tickF =>
    obtain ⟨htr, hT⟩ := h
    cases tr with
    | global g =>
      cases g with
      | tick =>
        unfold NetworkAbstraction.filterTransition
        rw [ite_eq_right (by simp [hT])]
        exact ⟨trivial, tickOk_at codec prog pgen st k hT⟩
      | stabilize => exact absurd htr id
      | noop => exact absurd htr id
    | local_ dest ctx l => exact absurd htr id
  | timeoutF tdest =>
    intro hant
    have hant' : tdest < st.nodes.length ∧
        (tdest ∈ st.sched.donet →
            st.sched.time > st.sched.donet.get! tdest) := by
      rw [← hlen]; exact hant
    have h' := h hant'
    cases tr with
    | global g => exact absurd h' id
    | local_ dest ctx l =>
      cases l with
      | timeout time =>
        rw [hloc]
        exact h'
      | interrupt => exact absurd h' id
      | message c s m p => exact absurd h' id
  | messageF mevt =>
    intro hm
    simp only [JoinNetwork.stateAt, JoinNetwork.scheduleAt, pendingAt_eq_filter,
      Finset.mem_filter] at hm
    have h' := h hm.1
    cases tr with
    | global g => exact absurd h' id
    | local_ dest ctx l =>
      cases l with
      | message c s m p =>
        rw [hloc]
        obtain ⟨h1, h2, h3, h4, h5⟩ := h'
        have hd := hm.2
        rw [← h4] at hd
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
          exact ⟨h1, h2, h3, h4, h5⟩
      | interrupt => exact absurd h' id
      | timeout t => exact absurd h' id

theorem composition {MPP PP N M C NN AS AT AF P K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (keys : List (Option MPP)) (pgen : K → MPP → PP)

    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes (K × M))
    (eqv : K → C → C → Prop)

    (ref0 : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (spec : K → Codec.Bytes M → SimpleSpec.T AS
        (AbstractNetwork.Transition C NN AT) AF)
    (xinvar : K → Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop)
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
      (ProgramCodec.program prog (JoinProgram.codecAt codec k)) := fun k =>
    convert_programTransmitsValid crypto _ (eqv k) _ (h1 k).2.2.2
  refine ⟨?_, ?_⟩
  · rintro nodes input honest signed time ⟨hs, he⟩
    exact virtualHandle_representation choice prog pgen crypto codec nodes input
      honest signed time hs h3 hTV h4 he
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
      (composition_init_k choice keys pgen crypto addr codec prog st k hn.symm hs)
    exact ⟨fun k => (hRI k).1, fun k => ⟨rfl, (hRI k).2⟩⟩
  · rintro st tr hpc ⟨hcond, hinv⟩
    have hloc :=
      fun k => (h1 k).1.2.2.1 (JoinNetwork.stateAt codec prog pgen st k)
      (JoinNetwork.baseTransitionAt codec
          (NetworkAbstraction.filterTransition st tr) k)
      ⟨mapCond_at codec prog pgen ref0 cond st tr k hcond, hinv k⟩
    have hnk :=
      fun k => composition_next_k choice keys pgen crypto addr codec prog st
      tr k h2 h3 hTV h4 (hpc k)
    dsimp only at hnk hloc ⊢
    refine ⟨fun k => ?_, ?_⟩
    · rw [hnk k]; exact (hloc k).1
    · funext k
      have e := (hloc k).2
      simp only [NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
          NetworkAbstraction.interpretTransition] at e
      rw [filterTransition_at] at e
      simp only [NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        JoinNetwork.compose,
        JoinNetwork.interpretState, mapAbstractSpec, JoinNetwork.next]
      rw [dite_eq_left
        (show Dafny.IMap.Mem
          (JoinNetwork.interpretState codec prog pgen ref0 st) k
        from rfl), hnk k]
      congr 1
  · rintro ⟨k, af⟩ st tr hpc ⟨hcond, hinv⟩
    have hT := (h1 k).1.2.2.2 af (JoinNetwork.stateAt codec prog pgen st k)
      (JoinNetwork.baseTransitionAt codec
          (NetworkAbstraction.filterTransition st tr) k)
      ⟨mapCond_at codec prog pgen ref0 cond st tr k hcond, hinv k⟩
    have hnk := composition_next_k choice keys pgen crypto addr codec prog st tr k h2
        h3 hTV h4 (hpc k)
    dsimp only at hT hnk
    rw [← hnk] at hT
    simp only [NetworkAbstraction.innerRefinement,
      NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
      NetworkAbstraction.interpretTransition, filterTransition_at] at hT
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
  · exact composition_invarOkNext choice keys pgen crypto addr codec eqv ref0 prog
      spec xinvar cond h1 h2 h3 hTV h4

theorem parameterization_condition_inert {MPP PP N M C NN K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (choice : Finset K → K)
    (params : List (Option MPP)) (pgen : K → MPP → PP)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (K × M))
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)
    (h : JoinNetwork.InertUnderTimeout prog)
    (st : EnumeratedNetwork.State (JoinProgram.MapNode MPP K N))
    (tr : EnumeratedNetwork.Transition (JoinProgram.MapContext K C) NN) :
    ParameterizationConditionNext choice params pgen crypto addr codec
      prog st tr := by
  intro k
  refine ⟨?_, fun id => ?_⟩
  · simp only [ParameterizationConditionTransmission]
    cases tr with
    | global g => trivial
    | local_ dest ctx l =>
      cases l with
      | interrupt => trivial
      | message c s m p => trivial
      | timeout t =>
        intro hh
        cases hnd : st.nodes[dest]! with
        | none => trivial
        | some node =>
          rintro ⟨_, hc⟩
          by_contra hkn
          have hstkd : (JoinNetwork.stateAt codec prog pgen st k).nodes[dest]! =
              some (nodeOf prog pgen node.params node.knode k) := by
            simp only [JoinNetwork.stateAt]
            rw [nodesAt_eq_map, List.getElem!_map_optionMap, hnd]; rfl
          rw [option_get_eq _ _ _ hstkd] at hc
          have hF : nodeOf prog pgen node.params node.knode k =
              prog.init (pgen k node.params) := by simp [nodeOf, hkn]
          rw [hF] at hc
          have hft : NetworkAbstraction.filterTransition st
              (EnumeratedNetwork.Transition.local_ dest ctx
                (EnumeratedNetwork.LocalTransition.timeout t) :
                EnumeratedNetwork.Transition (JoinProgram.MapContext K C) NN) =
              EnumeratedNetwork.Transition.local_ dest ctx
                (EnumeratedNetwork.LocalTransition.timeout t) := by
            unfold NetworkAbstraction.filterTransition; rw
                [ite_eq_right (by simp)]
          rw [hft] at hc
          simp only [JoinNetwork.baseTransitionAt, EnumeratedNetwork.transitionEvent,
            ProgramCodec.program] at hc
          rw [h (JoinProgram.codecAt codec k) (pgen k node.params) _ trivial]
              at hc
          simp at hc
  · simp only [ParameterizationConditionNodeAt]
    split
    next dest ctx l node node' hn hn' =>
      rintro ⟨rfl, hok, -, -⟩
      simp only [SimpleNetwork.spec, EnumeratedNetwork.next] at hn'
      rw [nextState_local_ok _ _ _ _ _ _ _ hok] at hn'
      dsimp only at hn'
      have hset : ∀ x, (st.nodes.set dest (some x))[dest]! = some x :=
          fun x => by simp [hok.1]
      rw [hset] at hn'
      have hpar : node'.params = node.params := by
        rw [← Option.some.inj hn']
        show (st.nodes[dest]!.get _).params = node.params
        rw [option_get_eq _ _ _ hn]
      rw [hpar]
      split
      next dd trkctx time hb =>
        rw [hb]
        simp only [EnumeratedNetwork.transitionEvent, ProgramCodec.program]
        rw [h _ _ _ trivial]
      · rfl
    · trivial

theorem inertial_composition {MPP PP N M C NN AS AT AF P K : Type}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq K] (pgen : K → MPP → PP)
    (params : List (Option MPP))

    (choice : Finset K → K)

    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes (K × M))
    (eqv : K → C → C → Prop)

    (ref0 : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)

    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)

    (spec : K → Codec.Bytes M → SimpleSpec.T AS
        (AbstractNetwork.Transition C NN AT) AF)
    (xinvar : K → Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop)
    (cond : K → AS → AbstractNetwork.Transition C NN AT → Prop)

    (h1 : ∀ k, NetworkAbstraction.SoundnessConditions crypto
      addr (JoinProgram.codecAt codec k)
      (eqv k) (JoinNetwork.computeParams params pgen k) (ref0 k) prog
        (spec k) (xinvar k) (cond k))

    (h2 : JoinNetwork.InertUnderTimeout prog)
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
  have hPC :=
      parameterization_condition_inert (addr := addr) choice params pgen crypto codec prog h2
  obtain ⟨-, hP⟩ :=
    composition choice params pgen crypto addr codec eqv ref0 prog spec
    xinvar cond h1 h4 h5 h3
  simp only [PartialSoundnessConditions, PartialSoundnessConditionsInit,
    PartialSoundnessConditionsNext, PartialSoundnessConditionsFair,
    PartialSoundnessConditionsInvarInit,
      PartialSoundnessConditionsInvarNext] at hP
  obtain ⟨hwf, hphv, hinit, hnext, hfair, hii, hin⟩ := hP
  exact ⟨⟨hwf, hinit, fun st tr => hnext st tr (hPC st tr),
    fun a st tr => hfair a st tr (hPC st tr)⟩, hii, fun st tr =>
      hin st tr (hPC st tr), hphv⟩

end JoinNetworkImplementation
