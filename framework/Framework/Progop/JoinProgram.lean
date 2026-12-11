import Framework.Codec
import Framework.Dafny.Map
import Framework.Dafny.DescMap

open Runtime (Event)

namespace JoinProgram

structure MapContext (Key Ctx : Type) where
  iter : List Key
  kctx : Key → Ctx

instance instNonemptyMapContext {K C : Type} [hc : Nonempty C] :
    Nonempty (MapContext K C) := by
  obtain ⟨c⟩ := hc; exact ⟨⟨[], fun _ => c⟩⟩

structure MapNode (MParams Key Node : Type) where
  params : MParams
  kmap : Dafny.DescMap Key Node
  deriving DecidableEq

@[inline] def MapNode.knode {MParams Key Node : Type}
    (n : MapNode MParams Key Node) : Dafny.Map Key Node :=
  n.kmap.toMap

@[simp] theorem MapNode.knode_mk {MParams Key Node : Type} (p : MParams)
    (m : Dafny.DescMap Key Node) :
    (MapNode.mk p m).knode = m.toMap := rfl

@[simp] theorem MapNode.ofMap_knode {MParams Node : Type}
    (n : MapNode MParams Nat Node) : Dafny.DescMap.ofMap n.knode = n.kmap :=
  Dafny.DescMap.ofMap_toMap _

theorem MapNode.ext_iff_knode {MParams Node : Type}
    {n₁ n₂ : MapNode MParams Nat Node} :
    n₁ = n₂ ↔ n₁.params = n₂.params ∧ n₁.knode = n₂.knode := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    cases n₁; cases n₂
    simp only [knode_mk, Dafny.DescMap.toMap_inj] at h1 h2
    subst h1 h2; rfl

abbrev ProgramT (MParams Node Env Msg Ctx LazySig Key : Type) :=
  ProgramCodec.ProgramT MParams
  (MapNode MParams Key Node)
  Env
  (Key × Msg)
  (MapContext Key Ctx)
  LazySig

def encoderAt {Key Msg : Type} (enc : Key × Msg → Runtime.Message) (key : Key)
    (msg : Msg) : Runtime.Message :=
  enc (key, msg)

def decoderAt {Key Msg : Type} [DecidableEq Key]
    (dec : Runtime.Message → Option (Key × Msg))
    (key : Key) (msg : Runtime.Message) : Option Msg :=
  match dec msg with
  | some kmsg => if kmsg.1 = key then some kmsg.2 else none
  | none => none

def codecAt {Key Msg : Type} [DecidableEq Key] (codec : Codec.Bytes (Key × Msg))
    (key : Key) : Codec.Bytes Msg :=
  { enc := encoderAt codec.enc key, dec := decoderAt codec.dec key }

def init {MParams Node Key : Type} :
    Runtime.Initializer MParams (MapNode MParams Key Node) :=
  fun (params : MParams) => { params := params, kmap := Dafny.DescMap.empty }

def empty {MParams Node Key : Type} [DecidableEq MParams] [DecidableEq Node]
    [DecidableEq Key] (params : MParams) (nodes : MapNode MParams Key Node) :
    Bool :=
  nodes == { params := params, kmap := Dafny.DescMap.empty }

def eventFor {Key Msg : Type} [DecidableEq Key] (key : Key)
    (dec : Runtime.Message → Option (Key × Msg)) (evt : Event) : Event :=
  match evt with
  | .timeout time => .timeout time
  | .message msg sigs =>
    let kmsg := dec msg
    match kmsg with
    | some km => if km.1 = key then .message msg sigs else .interrupt
    | none => .interrupt
  | .interrupt => .interrupt

def handleKey {MParams Params Node Env Ctx LazySig Key Msg : Type}
    [DecidableEq Key]
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (mparams : MParams) (pgen : Key → MParams → Params)
    (sys : Runtime.Procedures Env LazySig) (kctx : Key → Ctx)
    (evt : Event) (nodes0 : Dafny.Map Key Node)
    (nodes : Dafny.Map Key Node) (env : Env) (codec : Codec.Bytes (Key × Msg))
    (iter : List Key) : Dafny.Map Key Node × Env :=
  if h : iter.length = 0 then
    (nodes, env)
  else
    let key := iter[0]'(by omega)
    let codeck := codecAt codec key
    let eprog := ProgramCodec.program prog codeck
    let node :=
        if hk :
        key ∈ nodes then nodes.get key hk else eprog.init (pgen key mparams)
    let input : Runtime.Input Env Ctx LazySig :=
      { sys := sys, env := env, ctx := kctx key, evt :=
          eventFor key codec.dec evt }
    let (node', env') := eprog.handle node input
    let nodes' := if prog.empty (pgen key mparams) node' then nodes.erase key
      else nodes.insert key node'
    handleKey prog mparams pgen sys kctx evt nodes0 nodes' env'
        codec (iter.drop 1)
termination_by iter.length
decreasing_by simp; omega

def handleKeyImpl {MParams Params Node Env Ctx LazySig Key Msg : Type}
    [DecidableEq Key]
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (mparams : MParams) (pgen : Key → MParams → Params)
    (sys : Runtime.Procedures Env LazySig) (kctx : Key → Ctx)
    (evt : Event) (nodes0 : Dafny.Map Key Node)
    (nodes : Dafny.Map Key Node) (env : Env) (codec : Codec.Bytes (Key × Msg)) :
    List Key → Dafny.Map Key Node × Env
  | [] => (nodes, env)
  | key :: rest =>
    let codeck := codecAt codec key
    let eprog := ProgramCodec.program prog codeck
    let node :=
        if hk :
        key ∈ nodes then nodes.get key hk else eprog.init (pgen key mparams)
    let input : Runtime.Input Env Ctx LazySig :=
      { sys := sys, env := env, ctx := kctx key, evt :=
          eventFor key codec.dec evt }
    let (node', env') := eprog.handle node input
    let nodes' := if prog.empty (pgen key mparams) node' then nodes.erase key
      else nodes.insert key node'
    handleKeyImpl prog mparams pgen sys kctx evt nodes0 nodes' env' codec rest

@[csimp] theorem handleKey_eq_impl : @handleKey = @handleKeyImpl := by
  funext MParams Params Node Env Ctx LazySig Key Msg _ prog mparams pgen sys
    kctx evt nodes0 nodes env codec iter
  induction iter generalizing nodes env with
  | nil => rw [handleKey]; simp [handleKeyImpl]
  | cons key rest ih =>
    rw [handleKey]
    simp only [List.length_cons, Nat.add_one_ne_zero, dite_false,
      List.getElem_cons_zero, List.drop_one, List.tail_cons, handleKeyImpl]
    exact ih _ _

def setOf_ {T : Type} [DecidableEq T] (xs : List T) : Finset T :=
  Dafny.Seq.set_ xs

def iterFromKeySet {Key : Type} [DecidableEq Key] (choice : Finset Key → Key)
    (keys : Finset Key) : List Key :=
  if keys = ∅ then
    []
  else
    let pick := choice keys
    if _h : pick ∈ keys then
      iterFromKeySet choice (keys \ {pick}) ++ [pick]
    else
      []
termination_by keys.card
decreasing_by
  exact Finset.card_lt_card (Finset.sdiff_ssubset (by simpa using _h) (by simp))

def handleIter {Key Msg Node : Type} [DecidableEq Key]
    (choice : Finset Key → Key) (dec : Runtime.Message → Option (Key × Msg))
    (iter0 : List Key) (nodes : Dafny.Map Key Node) (evt : Event) : List Key :=
  let iter := if iter0.length = (setOf_ iter0).card then iter0 else []
  match evt with
  | .message msg _ =>
    match dec msg with
    | some kmsg => if kmsg.1 ∉ iter then [kmsg.1] ++ iter else iter
    | none => iter
  | .timeout _ =>
    if setOf_ iter ≠ nodes.keys then iterFromKeySet choice nodes.keys else iter
  | .interrupt => iter

noncomputable def handleHelper {MParams Params Node Env Ctx LazySig Key Msg : Type}
    [DecidableEq Key] (choice : Finset Key → Key)
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (pgen : Key → MParams → Params) (codec : Codec.Bytes (Key × Msg))
    (nodes : MapNode MParams Key Node)
    (input : Runtime.Input Env (MapContext Key Ctx) LazySig) :
    MapNode MParams Key Node × Env :=
  let iter := handleIter choice codec.dec input.ctx.iter nodes.knode input.evt
  let nodes' := handleKey prog nodes.params pgen input.sys input.ctx.kctx
    input.evt nodes.knode nodes.knode input.env codec iter
  ({ params := nodes.params, kmap := Dafny.DescMap.ofMap nodes'.1 }, nodes'.2)

noncomputable def handle {MParams Params Node Env Ctx LazySig Key Msg : Type}
    [DecidableEq Key] (choice : Finset Key → Key)
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (pgen : Key → MParams → Params) (codec : Codec.Bytes (Key × Msg)) :
    Runtime.Handler (MapNode MParams Key Node) Env
      (MapContext Key Ctx) LazySig :=
  fun (nodes : MapNode MParams Key Node)
      (input : Runtime.Input Env (MapContext Key Ctx) LazySig) =>
    handleHelper choice prog pgen codec nodes input

noncomputable def compile {MParams Params Node Env Msg Ctx LazySig Key : Type}
    [DecidableEq MParams] [DecidableEq Node] [DecidableEq Key]
    (choice : Finset Key → Key)
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (pgen : Key → MParams → Params) :
    ProgramT MParams Node Env Msg Ctx LazySig Key :=
  { init := JoinProgram.init, empty := JoinProgram.empty, handle :=
      JoinProgram.handle choice prog pgen }

end JoinProgram
