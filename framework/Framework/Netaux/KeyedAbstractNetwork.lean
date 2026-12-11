import Framework.Network
import Framework.Netaux.AbstractNetwork

open Runtime (NodeID PublicKey Event)
open Network (Cryptosystem LazySignature)

namespace KeyedAbstractNetwork

structure State (Node Abstraction : Type) where
  base : Network.State Node
  abs : Abstraction

structure Transition (Ctx Nonce Abstraction : Type) where
  base : Network.Transition Ctx Nonce
  abs : Abstraction

def Transition.ranked {Ctx Nonce Abstraction : Type} (dir : Runtime.Directory)
    (tr : Transition Ctx Nonce Abstraction) :
    AbstractNetwork.Transition Ctx Nonce Abstraction :=
  { base := tr.base.ranked dir, abs := tr.abs }

@[simp] theorem Transition.ranked_base {Ctx Nonce Abstraction : Type}
    (dir : Runtime.Directory) (tr : Transition Ctx Nonce Abstraction) :
    (tr.ranked dir).base = tr.base.ranked dir :=
  rfl

@[simp] theorem Transition.ranked_abs {Ctx Nonce Abstraction : Type}
    (dir : Runtime.Directory) (tr : Transition Ctx Nonce Abstraction) :
    (tr.ranked dir).abs = tr.abs :=
  rfl

def Init {Node Abstraction Message : Type} (codec : Codec.Bytes Message)
    (binit : Network.State Node → Prop) (init : Abstraction → Prop)
    (qok : Codec.Bytes Message → Network.State Node → Abstraction → Prop)
    (st : State Node Abstraction) : Prop :=
  binit st.base ∧ init st.abs ∧ qok codec st.base st.abs

noncomputable def nextHelper {Node Ctx Nonce AS AT : Type}
    (crypto : Cryptosystem Nonce)
    (handle : Network.Handler Node Ctx Nonce) (ast : AS)
    (st : State Node AS) (tr : Transition Ctx Nonce AT) : State Node AS :=
  { base := Network.next crypto handle st.base tr.base,
    abs := ast }

open Classical in
noncomputable def next {Node Message Ctx Nonce AS AT : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (handle : Codec.Bytes Message → Network.Handler Node Ctx Nonce)
    (next : AS → AbstractNetwork.Transition Ctx Nonce AT → AS)
    (qok : Codec.Bytes Message → Network.State Node → AS → Prop)
    (st : State Node AS) (tr : Transition Ctx Nonce AT) : State Node AS :=
  let ast' := next st.abs (tr.ranked crypto.directory)
  let st' := nextHelper crypto (handle codec) ast' st tr
  if qok codec st'.base st'.abs then
    st'
  else
    st

def Fair {Node Ctx Nonce AS AT AF : Type} (crypto : Cryptosystem Nonce)
    (fair : AF → AS → AbstractNetwork.Transition Ctx Nonce AT → Prop)
    (task : AF) (st : State Node AS) (tr : Transition Ctx Nonce AT) : Prop :=
  fair task st.abs (tr.ranked crypto.directory)

abbrev Interface (Node Message Res : Type) :=
  ProgramQuery.Interface Node Message LazySignature Res

noncomputable def InterfaceOkAt {Node Message Nonce Res AS : Type}
    (qy : Interface Node Message Res) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (qprop : AS → NodeID → Event → Res → Prop)
    (k : PublicKey) (evt : Event) (st : Network.State Node) (ast : AS) :
    Prop :=
  let honest := Network.honestNodes st.nodes
  let time := if k ∈ st.sched.donet then st.sched.donet.get! k else 0
  let sys := Network.procedures crypto honest st.sched.signed time
  let csys : ProgramQuery.Cryptography LazySignature :=
    { sign := sys.sign, verify := sys.verify, hash := sys.hash }
  let input : ProgramQuery.Input LazySignature := { sys := csys, evt := evt }
  ∀ (id : NodeID), crypto.directory.rank? k = some id →
    ∀ h : (st.nodes k).isSome = true,
      qprop ast id evt (qy codec ((st.nodes k).get h) input)

def InterfaceOk {Node Message Nonce Res AS : Type}
    (qy : Interface Node Message Res) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (qprop : AS → NodeID → Event → Res → Prop)
    (st : Network.State Node) (ast : AS) : Prop :=
  ∀ (k : PublicKey) evt, InterfaceOkAt qy crypto codec qprop k evt st ast

structure Internal (Node Message Ctx Nonce : Type) where
  Binit : Network.State Node → Prop
  handle : Codec.Bytes Message → Network.Handler Node Ctx Nonce

noncomputable def spec {Node Message Ctx Nonce AS AT AF : Type}
    (crypto : Cryptosystem Nonce)
    (spec : Codec.Bytes Message →
      SimpleSpec.T AS (AbstractNetwork.Transition Ctx Nonce AT) AF)
    (xinvar : Codec.Bytes Message → Network.State Node → AS → Prop)
    (inner : Internal Node Message Ctx Nonce) (codec : Codec.Bytes Message) :
    SimpleSpec.T (State Node AS) (Transition Ctx Nonce AT) AF :=
  { Init := Init codec inner.Binit (spec codec).Init xinvar,
    next := KeyedAbstractNetwork.next crypto codec inner.handle
      (spec codec).next xinvar,
    Fair := Fair crypto (spec codec).Fair }

end KeyedAbstractNetwork
