import Async.Network
import Async.Progop.ProgramQuery

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature)

namespace Async.AbstractNetwork

structure State (Node Abstraction : Type) where
  base : Network.State Node
  abs : Abstraction

structure Transition (Ctx Nonce Abstraction : Type) where
  base : Network.Transition Ctx Nonce
  abs : Abstraction

def Init {Node Abstraction Message : Type} (codec : Codec.Bytes Message)
    (binit : Network.State Node → Prop) (init : Abstraction → Prop)
    (qok : Codec.Bytes Message → Network.State Node → Abstraction → Prop)
    (st : State Node Abstraction) : Prop :=
  binit st.base ∧ init st.abs ∧ qok codec st.base st.abs

noncomputable def nextHelper {Node Ctx Nonce AS AT : Type}
    (crypto : Cryptosystem Nonce) (addr : Network.Addresses crypto.members)
    (handle : Network.Handler Node Ctx Nonce) (ast : AS) (st : State Node AS)
    (tr : Transition Ctx Nonce AT) : State Node AS :=
  { base := Network.next crypto addr handle st.base tr.base,
    abs := ast }

open Classical in
noncomputable def next {Node Message Ctx Nonce AS AT : Type}
    (crypto : Cryptosystem Nonce) (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes Message)
    (handle : Codec.Bytes Message → Network.Handler Node Ctx Nonce)
    (next : AS → Transition Ctx Nonce AT → AS)
    (qok : Codec.Bytes Message → Network.State Node → AS → Prop)
    (st : State Node AS) (tr : Transition Ctx Nonce AT) : State Node AS :=
  let ast' := next st.abs tr
  let st' := nextHelper crypto addr (handle codec) ast' st tr
  if qok codec st'.base st'.abs then
    st'
  else
    st

def Fair {Node Ctx Nonce AS AT AF : Type}
    (fair : AF → AS → Transition Ctx Nonce AT → Prop) (task : AF)
    (st : State Node AS) (tr : Transition Ctx Nonce AT) : Prop :=
  fair task st.abs tr

abbrev Interface (Node Message Res : Type) :=
  ProgramQuery.Interface Node Message LazySignature Res

noncomputable def InterfaceOkAt {Node Message Nonce Res AS : Type}
    (qy : Interface Node Message Res) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (qprop : AS → NodeID → Event → Res → Prop)
    (id : NodeID) (evt : Event) (st : Network.State Node) (ast : AS) : Prop :=
  let honest := Network.honestNodes st.nodes
  let sys := Network.procedures crypto honest st.sched.signed st.sched.shared
  let csys : ProgramQuery.Cryptography LazySignature :=
    { sign := sys.sign, verify := sys.verify, hash := sys.hash,
      threshold := sys.threshold }
  let input : ProgramQuery.Input LazySignature := { sys := csys, evt := evt }
  ∀ h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true,
    qprop ast id evt (qy codec (st.nodes[id]!.get h.2) input)

def InterfaceOk {Node Message Nonce Res AS : Type}
    (qy : Interface Node Message Res) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (qprop : AS → NodeID → Event → Res → Prop)
    (st : Network.State Node) (ast : AS) : Prop :=
  ∀ (id : NodeID) evt, InterfaceOkAt qy crypto codec qprop id evt st ast

structure Internal (Node Message Ctx Nonce : Type) where
  Binit : Network.State Node → Prop
  handle : Codec.Bytes Message → Network.Handler Node Ctx Nonce

noncomputable def spec {Node Message Ctx Nonce AS AT AF : Type}
    (crypto : Cryptosystem Nonce) (addr : Network.Addresses crypto.members)
    (spec : Codec.Bytes Message → SimpleSpec.T AS (Transition Ctx Nonce AT) AF)
    (xinvar : Codec.Bytes Message → Network.State Node → AS → Prop)
    (inner : Internal Node Message Ctx Nonce) (codec : Codec.Bytes Message) :
    SimpleSpec.T (State Node AS) (Transition Ctx Nonce AT) AF :=
  { Init := Init codec inner.Binit (spec codec).Init xinvar,
    next := Async.AbstractNetwork.next crypto addr codec inner.handle
      (spec codec).next xinvar,
    Fair := Fair (spec codec).Fair }

end Async.AbstractNetwork
