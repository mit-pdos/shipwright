import Framework.EnumeratedNetwork
import Framework.Progop.ProgramQuery

open Runtime (NodeID Event)
open EnumeratedNetwork (Cryptosystem LazySignature)

namespace AbstractNetwork

structure State (Node Abstraction : Type) where
  base : EnumeratedNetwork.State Node
  abs : Abstraction

structure Transition (Ctx Nonce Abstraction : Type) where
  base : EnumeratedNetwork.Transition Ctx Nonce
  abs : Abstraction

def Init {Node Abstraction Message : Type} (codec : Codec.Bytes Message)
    (binit : EnumeratedNetwork.State Node → Prop) (init : Abstraction → Prop)
    (qok : Codec.Bytes Message → EnumeratedNetwork.State Node → Abstraction → Prop)
    (st : State Node Abstraction) : Prop :=
  binit st.base ∧ init st.abs ∧ qok codec st.base st.abs

noncomputable def nextHelper {Node Ctx Nonce AS AT : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (handle : EnumeratedNetwork.Handler Node Ctx Nonce) (ast : AS) (st : State Node AS)
    (tr : Transition Ctx Nonce AT) : State Node AS :=
  { base := EnumeratedNetwork.next crypto addr handle st.base tr.base,
    abs := ast }

open Classical in
noncomputable def next {Node Message Ctx Nonce AS AT : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes Message)
    (handle : Codec.Bytes Message → EnumeratedNetwork.Handler Node Ctx Nonce)
    (next : AS → Transition Ctx Nonce AT → AS)
    (qok : Codec.Bytes Message → EnumeratedNetwork.State Node → AS → Prop)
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
    (id : NodeID) (evt : Event) (st : EnumeratedNetwork.State Node) (ast : AS) : Prop :=
  let honest := EnumeratedNetwork.honestNodes st.nodes
  let time := if id ∈ st.sched.donet then st.sched.donet.get! id else 0
  let sys := EnumeratedNetwork.procedures crypto honest st.sched.signed time
  let csys : ProgramQuery.Cryptography LazySignature :=
    { sign := sys.sign, verify := sys.verify, hash := sys.hash }
  let input : ProgramQuery.Input LazySignature := { sys := csys, evt := evt }
  ∀ h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true,
    qprop ast id evt (qy codec (st.nodes[id]!.get h.2) input)

def InterfaceOk {Node Message Nonce Res AS : Type}
    (qy : Interface Node Message Res) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (qprop : AS → NodeID → Event → Res → Prop)
    (st : EnumeratedNetwork.State Node) (ast : AS) : Prop :=
  ∀ (id : NodeID) evt, InterfaceOkAt qy crypto codec qprop id evt st ast

structure Internal (Node Message Ctx Nonce : Type) where
  Binit : EnumeratedNetwork.State Node → Prop
  handle : Codec.Bytes Message → EnumeratedNetwork.Handler Node Ctx Nonce

noncomputable def spec {Node Message Ctx Nonce AS AT AF : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (spec : Codec.Bytes Message → SimpleSpec.T AS (Transition Ctx Nonce AT) AF)
    (xinvar : Codec.Bytes Message → EnumeratedNetwork.State Node → AS → Prop)
    (inner : Internal Node Message Ctx Nonce) (codec : Codec.Bytes Message) :
    SimpleSpec.T (State Node AS) (Transition Ctx Nonce AT) AF :=
  { Init := Init codec inner.Binit (spec codec).Init xinvar,
    next := AbstractNetwork.next crypto addr codec inner.handle
      (spec codec).next xinvar,
    Fair := Fair (spec codec).Fair }

end AbstractNetwork
