import Async.Network

open Async.Network (Cryptosystem)

namespace Async.SimpleNetwork

def Fair {Node Context Nonce : Type} (task : Network.Task)
    (st : Network.State Node)
    (trans : Network.Transition Context Nonce) : Prop :=
  match task with
  | .messageF mevt =>
    mevt ∈ st.sched.pendingm
    →
    match trans with
    | .local_ dest _ (.message src msg presigs) =>
      dest = mevt.dest ∧
      src = mevt.src ∧
      msg = mevt.msg ∧
      Network.presigsMessages presigs = mevt.sigs
    | _ => False

noncomputable def spec {Parameters Node Context Nonce : Type}
    (prog : Network.Program Parameters Node Context)
    (crypto : Cryptosystem Nonce) (addr : Network.Addresses crypto.members)
    (params : List (Option Parameters)) :
    SimpleSpec.T (Network.State Node) (Network.Transition Context Nonce)
      Network.Task :=
  { Init := Network.Init prog.init params, next := Network.next crypto
      addr prog.handle, Fair := Fair }

end Async.SimpleNetwork
