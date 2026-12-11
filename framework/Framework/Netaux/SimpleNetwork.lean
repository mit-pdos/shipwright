import Framework.EnumeratedNetwork

open EnumeratedNetwork (Cryptosystem)

namespace SimpleNetwork

def Fair {Node Context Nonce : Type} (task : EnumeratedNetwork.Task)
    (st : EnumeratedNetwork.State Node)
    (trans : EnumeratedNetwork.Transition Context Nonce) : Prop :=
  match task with
  | .stabilizeF =>
    match trans with
    | .global .stabilize => True
    | _ => False
  | .tickF =>
    (match trans with
     | .global .tick => True
     | _ => False) ∧
    EnumeratedNetwork.TickOk st.sched st.nodes.length
  | .timeoutF tdest =>
    tdest < st.nodes.length ∧
    (tdest ∈ st.sched.donet → st.sched.time > st.sched.donet.get! tdest)
    →
    match trans with
    | .local_ dest _ (.timeout time) =>
      dest = tdest ∧
      time ≤ st.sched.time ∧
      (tdest ∈ st.sched.donet → time > st.sched.donet.get! tdest)
    | _ => False
  | .messageF mevt =>
    mevt ∈ st.sched.pendingm
    →
    match trans with
    | .local_ dest _ (.message created src msg presigs) =>
      dest = mevt.dest ∧
      created = mevt.created ∧
      src = mevt.src ∧
      msg = mevt.msg ∧
      EnumeratedNetwork.presigsMessages presigs = mevt.sigs
    | _ => False

noncomputable def spec {Parameters Node Context Nonce : Type}
    (prog : EnumeratedNetwork.Program Parameters Node Context)
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (params : List (Option Parameters)) :
    SimpleSpec.T (EnumeratedNetwork.State Node) (EnumeratedNetwork.Transition Context Nonce)
      EnumeratedNetwork.Task :=
  { Init := EnumeratedNetwork.Init prog.init params, next := EnumeratedNetwork.next crypto
      addr prog.handle, Fair := Fair }

end SimpleNetwork
