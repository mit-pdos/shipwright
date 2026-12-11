import Framework.Netaux.SimpleNetwork
import Framework.Principle.SimpleInductive
import Framework.Quorum
import Framework.Std.Collect

open EnumeratedNetwork (Cryptosystem)

namespace NetworkSimplification

abbrev RefinementT (Node Context Nonce : Type) := SimpleInductive.Refinement
  (EnumeratedNetwork.State Node)
  (EnumeratedNetwork.Transition Context Nonce)
  EnumeratedNetwork.Task
  (EnumeratedNetwork.State Node)
  (EnumeratedNetwork.Transition Context Nonce)
  EnumeratedNetwork.Task
  (Nat × Nat × Nat)

def waitingDelay {Node : Type} (st : EnumeratedNetwork.State Node) : List Bool :=
  Dafny.Seq.gen st.nodes.length (fun i : Fin st.nodes.length =>
    decide (i.val ∈ st.sched.donet ∧
      st.sched.donet.get! i.val + st.sched.delay < st.sched.time))

def waitingInit {Node : Type} (st : EnumeratedNetwork.State Node) : List Bool :=
  Dafny.Seq.gen st.nodes.length
    (fun i : Fin st.nodes.length => decide (i.val ∉ st.sched.donet))

def pendingDelay {Node : Type} (st : EnumeratedNetwork.State Node) :
    Finset EnumeratedNetwork.MessageEvent :=
  st.sched.pendingm.filter (fun evt =>
    evt.dest < st.nodes.length ∧ evt.created + st.sched.delay < st.sched.time)

noncomputable def measure_ {Node : Type} (atask : EnumeratedNetwork.Task)
    (st : EnumeratedNetwork.State Node) : (Nat × Nat × Nat) × EnumeratedNetwork.Task :=
  match atask with
  | .tickF =>
    let pending := pendingDelay st
    let waiting0 := waitingInit st
    let waiting := waitingDelay st
    if pending.card > 0 then
      let evt := (Set_.pick pending).get!
      ((3, pending.card, 0), EnumeratedNetwork.Task.messageF evt)
    else if Partition.count waiting0 > 0 then
      let dest := SeqUtil.find waiting0
      ((2, Partition.count waiting0, 0), EnumeratedNetwork.Task.timeoutF dest)
    else if Partition.count waiting > 0 then
      let dest := SeqUtil.find waiting
      let check :=
          dest ∈ st.sched.donet ∧ st.sched.donet.get! dest < st.sched.time
      let left := if check then st.sched.time - st.sched.donet.get! dest else 0
      ((1, Partition.count waiting, left), EnumeratedNetwork.Task.timeoutF dest)
    else
      ((0, 0, 0), atask)
  | _ => ((0, 0, 0), atask)

def interpretTransition {State Transition : Type} (st : State)
    (tr : Transition) : Transition :=
  tr

noncomputable def refinement {Node Context Nonce : Type} :
    RefinementT Node Context Nonce :=
  { Less := Orders.NatNatThen Orders.Nat_,
    st := Function_.identity,
    tr := interpretTransition,
    measure := measure_,
    Invar := Function_.constant True }

def Refines {Parameters Node Context Nonce : Type}
    (prog : EnumeratedNetwork.Program Parameters Node Context)
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (params : List (Option Parameters)) : Prop :=
  let cspec := EnumeratedNetwork.spec prog crypto addr params
  let aspec := SimpleNetwork.spec prog crypto addr params
  let ref := refinement (Node := Node) (Context := Context) (Nonce := Nonce)
  SimpleInductive.Refines ref (TerminalSpec.embed cspec) aspec

noncomputable def zero {T : Type} [Nonempty T] : T :=
  have h : ∃ _ob : T, True := ⟨Classical.ofNonempty, trivial⟩
  Classical.choose h

end NetworkSimplification
