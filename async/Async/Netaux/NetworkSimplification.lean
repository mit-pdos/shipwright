import Async.Netaux.SimpleNetwork
import Framework.Netaux.NetworkSimplification

open Async.Network (Cryptosystem)

namespace Async.NetworkSimplification

export _root_.NetworkSimplification (interpretTransition zero)

abbrev RefinementT (Node Context Nonce : Type) := SimpleInductive.Refinement
  (Network.State Node)
  (Network.Transition Context Nonce)
  Network.Task
  (Network.State Node)
  (Network.Transition Context Nonce)
  Network.Task
  (Nat × Nat × Nat)

noncomputable def measure_ {Node : Type} (atask : Network.Task)
    (st : Network.State Node) : (Nat × Nat × Nat) × Network.Task :=
  ((0, 0, 0), atask)

noncomputable def refinement {Node Context Nonce : Type} :
    RefinementT Node Context Nonce :=
  { Less := Orders.NatNatThen Orders.Nat_,
    st := Function_.identity,
    tr := interpretTransition,
    measure := measure_,
    Invar := Function_.constant True }

def Refines {Parameters Node Context Nonce : Type}
    (prog : Network.Program Parameters Node Context)
    (crypto : Cryptosystem Nonce) (addr : Network.Addresses crypto.members)
    (params : List (Option Parameters)) : Prop :=
  let cspec := Network.spec prog crypto addr params
  let aspec := SimpleNetwork.spec prog crypto addr params
  let ref := refinement (Node := Node) (Context := Context) (Nonce := Nonce)
  SimpleInductive.Refines ref (TerminalSpec.embed cspec) aspec

end Async.NetworkSimplification
