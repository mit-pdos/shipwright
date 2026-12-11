import Lib4H.HotStuffLogService.Defs

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace Task

variable {Private Nonce : Type}

theorem fair_of_not_enabled (wf : Runtime.Message → Bool)
    (pcall : AbstractReplicatedLogService.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (st : AbstractReplicatedLogService.State Private)
    (tr : AbstractReplicatedLogService.Transition Private Nonce)
    (h src : NodeID)
    (hn : ¬ AbstractReplicatedLogService.AdvanceEnabled wf st h src) :
    AbstractReplicatedLogService.Fair wf pcall crypto (.advanceF h src) st tr :=
  fun _ _ hen => absurd hen hn

theorem fair_of_not_stable (wf : Runtime.Message → Bool)
    (pcall : AbstractReplicatedLogService.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (st : AbstractReplicatedLogService.State Private)
    (tr : AbstractReplicatedLogService.Transition Private Nonce)
    (task : AbstractReplicatedLogService.Task) (hs : st.stable = false) :
    AbstractReplicatedLogService.Fair wf pcall crypto task st tr := by
  cases task with
  | advanceF h src =>
    refine fair_of_not_enabled wf pcall crypto st tr h src ?_
    intro hen
    rw [hen.2.2.2] at hs
    cases hs

def frontierOf {P1 P2 : Type} (st : State P1 P2) (h src : NodeID) :
    ProtocolDefinitions.Counter :=
  match st.nodes[h]? with
  | some (some node) => ExecutionLedger.expected node.second.ledger src
  | _ => 0

def aComp {P1 P2 : Type} (st : State P1 P2) (h src : NodeID)
    (cnt : ProtocolDefinitions.Counter) : Nat :=
  match st.nodes[h]? with
  | some (some node) =>
    cnt + 1 - ExecutionLedger.expected node.second.ledger src
  | _ => 0

end Task

end HotStuffLogServiceRestriction
