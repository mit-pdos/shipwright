import Lib4H.HotStuffLogService.Task
import Lib4H.HotStuffLogService.Assemble

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace Measure

variable {P1 P2 : Type}

def nodeAt (st : State P1 P2) (id : NodeID) : Option Node :=
  match st.nodes[id]? with
  | some (some n) => some n
  | _ => none

def expectedAt (st : State P1 P2) (h src : NodeID) : Nat :=
  match nodeAt st h with
  | some n => ExecutionLedger.expected n.second.ledger src
  | none => 0

theorem expectedAt_eq (st : State P1 P2) (h src : NodeID) :
    expectedAt st h src = Task.frontierOf st h src := by
  unfold expectedAt nodeAt Task.frontierOf
  rcases st.nodes[h]? with _ | _ | _ <;> rfl

def nextKey (st : State P1 P2) (h src : NodeID) : RClientsAPI.Key :=
  (src, expectedAt st h src)

def blockKey (value : ViewProof → ProtocolDefinitions.Value)
    (b : HotStuffBlock.Block) : Option RClientsAPI.Key :=
  HotStuffLogServiceImplementation.keyOf (HotStuffBlock.valueOf b value)

def commitHeight (cs : AbstractChainState.Node) : Option Nat :=
  cs.commitQC.bind fun q => (HotStuffBlock.blockOfValue q.2).map (·.height)

def Covered (cs : AbstractChainState.Node) (h : Nat) : Prop :=
  ∃ ch, commitHeight cs = some ch ∧ h ≤ ch

def Holds (n : Node) (key : RClientsAPI.Key) : Prop :=
  key ∈ n.second.held

def chainTask (t : AbstractChain.Task) :
    ProofBuilder.AbstractTask HotStuffLogServiceRestriction.Task :=
  .extraF (.first (.first t))

end Measure

end HotStuffLogServiceRestriction
