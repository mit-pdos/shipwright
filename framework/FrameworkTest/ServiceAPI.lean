import Framework.Rank
import Framework.Runtime

open Runtime (NodeID Time)

namespace ServiceAPI

abbrev Counter := Nat

abbrev SeqNum := Nat

structure Request (Operation : Type) where
  src : NodeID
  op : Operation
  cnt : ServiceAPI.Counter
  deriving DecidableEq, Repr, Inhabited

abbrev Update (Machine Operation Result : Type) :=
  Machine → Request Operation → Machine × Result

structure Parameters (Machine : Type) where
  size : NodeID
  leader : NodeID
  cduration : Time
  vduration : Time
  capacity : ServiceAPI.SeqNum
  allotment : ServiceAPI.SeqNum
  period : ServiceAPI.SeqNum
  window : ServiceAPI.SeqNum
  init : Machine
  id : NodeID
  deriving DecidableEq, Repr, Inhabited

structure Context (Operation : Type) where
  issue : Unit → Option Operation

instance {Operation : Type} : Nonempty (Context Operation) :=
  ⟨{ issue := fun _ => none }⟩

structure Query (Operation Result : Type) where
  unused : Unit →
      ServiceAPI.Counter
  notifications : Unit →
      List Result

end ServiceAPI
