import Framework.Runtime
import Framework.Link.Params

open Runtime (NodeID)

namespace LatchAPI

structure Parameters where
  user : NodeID
  id : NodeID
  deriving DecidableEq, Repr, Inhabited

def implParamsOk (params : List (Option Parameters)) : Prop :=
  ∀ (i : Nat) (p : Parameters), HonestNode params i p → p.id = i

structure Context where
  write : Unit → Option Bool
  deriving Nonempty

structure Query where
  owner : Unit → Bool
  busy : Unit → Bool

end LatchAPI
