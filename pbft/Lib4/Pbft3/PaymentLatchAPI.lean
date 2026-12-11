import Framework.Rank
import Framework.Runtime

open Runtime (NodeID)

namespace PaymentLatchAPI

structure Parameters where
  user : NodeID
  id : NodeID
  deriving DecidableEq, Repr, Inhabited

structure Context where
  write : Unit → Option Bool
  deriving Nonempty

structure Query where
  owner : Unit → Bool
  busy : Unit → Bool

end PaymentLatchAPI
