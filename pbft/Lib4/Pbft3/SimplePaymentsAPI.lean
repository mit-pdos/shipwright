import Lib4.Pbft3.PaymentsAPI

open Runtime (PublicKey)

namespace SimplePaymentsAPI

abbrev Amount := PaymentsAPI.Amount

structure Parameters (PrivParams : Type) where
  pay : PaymentsAPI.Parameters PrivParams
  user : PublicKey
  deriving DecidableEq, Repr, Inhabited

structure Context where
  pay : Unit → Option (PublicKey × PaymentsAPI.Amount)
  deriving Nonempty

structure Query where
  check : Unit → Option Bool

end SimplePaymentsAPI
