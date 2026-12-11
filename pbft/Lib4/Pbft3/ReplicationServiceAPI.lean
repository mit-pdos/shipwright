import Framework.NodeRuntime
import Lib4.Pbft3.ProtocolDefinitions

open Runtime (NodeID PublicKey)
open ProtocolDefinitions (Counter)

namespace ReplicationServiceAPI

structure Request (Operation : Type) where
  src : PublicKey
  op : Operation
  cnt : Counter
  deriving DecidableEq, Repr, Inhabited

abbrev Update (Machine Operation Result : Type) :=
  Runtime.Members → Machine → Request Operation → Machine × Result

structure ServiceType where
  Machine : Type
  Operation : Type
  Result : Type

structure Service extends ServiceType where
  update : Update Machine Operation Result

structure App extends Service where
  opcodec : Codec.Bytes Operation
  mcodec : Codec.Bytes Machine
  rcodec : Codec.Bytes Result
  updateAt : Runtime.Members → Machine → Nat → Request Operation →
      Machine × Result := fun dir m _ req => update dir m req
  updateAt_eq : ∀ dir m i req, updateAt dir m i req = update dir m req := by
    intros; rfl

@[ext]
structure PublicParameters (Machine : Type) where
  init : Machine
  deriving DecidableEq, Repr, Inhabited

structure Parameters (PrivParams : Type) (Machine : Type) extends
    PublicParameters Machine where
  priv : PrivParams
  dir : Runtime.Directory.Indexed
  id : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev Parameters.size {PrivParams : Type} {Machine : Type}
    (p : Parameters PrivParams Machine) : NodeID :=
  p.dir.size

structure Context (Operation : Type) where
  issue : Unit → Option Operation

instance {Operation : Type} : Nonempty (Context Operation) :=
  ⟨{ issue := fun _ => none }⟩

structure Query (Operation Result : Type) where
  unused : Unit → Counter
  notifications : Unit →
      List Result

structure Logged (T : ReplicationServiceAPI.ServiceType) where
  mach : T.Machine
  done : List (List T.Result)

end ReplicationServiceAPI
