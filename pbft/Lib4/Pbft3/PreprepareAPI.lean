import Framework.Std.Program.RuntimeLibrary
import Lib4.Pbft3.ProtocolDefinitions
import Framework.Link.Params

open Runtime (NodeID Future)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)

namespace PreprepareAPI

@[ext]
structure PublicParameters where
  leader0 : NodeID
  view : View
  deriving DecidableEq, Repr, Inhabited

structure Parameters extends PublicParameters where
  dir : Runtime.Directory.Indexed
  id : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev Parameters.size (p : Parameters) : NodeID :=
  p.dir.size

inductive InterruptR where
  | send (val : ViewValue) (pay : ViewProof) (ocert : Option ValueCertificate)
  | noop
  deriving DecidableEq, Repr, Inhabited

abbrev InterruptQ := Unit → InterruptR

def interruptNoop : InterruptR :=
  .noop

abbrev UnsealQ := ViewProof → RuntimeLibrary.FutureOption (ViewValue × Option
        ValueCertificate)

structure Query where
  currentLeader : Unit → NodeID
  nowSendableMessage : UnsealQ → RuntimeLibrary.FutureOption (ViewValue × Option
      ValueCertificate × ViewProof)

structure Context where
  interrupt : InterruptQ
  unseal_ : UnsealQ
  retire : Future
  deriving Nonempty

end PreprepareAPI
