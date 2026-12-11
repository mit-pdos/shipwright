import Lib4.Pbft3.ReplicatedLogServiceAPI
import Lib4.Pbft3.ExecutorAPI
import Lib4.Pbft3.JoinToExample

open Runtime (NodeID Event)
open ProtocolDefinitions (ViewValue)

namespace ReplicaAPI

abbrev Parameters (PrivParams Machine : Type) :=
  ReplicatedLogServiceAPI.Parameters PrivParams × ExecutorAPI.Parameters Machine

structure Context where
  incoming : Unit → Option CoreAPI.Candidate
  readRequest : ProtocolDefinitions.ViewProof → Option CoreAPI.Candidate
  checkRequest : ReplicatedLogServiceAPI.CheckQ
  deriving Nonempty

structure Query where
  results : ReplicatedLogServiceAPI.CheckQ →
    List (ExecutorAPI.Key × Runtime.Message)
  epoch : Unit → Nat

abbrev MessageL (LM : Type) :=
  JoinToExample.U2 LM ExecutorAPI.Message

abbrev Message (M : Type) := MessageL (ReplicatedLogServiceAPI.Message3 M)

def logMessage {LM : Type} (codec : Codec.Bytes (MessageL LM))
    (evt : Event) : Bool :=
  match evt with
  | .message msg _ =>
    let u := codec.dec msg
    match u with
    | some (.view _) => true
    | _ => false
  | _ => false

def AppliesCV {T : ReplicationServiceAPI.ServiceType}
    (opcodec : Codec.Bytes T.Operation) (size : Nat)
    (l : ReplicationServiceAPI.Logged T)
    (cv : ClientValueCodec.ClientValue) : Prop :=
  cv.src < size ∧
  cv.src < l.done.length ∧
  cv.cnt = (l.done[cv.src]!).length ∧
  (opcodec.dec cv.pay).isSome = true

open Classical in
noncomputable def applyCV (A : ReplicationServiceAPI.App)
    (dir : Runtime.Members) (size : Nat)
    (l : ReplicationServiceAPI.Logged A.toServiceType)
    (cv : ClientValueCodec.ClientValue) :
    ReplicationServiceAPI.Logged A.toServiceType :=
  if h : AppliesCV A.opcodec size l cv then
    let req : ReplicationServiceAPI.Request A.Operation :=
      { src := ExecutorAPI.keyAt dir cv.src,
          op := (A.opcodec.dec cv.pay).get (h.2.2.2), cnt := cv.cnt }
    let (mach, res) := A.update dir l.mach req
    { mach := mach, done := l.done.set cv.src (l.done[cv.src]! ++ [res]) }
  else
    l

def initLogged {T : ReplicationServiceAPI.ServiceType} (size : Nat)
    (init : T.Machine) : ReplicationServiceAPI.Logged T :=
  let empty : List T.Result := []
  { mach := init, done := Dafny.Seq.gen size (fun _ => empty) }

end ReplicaAPI
