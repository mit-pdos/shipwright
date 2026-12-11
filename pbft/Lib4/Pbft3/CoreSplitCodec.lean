import Lib4.Pbft3.CoreImplementation
import Lib4.Pbft3.CoreReqAPI
import Lib4.Pbft3.LogManagerAPI
import Lib4.Pbft3.ReplicatedLogServiceAPI
import Framework.Pbftaux.Spec.AbstractProtocol2Sum

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum ViewProof)

namespace CoreSplitCodec

def reqToOld : CoreReqAPI.Message → CoreAPI.Message
  | .epochCert e c => .epochCert e c
  | .relay p => .relay p

def logManagerToOld : LogManagerAPI.Message → CoreAPI.Message
  | .fetch a n => .fetch a n
  | .decision n e c => .decision n e c
  | .checkpoint v c => .checkpoint v c
  | .rawCheckpoint n s => .rawCheckpoint n s
  | .stable n c => .stable n c

def logManagerOfOld : CoreAPI.Message → Option LogManagerAPI.Message
  | .fetch a n => some (.fetch a n)
  | .decision n e c => some (.decision n e c)
  | .checkpoint v c => some (.checkpoint v c)
  | .rawCheckpoint n s => some (.rawCheckpoint n s)
  | .stable n c => some (.stable n c)
  | _ => none

def reqOfOld : CoreAPI.Message → Option CoreReqAPI.Message
  | .epochCert e c => some (.epochCert e c)
  | .relay p => some (.relay p)
  | _ => none

end CoreSplitCodec
