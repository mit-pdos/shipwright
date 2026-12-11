import PB.API

open Runtime (NodeID)

namespace LBAPI

structure Parameters where
  sender : NodeID
  dir : Runtime.Directory.Indexed
  id : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev Parameters.size (p : Parameters) : NodeID :=
  p.dir.size

def implParamsOk (params : List (Option Parameters)) : Prop :=
  ProofBuilder.Params.Identities Parameters.size Parameters.id params ∧
    Quorum.supermajority params.length
      (Partition.count (params.map Option.isSome)) = true

def implParamsOkAt (dir : Runtime.Directory)
    (params : List (Option Parameters)) : Prop :=
  implParamsOk params ∧
    ProofBuilder.Params.DirectoryAt Parameters.dir dir params

structure Context where
  propose : Unit → Option ByteArray
  deriving Nonempty

structure Query where
  lock : Unit → Option (ByteArray × ByteArray)
  cert : Unit → Option (ByteArray × ByteArray × ByteArray)

end LBAPI
