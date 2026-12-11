import Framework.NodeRuntime
import Framework.Link.Params
import ABC.Common

open Runtime (NodeID)

namespace ABCAPI

structure Parameters where
  leader : NodeID
  dir : Runtime.Directory.Indexed
  id : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev Parameters.size (p : Parameters) : NodeID :=
  p.dir.size

def implParamsOk (params : List (Option Parameters)) : Prop :=
  ProofBuilder.Params.Identities Parameters.size Parameters.id params ∧
    ProofBuilder.Params.Agree Parameters.leader params

def implParamsOkAt (dir : Runtime.Directory)
    (params : List (Option Parameters)) : Prop :=
  implParamsOk params ∧
    ProofBuilder.Params.DirectoryAt Parameters.dir dir params

structure Context where
  propose : Unit → Option ByteArray
  deriving Nonempty

structure Query where
  decided : Unit → Option ByteArray
  detected : Unit → Option (List (NodeID × ByteArray))
  checkCulprit : NodeID → ByteArray → Bool

end ABCAPI
