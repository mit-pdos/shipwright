import Framework.NodeRuntime
import Framework.Link.Params
import Framework.Quorum

open Runtime (NodeID)

namespace PBAPI

structure Parameters where
  sender : NodeID
  dir : Runtime.Directory.Indexed
  id : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev Parameters.size (p : Parameters) : NodeID :=
  p.dir.size

def faults (size : Nat) : Nat :=
  (size - 1) / 3

def quorum (size : Nat) : Nat :=
  size - faults size

def HonestQuorum (params : List (Option Parameters)) : Prop :=
  Quorum.supermajority params.length
    (Partition.count (params.map Option.isSome)) = true

def implParamsOk (params : List (Option Parameters)) : Prop :=
  ProofBuilder.Params.Identities Parameters.size Parameters.id params ∧
    HonestQuorum params

def implParamsOkAt (dir : Runtime.Directory)
    (params : List (Option Parameters)) : Prop :=
  implParamsOk params ∧
    ProofBuilder.Params.DirectoryAt Parameters.dir dir params

theorem quorum_le_of_supermajority (n h : Nat) (hn : h ≤ n)
    (hs : Quorum.supermajority n h = true) :
    quorum n ≤ h ∧ n + (n - h) < 2 * quorum n := by
  simp only [Quorum.supermajority, decide_eq_true_eq] at hs
  unfold quorum faults
  omega

structure Context where
  propose : Unit → Option (ByteArray × ByteArray)
  ev : ByteArray → ByteArray → Bool
  deriving Nonempty

structure Input where
  propose : Unit → Option (ByteArray × ByteArray)
  deriving Nonempty

structure Query where
  echoed : Unit → Option (ByteArray × ByteArray)
  cert : Unit → Option (ByteArray × ByteArray × ByteArray)
  verifyCert : ByteArray → ByteArray → ByteArray → Bool

end PBAPI
