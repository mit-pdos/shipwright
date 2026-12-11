import Mathlib.Tactic.SplitIfs

namespace ABCCommon

def faults (size : Nat) : Nat :=
  (size - 1) / 3

def quorum (size : Nat) : Nat :=
  size - faults size

theorem quorum_le (n : Nat) : quorum n ≤ n := by
  unfold quorum
  omega

theorem lt_two_quorum_of_le_faults (n d : Nat) (hn : 0 < n)
    (hd : d ≤ faults n) : n + d < 2 * quorum n := by
  unfold quorum faults at *
  omega

theorem faults_lt_culprits (n : Nat) (hn : 0 < n) :
    faults n < 2 * quorum n - n := by
  unfold quorum faults
  omega

theorem culprits_eq (n : Nat) : 2 * quorum n - n = n - 2 * faults n := by
  unfold quorum faults
  omega

end ABCCommon
