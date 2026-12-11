import Framework.Quorum
import Framework.Std.Program.RuntimeLibrary

open Runtime (Signature)
open Classical

namespace SpecLibrary

noncomputable def seqMatch {Value : Type} (vals : List Value) (val : Value) :
    Partition.T :=
  Dafny.Seq.gen vals.length (fun i : Fin vals.length => decide (vals[i] = val))

noncomputable def honestMajorities {Value : Type} (honest : Nat)
    (sends : List (Option Value)) : Partition.T :=
  Dafny.Seq.gen sends.length (fun i : Fin sends.length =>
    sends[i].isSome && Quorum.majority honest
        (Partition.count (seqMatch sends sends[i])))

theorem unpack_pack (msg : Runtime.Message) (sig : Signature) :
    RuntimeLibrary.unpackPair (RuntimeLibrary.packPair msg sig) =
      some (msg, sig) := by
  simp [RuntimeLibrary.unpackPair, RuntimeLibrary.packPair,
      ByteArray.append_assoc]

end SpecLibrary
