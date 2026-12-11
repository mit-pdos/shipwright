import Framework.Dafny.Seq

namespace Byte

abbrev T := UInt8

end Byte

namespace Seq

abbrev set_ {α : Type} [DecidableEq α] (xs : List α) : Finset α :=
    Dafny.Seq.set_ xs

end Seq
