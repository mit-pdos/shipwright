import Framework.Codec
import Async.Runtime

namespace Async.ProgramCodec

structure ProgramT (PP N E M C L : Type) where
  init : Runtime.Initializer PP N
  empty : PP → N → Bool
  handle : Codec.Bytes M → Runtime.Handler N E C L

def program {PP N E M C L : Type} (prog : ProgramT PP N E M C L)
    (codec : Codec.Bytes M) : Runtime.Program PP N E C L :=
  { init := prog.init, handle := prog.handle codec }

end Async.ProgramCodec
