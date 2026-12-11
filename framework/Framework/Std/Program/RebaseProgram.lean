import Framework.Codec

namespace RebaseProgram

def init {P N N' : Type} (fn : N → N') (init : P → N) (pp : P) : N' :=
  fn (init pp)

def handle {N N' E M C L : Type} (fn : N → N') (ifn : N' → N)
    (handle : Codec.Bytes M → Runtime.Handler N E C L) (codec : Codec.Bytes M) :
    Runtime.Handler N' E C L :=
  fun (node : N') (input : Runtime.Input E C L) =>
    let (node', out) := handle codec (ifn node) input
    (fn node', out)

def program {P N N' E M C L : Type} (fn : N → N') (ifn : N' → N)
    (prog : ProgramCodec.ProgramT P N E M C L) :
    ProgramCodec.ProgramT P N' E M C L :=
  { init := RebaseProgram.init fn prog.init, empty := fun (_pp : P)
      (_node : N') => false,
    handle := RebaseProgram.handle fn ifn prog.handle }

end RebaseProgram
