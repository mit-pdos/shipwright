import Framework.Codec

namespace SetupProgram

def init {P P' N : Type} (fn : P' → P) (init : P → N) (pp : P') : N :=
  init (fn pp)

def empty {P P' N : Type} (fn : P' → P) (empty : P → N → Bool) (pp : P')
    (node : N) : Bool :=
  empty (fn pp) node

def program {P P' N E M C L : Type} (fn : P' → P)
    (prog : ProgramCodec.ProgramT P N E M C L) :
    ProgramCodec.ProgramT P' N E M C L :=
  { init := SetupProgram.init fn prog.init, empty := SetupProgram.empty fn
      prog.empty, handle := prog.handle }

end SetupProgram
