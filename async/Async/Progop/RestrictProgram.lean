import Async.Progop.ProgramQuery
import Async.ProgramCodec

namespace Async.RestrictProgram

@[specialize]
def input {Context Context0 N E M L : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument Context0 L → Context)
    (codec : Codec.Bytes M) (node : N) (input : Runtime.Input E Context0 L) :
    Runtime.Input E Context L :=
  let sys : ProgramQuery.Cryptography L :=
    { sign := input.sys.sign, verify := input.sys.verify,
        hash := input.sys.hash, threshold := input.sys.threshold }
  let arg : ProgramQuery.Argument Context0 L :=
    { sys := sys, ctx := input.ctx, evt := input.evt }
  { sys := input.sys, env := input.env, ctx := fn codec node arg,
      evt := input.evt }

@[specialize]
def handle {Context Context0 N E M L : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument Context0 L → Context)
    (handle : Codec.Bytes M → Runtime.Handler N E Context L)
    (codec : Codec.Bytes M) : Runtime.Handler N E Context0 L :=
  fun (node : N) (input : Runtime.Input E Context0 L) =>
    handle codec node (RestrictProgram.input fn codec node input)

@[specialize]
def program {Context Context0 P N E M L : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument Context0 L → Context)
    (prog : ProgramCodec.ProgramT P N E M Context L) :
    ProgramCodec.ProgramT P N E M Context0 L :=
  { init := prog.init, empty := prog.empty, handle := RestrictProgram.handle
      fn prog.handle }

end Async.RestrictProgram
