import Framework.Std.Program.JoinProgram3
import Async.Progop.ProgramQuery

open JoinProgram3 (X3 fromX3)

namespace Async.JoinProgram3

def context {N M C1 C2 C3 L : Type} (_codec : Codec.Bytes M) (_node : N)
    (arg : ProgramQuery.Argument (X3 C1 C2 C3) L) : (C1 × C2) × C3 :=
  fromX3 arg.ctx

end Async.JoinProgram3
