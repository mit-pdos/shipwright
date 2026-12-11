import Framework.Std.Program.JoinProgram2Sum
import Async.Progop.ProgramQuery

open JoinProgram2Sum (X2 fromX2)

namespace Async.JoinProgram2Sum

def context {N M C1 C2 L : Type} (_codec : Codec.Bytes M) (_node : N)
    (arg : ProgramQuery.Argument (X2 C1 C2) L) : C1 × C2 :=
  fromX2 arg.ctx

end Async.JoinProgram2Sum
