import Framework.Std.Program.JoinProgram2Sum

namespace JoinToExample

export JoinProgram2Sum (U2 X2 X2.mk X2.first X2.second fromX2 toX2 context)

end JoinToExample

namespace JoinProgram2Sum.U2

@[match_pattern, reducible] def view {M1 M2 : Type} (v : M1) : U2 M1 M2 :=
    .first v

@[match_pattern, reducible] def client {M1 M2 : Type} (c : M2) : U2 M1 M2 :=
    .second c

end JoinProgram2Sum.U2
