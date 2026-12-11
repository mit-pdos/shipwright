import Framework.Std.Program.JoinProgram2Sum

namespace JoinToView

export JoinProgram2Sum (U2 X2 X2.mk X2.first X2.second fromX2 toX2 context)

end JoinToView

namespace JoinProgram2Sum.U2

@[match_pattern, reducible] def broadcast {M1 M2 : Type} (eb : M1) : U2 M1 M2 :=
    .first eb

@[match_pattern, reducible] def viewChange {M1 M2 : Type} (vc : M2) :
    U2 M1 M2 := .second vc

end JoinProgram2Sum.U2
