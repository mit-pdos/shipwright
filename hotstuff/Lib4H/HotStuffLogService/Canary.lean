import Lib4H.HotStuffLogService.Defs
import Lib4H.Top.Trees

namespace HotStuffLogServiceRestriction.Canary

open HotStuffTopLevel
open HotStuffTopLevel (ViewMessage)

variable (Nonce : Type)

example : (lsJoin Nonce).spec.vx = childSpec (M := ViewMessage)
    (CS := ChainStateImplementation.Message) (P1 := ChainPrivate)
    (P2 := ChainStateRemoveNetwork.Private) (Nonce := Nonce) := rfl

example : (lsJoin Nonce).spec.ParamsOk = ChildParamsOk := rfl

example : (lsJoin Nonce).ContextStep = childContextStep (M := ViewMessage)
    (CS := ChainStateImplementation.Message) (P1 := ChainPrivate)
    (P2 := ChainStateRemoveNetwork.Private) (Nonce := Nonce) := rfl

end HotStuffLogServiceRestriction.Canary
