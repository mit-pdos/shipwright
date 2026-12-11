import Framework.NodeRuntime
import Framework.Route

namespace Runtime.Input

open Runtime.Directory (Indexed)

@[simp] theorem atNodes_evt {E C L : Type} (d : Indexed) (rt : Runtime.Input E C L) :
    (rt.atNodes d).evt = rt.evt := rfl

@[simp] theorem atNodes_env {E C L : Type} (d : Indexed) (rt : Runtime.Input E C L) :
    (rt.atNodes d).env = rt.env := rfl

@[simp] theorem atNodes_ctx {E C L : Type} (d : Indexed) (rt : Runtime.Input E C L) :
    (rt.atNodes d).ctx = rt.ctx := rfl

@[simp] theorem atNodes_sys {E C L : Type} (d : Indexed) (rt : Runtime.Input E C L) :
    (rt.atNodes d).sys = rt.sys.atNodes d := rfl

end Runtime.Input
