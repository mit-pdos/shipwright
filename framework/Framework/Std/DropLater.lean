import Framework.NoPanic

universe u v

@[extern "livebft_drop_later"]
def dropLater {α : Type u} {β : Type v} (x : α) (y : β) : β := y

@[simp] theorem dropLater_eq {α : Type u} {β : Type v} (x : α) (y : β) :
    dropLater x y = y := rfl

@[extern "livebft_drain_garbage"]
opaque drainGarbage (budget : USize) : BaseIO USize

@[extern "livebft_pending_garbage"]
opaque pendingGarbage : BaseIO USize
