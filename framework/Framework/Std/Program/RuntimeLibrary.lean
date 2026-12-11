import Framework.NodeRuntime

open Runtime (NodeID Signature Future)

namespace RuntimeLibrary

def transmitAll {Env LazySig : Type}
    (transmit : NodeRuntime.Transmitter Env LazySig) (env : Env)
    (msg : Runtime.Message) (sigs : List LazySig) (num : NodeID) : Env :=
  if h : num = 0 then
    env
  else
    let env' := transmit env (num - 1) msg sigs
    transmitAll transmit env' msg sigs (num - 1)
termination_by num
decreasing_by unfold NodeID at *; omega

def transmitTo {Env LazySig : Type}
    (transmit : NodeRuntime.Transmitter Env LazySig) (env : Env)
    (msg : Runtime.Message) (sigs : List LazySig) : List NodeID → Env
  | [] => env
  | id :: ids => transmitTo transmit (transmit env id msg sigs) msg sigs ids

def futureTrue : Future :=
  { force := fun _ => true }

def futureFalse : Future :=
  { force := fun _ => false }

structure FutureOption (T : Type) where
  get : Unit → Option T
  tag : Bool := true
  tag_eq : tag = true := by rfl

@[ext] theorem FutureOption.ext {T : Type} {f g : FutureOption T}
    (h : f.get = g.get) : f = g := by
  cases f with
  | mk ff ft fe =>
    cases g with
    | mk gf gt ge =>
      subst fe ge
      simp only at h
      subst h
      rfl

@[inline] def FutureOption.of {T : Type} (f : Unit → Option T) : FutureOption T :=
  { get := f }

instance {T : Type} : CoeFun (FutureOption T) (fun _ => Unit → Option T) :=
  ⟨FutureOption.get⟩

instance {T : Type} : Inhabited (FutureOption T) := ⟨{ get := fun _ => none }⟩

instance {T : Type} : Coe (Unit → Option T) (FutureOption T) :=
  ⟨fun f => { get := f }⟩

@[simp] theorem FutureOption.get_of {T : Type} (f : Unit → Option T) (u : Unit) :
    (FutureOption.of f).get u = f u := rfl

@[simp] theorem FutureOption.of_get {T : Type} (f : FutureOption T) :
    FutureOption.of f.get = f :=
  FutureOption.ext rfl

theorem FutureOption.get_ite {T : Type} (c : Prop) [Decidable c]
    (f g : FutureOption T) (u : Unit) :
    (if c then f else g).get u = if c then f.get u else g.get u := by
  split <;> rfl

@[noinline] def FutureOption.guard {T : Type} (ok : Future) (v : T) :
    FutureOption T :=
  { get := fun u => if ok.force u then some v else none }

@[simp] theorem FutureOption.get_guard {T : Type} (ok : Future) (v : T)
    (u : Unit) :
    (FutureOption.guard ok v).get u = if ok.force u then some v else none := rfl

def futureNone {T : Type} : FutureOption T :=
  { get := fun _ => none }

def futureSome {T : Type} (val : T) : FutureOption T :=
  { get := fun () => some val }

@[simp] theorem futureNone_get {T : Type} (u : Unit) :
    (futureNone : FutureOption T).get u = none := rfl

@[simp] theorem futureSome_get {T : Type} (val : T) (u : Unit) :
    (futureSome val).get u = some val := rfl

def futureOptionBool {T : Type} (o : FutureOption T) : Future :=
  { force := fun () => (o ()).isSome }

def futureAllTrue (futures : List Future) : Future :=
  if h : futures.length = 0 then
    futureTrue
  else
    { force := fun () =>
      if !(futures[0]'(by omega)) () then
        false
      else
        futureAllTrue (futures.drop 1) () }
termination_by futures.length
decreasing_by simp; omega

def packPair (msg : Runtime.Message) (sig : Signature) : Runtime.Message :=
  StreamCodec.encodeNat msg.size ++ msg ++ sig

def unpackPair (msg : Runtime.Message) : Option (Runtime.Message × Signature) :=
  let (size, left) := StreamCodec.decodeNat msg
  let size' := if size ≤ left.size then size else 0
  if size ≤ left.size then
    some (left.take size', left.drop size')
  else
    none

def unpackPairImpl (msg : Runtime.Message) :
    Option (Runtime.Message × Signature) :=
  let r := StreamCodec.decodeNatAt msg 0
  if r.1 ≤ msg.size - r.2 then
    some (msg.extract r.2 (r.2 + r.1), msg.extract (r.2 + r.1) msg.size)
  else
    none

def packPairImpl (msg : Runtime.Message) (sig : Signature) : Runtime.Message :=
  StreamCodec.pushNat (ByteArray.emptyWithCapacity (msg.size + sig.size + 4))
    msg.size ++ msg ++ sig

@[csimp] theorem packPair_eq_impl : @packPair = @packPairImpl := by
  funext msg sig
  rw [packPair, packPairImpl, StreamCodec.pushNat_eq]
  exact ByteArray.ext_toList (by simp [ByteArray.emptyWithCapacity]; rfl)

@[csimp] theorem unpackPair_eq_impl : @unpackPair = @unpackPairImpl := by
  funext msg
  simp only [unpackPair, unpackPairImpl, StreamCodec.decodeNat_eq_impl,
    StreamCodec.decodeNatImpl, ByteArray.size_drop]
  split
  · rename_i h
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · exact ByteArray.ext_toList (by
        simp [ByteArray.take, ByteArray.drop, Nat.add_comm]; omega)
    · exact ByteArray.ext_toList (by simp [ByteArray.drop, Nat.add_comm]; omega)
  · rfl

end RuntimeLibrary
