import Framework.Server.Procs
import Framework.Runtime
import Framework.NodeRuntime

namespace Server

inductive Event where
  | interrupt
  | timeout (time : Nat)
  | message (msg : ByteArray) (sigs : List ByteArray)

structure Transmission where
  dest : Runtime.Address
  msg : ByteArray
  sigs : List (Procs.Pending ByteArray)

structure Procedures where
  sign : ByteArray → Procs.Pending ByteArray
  verify : Runtime.PublicKey → ByteArray → ByteArray → Runtime.Future
  hash : ByteArray → ByteArray
  clock : Unit → Nat

structure Protocol (Cfg In Obs : Type) : Type 1 where
  Node : Type
  Params : Type
  makeParameters : Cfg → Runtime.PublicKey → Option Params
  init : Params → Node
  handle : Node → Procedures → Option In → Event →
      Node × List Transmission × Obs
  showParams : Params → String := fun _ => "<params>"

structure Profile (Node : Type) where
  partNames : List String := []
  classify : ByteArray → String := fun _ => "message"
  parts : Node → BaseIO (List Prof.Footprint) := fun _ => pure []
  watch : Node → List (String × Nat) := fun _ => []

structure Driver (Obs : Type) : Type 1 where
  State : Type
  init : State
  observe : State → (issued : Bool) → Obs → IO (Option State)
  progress : State → Nat := fun _ => 0

def Driver.firstWhere {Obs : Type} (done : Obs → Bool) (output : Queue Obs) :
    Driver Obs where
  State := Bool
  init := false
  observe := fun reported _ o => do
    if !reported && done o then
      unless ← output.push o do return none
      return some true
    return some reported

end Server
