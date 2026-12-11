import Lib4.Pbft3.RSMMain
import Framework.Server.Bridge
import Framework.Server.Prof
import Framework.Server.Protocol

namespace Server.Report

open Server.Bridge

def showParams {Machine : Type} (p : RSMImplementation.ImplParameters Machine) :
    String :=
  s!"Some(Parameters(size := {p.size}, leader := {p.priv.leader}, cduration := {p.priv.cduration}, " ++
  s!"vduration := {p.priv.vduration}, capacity := {p.priv.capacity}, " ++
  s!"allotment := {p.priv.allotment}, period := {p.priv.period}, window := {p.priv.window}, " ++
  s!"ppspeculate := {p.priv.ppspeculate}, " ++
  s!"init := <machine>, id := {p.id}))"

def classify (b : ByteArray) : String :=
  let at_ (i : Nat) : Option UInt8 := b[i]?
  match at_ 0, at_ 1, at_ 2, at_ 3 with
  | some 0, _, _, _ => "frontend"
  | some 1, some 1, _, _ => "executor"
  | some 1, some 0, some 1, _ => "epochvote"
  | some 1, some 0, some 0, some 1 => "core"
  | some 1, some 0, some 0, some 0 =>
    let (_, i) := StreamCodec.decodeNatAt b 4
    let (_, j) := StreamCodec.decodeNatAt b i
    match at_ j with
    | some 0 => "preprepare"
    | some 1 => "prepare"
    | some 2 => "commit"
    | _ => "log"
  | _, _, _, _ => "other"

def profile {Machine Res : Type} : Profile (RSMMain.Node LazySig Machine Res) :=
  { partNames := ["log", "core", "epochs", "frontend", "executor"]
    classify := classify
    watch := fun node => match node.2 with
      | some (_, st) => [("epoch", st.1.1.2.2.core.epoch)]
      | none => []
    parts := fun node => do
      match node.2 with
      | some (_, st) =>
        return [← Prof.footprint st.1.1.1, ← Prof.footprint st.1.1.2,
                ← Prof.footprint st.1.2, ← Prof.footprint node.1,
                ← Prof.footprint st.2]
      | none =>
        let z ← Prof.footprint ()
        return [z, z, z, ← Prof.footprint node.1, z] }

def checkFailed (num clients : Nat) (p : RSMMain.PrivConfig) : String :=
  s!"{num} nodes ({num - clients} replicas), capacity {p.capacity}, \
    allotment {p.allotment}, period {p.period}, window {p.window}, \
    ppspeculate {p.ppspeculate}, leader0 {p.leader}: need 0 < capacity, \
    0 < allotment, allotment * nodes < capacity, 0 < period < window, \
    0 < ppspeculate and leader0 < replicas"

def maxBatch (id : Nat) (p : RSMMain.PrivConfig) : IO Unit := do
  if p.maxBatch > 0 then
    IO.println s!"node{id}: MAXBATCH: --max-batch {p.maxBatch}: a fresh \
      proposal carries at most {p.maxBatch} requests"

end Server.Report
