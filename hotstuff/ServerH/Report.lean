import Lib4H.HotStuff.HotStuffMain
import Framework.Server.Bridge
import Framework.Server.Prof
import Framework.Server.Protocol

namespace ServerH.Report

open Server Server.Bridge

def classify (b : ByteArray) : String :=
  let at_ (i : Nat) : Option UInt8 := b[i]?
  match at_ 0, at_ 1, at_ 2, at_ 3 with
  | some 0, _, _, _ => "frontend"
  | some 1, some 1, _, _ => "executor"
  | some 1, some 0, some 1, _ => "rclients"
  | some 1, some 0, some 0, some 1 => "chainstate"
  | some 1, some 0, some 0, some 0 =>
    let (_, i) := StreamCodec.decodeNatAt b 4
    match at_ i, at_ (i + 1), at_ (i + 2) with
    | some 1, _, _ => "viewchange"
    | some 0, some 0, _ => "preprepare"
    | some 0, some 1, some 0 => "prepare"
    | some 0, some 1, some 1 => "precommit"
    | some 0, some 1, some 2 => "commit"
    | _, _, _ => "other"
  | _, _, _, _ => "other"

def profile {Machine Res : Type} :
    Profile (HotStuffMain.Node LazySig Machine Res) :=
  { partNames := ["views", "chain", "rclients", "frontend", "executor"]
    classify := classify
    watch := fun node => match node.2 with
      | some (_, st) => [("view", st.1.1.2.curView)]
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

end ServerH.Report
