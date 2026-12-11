import FrameworkFuzz.Harness
import FrameworkFuzz.Unit.Wire
import FrameworkFuzz.Unit.Pure
import FrameworkFuzz.Unit.Stream
import FrameworkFuzz.Unit.Queue
import FrameworkFuzz.Unit.Load
import FrameworkFuzz.Unit.Jobs
import FrameworkFuzz.Unit.Slot
import FrameworkFuzz.Unit.IORef
import FrameworkFuzz.Unit.Procs
import FrameworkFuzz.Unit.Persist
import FrameworkFuzz.Unit.DropLater

open FuzzUnit in
def main (args : List String) : IO UInt32 := do
  let rc ← Fuzz.main "fuzzunit"
    [wireTarget, streamTarget, streamCostTarget, pureTarget, hostportGoTarget,
     queueTarget, queueMultiTarget, boundedTarget, loadTarget, loadMultiTarget,
     jobsTarget, slotTarget, procsTarget, ioRefTarget, ioRefModifyTarget,
     ioRefPublishTarget, ioRefPublishSetTarget, persistTarget, dropLaterTarget]
    args
  (← IO.getStdout).flush
  IO.Process.exit rc.toUInt8
