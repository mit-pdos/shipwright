import FrameworkFuzz.NetReader
import FrameworkFuzz.NetSender

def main (args : List String) : IO UInt32 := do
  let code ← Fuzz.main "fuzznet" [Fuzz.Net.Reader.target, Fuzz.Net.Sender.target,
    Fuzz.Net.Reader.orderTarget, Fuzz.Net.Sender.staleTarget,
    Fuzz.Net.Reader.helloBoundTarget]
    args
  (← IO.getStdout).flush
  IO.Process.exit code.toUInt8
