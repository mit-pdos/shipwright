import Framework.Server.FlagTable

namespace Server.Flags

def usage {C} (prog : String) (table : List (Flag C)) : IO Unit := do
  let e ← IO.getStderr
  e.putStrLn s!"Usage of {prog}:"
  for f in table do
    let ty := match f.kind with
      | .nat | .int =>
                " int" | .str => " string" | .float => " float" | .bool => ""
    e.putStrLn s!"  -{f.name}{ty}\n    \t{f.help}"

def fail {C α} (prog : String) (table : List (Flag C)) (msg : String) :
    IO α := do
  IO.eprintln msg
  usage prog table
  IO.Process.exit 2

def parse {C} (prog : String) (table : List (Flag C))
    (args : List String) (c : C)
    (set : List String := []) : IO (C × List String) :=
  match parseArgs table args c set with
  | .ok r => pure r
  | .error .help => do usage prog table; IO.Process.exit 0
  | .error (.error msg) => fail prog table msg

def parseWith {D} [HasRuntime D] (prog : String) (table : List (Flag D))
    (args : List String) (d : D) : IO D := do
  let (c, set) ← parse prog table args d
  return HasRuntime.setRt c { HasRuntime.rt c with set }

end Server.Flags
