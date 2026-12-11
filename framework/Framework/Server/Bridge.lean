import Framework.Runtime
import Framework.Server.Protocol

namespace Server.Bridge

abbrev LazySig := Procs.Pending ByteArray
abbrev Env := Array Transmission

def toEvent : Event → Runtime.Event
  | .interrupt => .interrupt
  | .timeout t => .timeout t
  | .message msg sigs => .message msg sigs

def runtimeProcedures (p : Procedures) : Runtime.Procedures Env LazySig where
  sign := p.sign
  verify := p.verify
  hash := p.hash
  transmit env dest msg sigs := env.push { dest, msg, sigs }
  clock := p.clock

def queryProcedures (p : Procedures) : Runtime.QueryProcedures LazySig where
  sign := p.sign
  verify := p.verify
  hash := p.hash

def stepProtocol {Cfg In Obs P N C Q : Type}
    (step : N → Runtime.Input Env C LazySig → (N × Env) × Q)
    (makeParameters : Cfg → Runtime.PublicKey → Option P) (init : P → N)
    (ctx : Option In → C) (observe : Q → Obs)
    (showParams : P → String := fun _ => "<params>") : Protocol Cfg In Obs where
  Node := N
  Params := P
  makeParameters := makeParameters
  init := init
  handle node procs op ev :=
    let ((node', env), q) :=
      step node ⟨runtimeProcedures procs, #[], ctx op, toEvent ev⟩
    (node', env.toList, observe q)
  showParams := showParams

def programProtocol {Cfg In Obs P N C Q : Type}
    (prog : Runtime.Program P N Env C LazySig)
    (queries : Runtime.QueryHandler N LazySig Q)
    (makeParameters : Cfg → Runtime.PublicKey → Option P)
    (ctx : Option In → C) (observe : Q → Obs)
    (showParams : P → String := fun _ => "<params>") : Protocol Cfg In Obs where
  Node := N
  Params := P
  makeParameters := makeParameters
  init := prog.init
  handle node procs op ev :=
    let (node', env) := prog.handle node
      { sys := runtimeProcedures procs, env := #[], ctx := ctx op,
        evt := toEvent ev }
    (node', env.toList,
      observe (queries node' { sys := queryProcedures procs, evt := .interrupt }))
  showParams := showParams

end Server.Bridge
