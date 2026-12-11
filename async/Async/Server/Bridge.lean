import Framework.Server.Bridge
import Framework.Server.Node
import Async.Runtime
import Async.Server.Procs

namespace Async.Server.Bridge

open _root_.Server (Protocol Transmission)
open _root_.Server.Bridge (LazySig Env)
open Async.Server.Procs (TProcs ThresholdKeys)

def thresholdKeys (num id : Nat) : ThresholdKeys :=
  let f := (num - 1) / 3
  let t := num - f
  let seed := Crypto.thresholdSeed
  { secret := Crypto.tsigShareSecret seed t num id,
    pubs := (Array.range num).map fun i =>
      Crypto.tsigPublicKey (Crypto.tsigShareSecret seed t num i),
    group := Crypto.tsigGroupKey seed t num,
    threshold := t }

def ofKeys (dir : Runtime.Directory.Indexed)
    (m : Dafny.Map Runtime.PublicKey ByteArray) : Dafny.Map Nat ByteArray :=
  dir.entries.zipIdx.foldl (init := ∅) fun acc (e, i) =>
    match m.get? e.1 with
    | some s => acc.insert i s
    | none => acc

def threshold (tp : TProcs) (dir : Runtime.Directory.Indexed) :
    Async.Runtime.Threshold LazySig where
  signShare msg := Procs.signSharePure tp msg
  verifyShare pk msg s := match dir.idOfKey? pk with
    | some i =>
      Runtime.Future.of
          (_root_.Server.Node.future (Procs.verifySharePure tp i msg s))
    | none => Runtime.Future.const false
  combine msg shares := Procs.combinePure tp msg (ofKeys dir shares)
  verifyThreshold msg ts := Runtime.Future.of
      (_root_.Server.Node.future (Procs.verifyThresholdPure tp msg ts))

def toEvent : _root_.Server.Event → Option Async.Runtime.Event
  | .interrupt => some .interrupt
  | .timeout _ => none
  | .message msg sigs => some (.message msg sigs)

def runtimeProcedures (p : _root_.Server.Procedures)
    (t : Async.Runtime.Threshold LazySig) :
    Async.Runtime.Procedures Env LazySig where
  sign := p.sign
  verify := p.verify
  hash := p.hash
  transmit env dest msg sigs := env.push { dest, msg, sigs }
  threshold := t

def queryProcedures (p : _root_.Server.Procedures)
    (t : Async.Runtime.Threshold LazySig) :
    Async.Runtime.QueryProcedures LazySig where
  sign := p.sign
  verify := p.verify
  hash := p.hash
  threshold := t

def protocol {Cfg In Obs P N C Q : Type}
    (prog : Async.Runtime.Program P N Env C LazySig)
    (queries : Async.Runtime.QueryHandler N LazySig Q)
    (t : Async.Runtime.Threshold LazySig)
    (makeParameters : Cfg → Runtime.PublicKey → Option P) (ctx : Option In → C)
    (observe : Async.Runtime.QueryProcedures LazySig → Q → Obs)
    (showParams : P → String := fun _ => "<params>") :
    Protocol Cfg In Obs where
  Node := N
  Params := P
  makeParameters := makeParameters
  init := prog.init
  handle node procs op ev :=
    let (node', env) := match toEvent ev with
      | some evt =>
        prog.handle node
          { sys := runtimeProcedures procs t, env := #[], ctx := ctx op, evt }
      | none => (node, #[])
    let qp := queryProcedures procs t
    (node', env.toList,
        observe qp (queries node' { sys := qp, evt := .interrupt }))
  showParams := showParams

end Async.Server.Bridge
