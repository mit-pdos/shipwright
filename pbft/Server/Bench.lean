import Framework.Server.Flags
import Framework.Server.Node
import Framework.Server.Workload
import Server.Apps
import Lib4.Pbft3.ReplicationServiceAPI

open Std Server Server.Net Server.Node Server.Workload

namespace Server.Bench

structure Config where
  rate : Float := 0
  nsamples : Nat := 10
  null : Bool := false
  reqSize : Nat := 0
  repSize : Nat := 0

open Server.Flags in
def flagsBeforeClients : List (Flag Config) := [
  .float "rate"
    "operations a second this node offers in the open loop (0 offers them all at once)"
    fun c v => { c with rate := v },
  .nat "nsamples" "number of samples generated locally (default 10)" fun c v =>
    { c with nsamples := v }]

open Server.Flags in
def flagsAfterClients : List (Flag Config) := [
  .bool "null"
    "BFTSMART-COMPARE: run the closed-loop null application (requests of --req-size bytes, replies of --rep-size), as BFT-SMaRt's micro-benchmarks"
    fun c v => { c with null := v },
  .nat "req-size" "BFTSMART-COMPARE: the null application's request size (default 0)"
    fun c v => { c with reqSize := v },
  .nat "rep-size" "BFTSMART-COMPARE: the null application's reply size (default 0)"
    fun c v => { c with repSize := v }]

def nsamplesAt (c : Config) (rt : Server.Flags.Config) (id num : Nat) : Nat :=
  if rt.clients > 0 && id < num - rt.clients then 0 else c.nsamples

def driver {Op Res} (id : Nat) (output : Queue (Nat × Res)) :
    Driver (ReplicationServiceAPI.Query Op Res) where
  State := Nat × Nat
  init := (0, 0)
  observe := fun (nextCounter, nextNotified) issued qy => do
    let mut nextCounter := nextCounter
    if issued then
      let unused := qy.unused ()
      if unused != nextCounter then
        die
            s!"node{id}: the service named operation {nextCounter} by counter {unused}"
      nextCounter := nextCounter + 1
    let mut nextNotified := nextNotified
    for res in qy.notifications () do
      unless ← output.push (nextNotified, res) do return none
      nextNotified := nextNotified + 1
    return some (nextCounter, nextNotified)
  progress := fun (_, nextNotified) => nextNotified

def payWorkload (bal : Balances) (maxbal : Nat) (payees : Array Runtime.PublicKey)
    (me : Runtime.PublicKey) (id nsamples : Nat) (load : Load Transaction)
    (output : Queue (Nat × Receipt)) : IO (Task (Except IO.Error Samples)) := do
  println s!"initbalances: {showBalances bal}"
  closedLoop nsamples load output (mkStdGen id)
    (fun g =>
      let ((dest, amt), g) := generatePayment g (maxbal / (10 * 1000)) payees
      (.pay dest amt, g))
    fun cnt op res => match op with
      | .pay dest amt =>
        println s!"payment {cnt}: {showKey me} -> {showKey dest}, {amt}: {res}"
      | .read => pure ()

def nullWorkload (reqSize nsamples : Nat) (load : Load Blob)
    (output : Queue (Nat × Blob)) : IO (Task (Except IO.Error Samples)) :=
  let req := (Blob.ofBytes? (zeroBytes reqSize)).getD {}
  closedLoop nsamples load output () (fun _ => (req, ())) fun _ _ _ => pure ()

def kvWrite (id nsamples i : Nat) : KVOp := Id.run do
  let num := id * nsamples + i
  let mut data := zeroBytes 64
  for j in [0:4] do
    data := data.set! j ((num >>> (8 * j)) % 256).toUInt8
  return .write ((Blob.ofBytes? data).getD {})

def kvWorkload (id nsamples : Nat) (rate : Float) (load : Load KVOp)
    (output : Queue (Nat × KVResult)) :
    IO (Task (Except IO.Error Samples)) :=
  openLoop nsamples rate load output (kvWrite id nsamples) fun
    | .write ok v => s!" installed {ok} version {v}"
    | .read ok e => s!" installed {ok} version {e.cnt}"

end Server.Bench
