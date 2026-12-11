import Std.Time
import Framework.Server.Crypto
import Framework.Server.Net
import Framework.Server.Node
import Framework.Server.Prof
import Framework.Server.Workload
import Server.Apps
import Server.Bench
import Server.Flags
import Server.Report
import Server.Rsm

open Std Server Server.Net Server.Node Server.Workload

namespace Server.Main

def maxbal : Nat := 100 * 1000 * 1000

def runNode {Machine Op Res : Type} [DecidableEq Machine] [DecidableEq Res]
    (cfg : Flags.ServerConfig) (ks : Node.Keys) (id num : Nat)
    (addrbook : Array String) (listen : Net.Inbound → IO Unit)
    (app : Application Machine Op Res) (workload : Load Op → Queue (Nat × Res) →
        IO (Task (Except IO.Error Samples))) : IO Unit := do
  let replicas ← Node.replicaDirectory cfg.rt ks num addrbook
  let c := Server.Rsm.config app ks.dir replicas cfg.priv
  unless Server.Rsm.check app c do
    println (Report.checkFailed num cfg.rt.clients cfg.priv)
    IO.Process.exit 2
  Report.maxBatch id cfg.priv
  withHarness cfg.rt.outdir id (Bench.driver id) workload fun drv stopped load =>
    Node.runNode cfg.rt ks id num addrbook listen (Server.Rsm.protocol app) c
      drv stopped (profile := Report.profile) load

structure Choice where
  Machine : Type
  Op : Type
  Res : Type
  decMachine : DecidableEq Machine
  decRes : DecidableEq Res
  app : Application Machine Op Res
  workload : Load Op → Queue (Nat × Res) → IO (Task (Except IO.Error Samples))

def Choice.of {Machine Op Res : Type} [DecidableEq Machine] [DecidableEq Res]
    (app : Application Machine Op Res)
    (workload : Load Op → Queue (Nat × Res) → IO (Task (Except IO.Error Samples))) :
    Choice :=
  ⟨Machine, Op, Res, inferInstance, inferInstance, app, workload⟩

def select (cfg : Flags.ServerConfig) (ks : Node.Keys) (id num : Nat) : Choice :=
  let n := Bench.nsamplesAt cfg.load cfg.rt id num
  if cfg.load.null then
    .of (nullApplication cfg.load.repSize) (Bench.nullWorkload cfg.load.reqSize n)
  else if cfg.pay then
    let keys := ks.dir.entries.map (·.1)
    let (bal, _) := generateBalances (mkStdGen 0) keys.toList maxbal
    .of (paymentsApplication bal) (Bench.payWorkload bal maxbal keys ks.key id n)
  else
    .of kvApplication (Bench.kvWorkload id n cfg.load.rate)

def main (args : List String) : IO Unit := do
  Prof.setThreadName "main"
  let cfg ← Flags.parseWith "server" Flags.flagTable args {}
  let (id, num, addrbook, listen) ← cluster cfg.rt
  let ks ← Node.keys cfg.rt id num addrbook
  let c := select cfg ks id num
  have := c.decMachine
  have := c.decRes
  runNode cfg ks id num addrbook listen c.app c.workload

end Server.Main

def main (args : List String) : IO Unit := Server.Main.main args
