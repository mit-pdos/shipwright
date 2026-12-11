import Framework.Server.Flags
import Lib4.Pbft3.RSMMain
import Server.Bench

namespace Server.Flags

def nsPerMs : Nat := 1000000

def defaultPriv : RSMMain.PrivConfig :=
  { leader := 0, cduration := 10000 * nsPerMs, vduration := 100000 * nsPerMs,
    capacity := 128, allotment := 16, period := 100, window := 200,
    ppspeculate := 1 }

structure ServerConfig where
  rt : Config := {}
  priv : RSMMain.PrivConfig := defaultPriv
  pay : Bool := false
  load : Bench.Config := {}

instance : HasRuntime ServerConfig := ⟨(·.rt), fun c r => { c with rt := r }⟩

def privFlags : List (Flag RSMMain.PrivConfig) := [
  .nat "leader0" "initial leader, one of the nodes (default 0)" fun c v =>
    { c with leader := v },
  .nat "cduration" "client retry interval (ms) (default 10000)" fun c v =>
    { c with cduration := v * nsPerMs },
  .nat "vduration0"
    "request timer at epoch 0, doubled at every epoch after (ms) (default 100000)"
    fun c v => { c with vduration := v * nsPerMs },
  .nat "capacity"
    "limit on the commands one replica holds undelivered at once (default 128)"
    fun c v => { c with capacity := v },
  .nat "allotment" "one issuer's share of that limit (default 16)" fun c v =>
    { c with allotment := v },
  .nat "period"
    "slots between checkpoints of the replicated state (default 100)"
    fun c v => { c with period := v },
  .nat "window"
    "slots the log admits above the stable checkpoint; more than period (default 200)"
    fun c v => { c with window := v },
  .nat "ppspeculate"
    "how many of the leader's fresh pre-prepares may be undecided at once (default 1)"
    fun c v => { c with ppspeculate := v },
  .nat "max-batch"
    "BFTSMART-COMPARE (MAXBATCH): the most requests one fresh proposal of the leader carries, as BFT-SMaRt 2014's maxbatchsize (400 there) (default 0: no cap)"
    fun c v => { c with maxBatch := v }]

def flagTable : List (Flag ServerConfig) :=
  let rs : List (Flag ServerConfig) := runtimeFlagsOf
  let bench := List.map (Flag.lift (·.load) fun c l => { c with load := l })
  let priv := List.map (Flag.lift (·.priv) fun c p => { c with priv := p })
  let (r, r') := (rs.filter (·.name != "clients")).span (·.name != "outdir")
  r.take 1 ++ priv privFlags ++ r.drop 1 ++
  bench Bench.flagsBeforeClients ++ [
  .bool "pay"
    "if set, run the closed-loop payments application (else the open-loop key-value writes)"
    fun c v => { c with pay := v }] ++
  rs.filter (·.name == "clients") ++ bench Bench.flagsAfterClients ++ r'

end Server.Flags
