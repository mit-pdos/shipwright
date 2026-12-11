import Framework.Server.Crypto
import Framework.Server.Net
import Framework.Server.Node
import Framework.Server.Prof
import Server.Apps
import Server.Flags
import Server.Bench
import Server.Report
import Server.Rsm
import PbftFuzz.E2ELog
import PbftFuzz.E2EByz

open Std Server Server.Net Server.Node

namespace PbftFuzz.E2E

def envNat (name : String) (dflt : Nat) : IO Nat := do
  match ← IO.getEnv name with
  | some s => return s.toNat?.getD dflt
  | none => return dflt

def watchExtra {M Res : Type} (encM : M → ByteArray)
    (node : RSMMain.Node Server.Bridge.LazySig (LMach M) Res) :
    List (String × Nat) :=
  match node.2 with
  | some (_, st) =>
    let lm := st.2.mach
    let d := Crypto.sha512 (encM lm.m ++ lm.h)
    let h := (List.range 6).foldl (fun a j => a * 256 + (d.get! j).toNat) 0
    [("exec", st.1.1.2.1.ledger.exec), ("mdigest", h)]
  | none => []

def getLog {M Res : Type} (node : RSMMain.Node Server.Bridge.LazySig (LMach M) Res) :
    Option (Nat × Array ByteArray) :=
  match node.2 with
  | some (_, st) => some (st.2.mach.n, st.2.mach.ring)
  | none => none

def lenientDriver {Op Res} (id : Nat) (output : Server.Queue (Nat × Res)) :
    Driver (ReplicationServiceAPI.Query Op Res) where
  State := Nat × Nat
  init := (0, 0)
  observe := fun (nextCounter, nextNotified) issued qy => do
    let mut nextCounter := nextCounter
    if issued then
      let unused := qy.unused ()
      if unused != nextCounter then
        println s!"node{id}: E2E NOTE the service named operation {nextCounter} by counter {unused}"
      nextCounter := unused + 1
    let mut nextNotified := nextNotified
    for res in qy.notifications () do
      unless ← output.push (nextNotified, res) do return none
      nextNotified := nextNotified + 1
    return some (nextCounter, nextNotified)
  progress := fun (_, nextNotified) => nextNotified

def workloadLoop {Op Res : Type} (encOp : Op → ByteArray) (encR : Res → ByteArray)
    (nsamples : Nat) (load : Load Op) (output : Server.Queue (Nat × Res))
    (seed0 : Nat) (next : Nat → StdGen → IO (Op × StdGen)) (seen : Res → IO Unit) :
    IO (IO Unit) := do
  let inflight ← envNat "E2E_INFLIGHT" 4
  let gap ← envNat "E2E_GAP_MS" 20
  let secs ← envNat "E2E_SECONDS" 0
  let answered ← IO.mkRef 0
  let received ← IO.asTask (prio := .dedicated) do
    Prof.setThreadName "results"
    repeat
      let .item (cnt, res) ← output.pop | break
      let t ← IO.monoNanosNow
      answered.modify (· + 1)
      seen res
      println s!"E2E RES {cnt} {hexOf (encR res)} {t}"
  let task ← IO.asTask (prio := .dedicated) do
    Prof.setThreadName "workload"
    let t0 ← IO.monoNanosNow
    let mut g := mkStdGen seed0
    let mut issued := 0
    for i in [0:nsamples] do
      if secs > 0 && (← IO.monoNanosNow) - t0 > secs * 1000000000 then break
      let mut stop := false
      while i - (← answered.get) ≥ inflight do
        if secs > 0 && (← IO.monoNanosNow) - t0 > secs * 1000000000 then
          stop := true
          break
        IO.sleep 2
      if stop then break
      let (op, g') ← next i g
      g := g'
      println s!"E2E INV {i} {hexOf (encOp op)} {← IO.monoNanosNow}"
      unless ← load.offer op do break
      issued := issued + 1
      if gap > 0 then IO.sleep gap.toUInt32
    println s!"E2E ISSUED {issued} {← IO.monoNanosNow}"
    let _ ← IO.wait received
    println s!"E2E ANSWERED {← answered.get}"
  return do
    let _ ← IO.wait task

def kvWorkload (entry num nsamples : Nat) (load : Load KVOp)
    (output : Server.Queue (Nat × KVResult)) : IO (IO Unit) := do
  let reads ← envNat "E2E_READS" 50
  let seed ← envNat "E2E_SEED" 1
  workloadLoop encodeKVOp encodeKVResult nsamples load output (seed * 1000 + entry)
    (fun i g => do
      let (r, g) := randNat g 0 99
      let (k, g) := randNat g 0 (num - 1)
      if r < reads then return (.read k.toUInt64, g)
      let v := "E2E1".toUTF8 ++ beBytes entry 4 ++ beBytes i 8
      return (.write ((Blob.ofBytes? v).getD {}), g))
    fun _ => pure ()

def maxbal : Nat := 100 * 1000 * 1000

def payWorkload (entry nsamples : Nat) (me : Runtime.PublicKey)
    (keys : Array Runtime.PublicKey) (init : Balances) (load : Load Transaction)
    (output : Server.Queue (Nat × Receipt)) : IO (IO Unit) := do
  let reads ← envNat "E2E_READS" 50
  let seed ← envNat "E2E_SEED" 1
  let lastBal ← IO.mkRef (lookup init me).toNat
  let g0 := mkStdGen (seed * 7919 + entry)
  let (fresh, _) := (List.range 32).foldl (fun (b, g) _ =>
    let (x, g) := randNat g 0 255
    (b.push x.toUInt8, g)) (ByteArray.empty, g0)
  let strangers : Array Runtime.PublicKey :=
    #[⟨fresh⟩, ⟨fresh.extract 0 3⟩, ⟨me.bytes.extract 0 31⟩, ⟨me.bytes ++ ByteArray.mk #[0]⟩]
  workloadLoop encodeTransaction encodeReceipt nsamples load output (seed * 1000 + entry)
    (fun _ g => do
      let (r, g) := randNat g 0 99
      if r < reads then return (.read, g)
      let (w, g) := randNat g 0 9
      let (k, g) := randNat g 0 (keys.size - 1)
      let (s, g) := randNat g 0 (strangers.size - 1)
      let dest := if w == 0 then me else if w == 1 then strangers[s]! else keys[k]!
      let (a, g) := randNat g 0 9
      let (x, g) := randNat g 0 (maxbal / 1000)
      let lb ← lastBal.get
      let amt : Nat := match a with
        | 0 => 0
        | 1 => 1
        | 2 => lb
        | 3 => lb + 1
        | 4 => (1 <<< 64) - 1
        | 5 => lb / 2
        | _ => x
      return (.pay dest amt.toUInt64, g))
    fun
      | .status a => lastBal.set a.toNat
      | _ => pure ()

def byzOf : IO (Byz × Bool) := do
  let kinds := ((← IO.getEnv "E2E_BYZ_DROPKINDS").getD "").splitOn ","
    |>.filter (· != "")
  let secs ← envNat "E2E_BYZ_SECONDS" 0
  let forever := (← envNat "E2E_BYZ_FOREVER" 0) == 1
  let z : Byz := {
    mutate := ← envNat "E2E_BYZ" 0
    dropKinds := kinds
    dropDest := ← envNat "E2E_BYZ_DROPDEST" 0
    dropRate := ← envNat "E2E_BYZ_DROP" 0
    hold := ← envNat "E2E_BYZ_HOLD" 0
    inject := ← envNat "E2E_BYZ_INJECT" 0
    untilNs := if forever then 0 else Nat.max 1 (secs * 1000000000)
    seed := ← envNat "E2E_BYZ_SEED" 1 }
  let tw := (← envNat "E2E_BYZ_TWINS" 0) == 1
  return (z, tw)

def runApp {M Op Res : Type} [DecidableEq M] [DecidableEq Res]
    (cfg : Flags.ServerConfig) (ks : Node.Keys) (id num : Nat) (addrbook : Array String)
    (listen : Net.Inbound → IO Unit) (app : Application M Op Res)
    (alt : Nat → Op → Op)
    (workload : Load Op → Server.Queue (Nat × Res) → IO (IO Unit)) : IO Unit := do
  let lapp := logApp app
  let replicas ← Node.replicaDirectory cfg.rt ks num addrbook
  let c := Server.Rsm.config lapp ks.dir replicas cfg.priv
  unless Server.Rsm.check lapp c do
    println "configuration refused (RSMMain.checkParameters)"
    IO.Process.exit 2
  let output ← Server.Queue.new
  let (z, tw) ← byzOf
  let byzNode := z.any || tw
  if byzNode then
    println s!"node{id}: E2E: Byzantine: {z.describe}{if tw then " twins" else ""}"
  let base := Server.Rsm.protocol lapp
  let lp := logged base getLog
  let prof0 : Profile base.Node := Server.Report.profile
  let lprof : Profile lp.Node := loggedProfile
    { prof0 with watch := fun node => prof0.watch node ++ watchExtra app.encM node }
  let drv := logDriver (if byzNode then lenientDriver id output else Server.Bench.driver id output)
  let wl := fun load => workload load output
  if tw then
    let tp := twins lp z.seed z.untilNs alt
    Node.runNode cfg.rt ks id num addrbook listen (byzantine tp z Server.Report.classify) c
      drv output.close (profile := byzProfile (twinsProfile lprof) z) wl
  else
    Node.runNode cfg.rt ks id num addrbook listen (byzantine lp z Server.Report.classify) c
      drv output.close (profile := byzProfile lprof z) wl

def main (args : List String) : IO Unit := do
  Prof.setThreadName "main"
  let cfg ← Flags.parseWith "server" Flags.flagTable args {}
  let (id, num, addrbook, listen) ← cluster cfg.rt
  let ks ← Node.keys cfg.rt id num addrbook
  let isClient := cfg.rt.clients > 0 && id ≥ num - cfg.rt.clients
  let nsamples := if isClient then cfg.load.nsamples else 0
  if cfg.pay then
    let keys := ks.dir.entries.map (·.1)
    let (bal, _) := generateBalances (mkStdGen 0) keys.toList maxbal
    for (k, a) in bal.toList do
      println s!"E2E BAL {hexOf k.bytes} {a}"
    runApp cfg ks id num addrbook listen (paymentsApplication bal)
      (fun _ op => match op with
        | .read => .pay ks.key 0
        | .pay d a => if a % 2 == 0 then .pay d (a + 1) else .read)
      (payWorkload id nsamples ks.key keys bal)
  else
    runApp cfg ks id num addrbook listen kvApplication
      (fun c op => match op with
        | .read k => .write ((Blob.ofBytes? ("E2EB".toUTF8 ++ beBytes c 12)).getD {})
        | .write _ => .read (c % 7).toUInt64)
      (kvWorkload id num nsamples)

end PbftFuzz.E2E

def main (args : List String) : IO Unit := PbftFuzz.E2E.main args
