import Server.Rsm
import Framework.NodeRuntime
import Framework.Server.Prof
import Framework.Std.DropLater
import Framework.Server.Node
import FrameworkFuzz.Gen
import PbftFuzz.Ledger

namespace PbftFuzz

open Server Fuzz

def fnv (h : UInt64) (b : ByteArray) : UInt64 :=
  b.foldl (fun h x => (h ^^^ x.toUInt64) * 1099511628211) h

def u64Bytes (x : UInt64) : ByteArray :=
  ByteArray.mk ((List.range 8).toArray.map fun j => (x >>> (8 * j).toUInt64).toUInt8)

def fakeSig (key msg : ByteArray) : ByteArray :=
  (Crypto.sha512 (key ++ msg)).extract 0 16

def procsOf (key : ByteArray) (clock : Nat) : Procedures where
  sign msg := .ready (fakeSig key msg)
  verify k msg sig := { force := fun _ => sig == fakeSig k.bytes msg }
  hash msg := Crypto.sha512 msg
  clock _ := clock

structure Opts where
  mode : String := "run"
  seed : Nat := 1
  rounds : Nat := 600
  n : Nat := 4
  clients : Nat := 0
  byzClient : Bool := false
  rate : Nat := 20
  budget : Nat := 200
  amp : Nat := 64
  growth : Nat := 3
  every : Nat := 50
  maxnat : Nat := 1 <<< 20
  maxlog : Nat := 22
  out : String := "fuzz-out"
  isolate : Bool := false
  child : Option (Nat × Nat × Nat) := none
  window : Nat := 200
  period : Nat := 100
  capacity : Nat := 128
  allotment : Nat := 16
  ppspeculate : Nat := 1
  verbose : Bool := false
  time : Nat := 600
  ratio : Nat := 4
  file : String := ""
  node : Nat := 0
  app : String := "kv"
  rep : Nat := 0
  deadline : Nat := 0

partial def parse : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--seed" :: v :: r, o => parse r { o with seed := v.toNat! }
  | "--rounds" :: v :: r, o => parse r { o with rounds := v.toNat! }
  | "--n" :: v :: r, o => parse r { o with n := v.toNat! }
  | "--clients" :: v :: r, o => parse r { o with clients := v.toNat! }
  | "--byz-client" :: r, o => parse r { o with byzClient := true }
  | "--rate" :: v :: r, o => parse r { o with rate := v.toNat! }
  | "--budget" :: v :: r, o => parse r { o with budget := v.toNat! }
  | "--amp" :: v :: r, o => parse r { o with amp := v.toNat! }
  | "--growth" :: v :: r, o => parse r { o with growth := v.toNat! }
  | "--every" :: v :: r, o => parse r { o with every := v.toNat! }
  | "--maxnat" :: v :: r, o => parse r { o with maxnat := v.toNat! }
  | "--maxlog" :: v :: r, o => parse r { o with maxlog := v.toNat! }
  | "--out" :: v :: r, o => parse r { o with out := v }
  | "--isolate" :: r, o => parse r { o with isolate := true }
  | "--child" :: a :: b :: c :: r, o =>
    parse r { o with child := some (a.toNat!, b.toNat!, c.toNat!) }
  | "--window" :: v :: r, o => parse r { o with window := v.toNat! }
  | "--period" :: v :: r, o => parse r { o with period := v.toNat! }
  | "--capacity" :: v :: r, o => parse r { o with capacity := v.toNat! }
  | "--allotment" :: v :: r, o => parse r { o with allotment := v.toNat! }
  | "--ppspeculate" :: v :: r, o => parse r { o with ppspeculate := v.toNat! }
  | "-v" :: r, o => parse r { o with verbose := true }
  | "--time" :: v :: r, o => parse r { o with time := v.toNat! }
  | "--ratio" :: v :: r, o => parse r { o with ratio := v.toNat! }
  | "--app" :: v :: r, o =>
    if v == "kv" || v == "null" then parse r { o with app := v }
    else .error s!"--app kv|null, not {v}"
  | "--rep" :: v :: r, o => parse r { o with rep := v.toNat! }
  | "--file" :: v :: r, o => parse r { o with file := v }
  | "--node" :: v :: r, o => parse r { o with node := v.toNat! }
  | m :: r, o =>
    if m == "run" || m == "natprobe" || m == "natdecode" || m == "blobprobe" ||
        m == "ledger" || m == "replay" then parse r { o with mode := m }
    else .error s!"unknown argument {m}"

structure Target where
  M : Type
  Op : Type
  Res : Type
  P : Protocol (RSMMain.Config M RSMMain.PrivConfig) Op (Query Res)
  app : Application M Op Res
  mkOp : Nat → Op
  ofBlob : Blob → Op

def kvTarget : Target where
  M := KVStore
  Op := KVOp
  Res := KVResult
  P := Server.Rsm.protocol kvApplication
  app := kvApplication
  mkOp round := if round % 3 == 0 then .write ⟨ByteArray.mk #[round.toUInt8],
      (by decide : 1 < 2 ^ 64)⟩ else .read round.toUInt64
  ofBlob := .write

def nullTarget (rep : Nat) : Target where
  M := Unit
  Op := Blob
  Res := Blob
  P := Server.Rsm.protocol (nullApplication rep)
  app := nullApplication rep
  mkOp round := (Blob.ofBytes? (u64Bytes round.toUInt64)).getD {}
  ofBlob := id

structure Msg where
  src : Nat
  dest : Nat
  msg : ByteArray
  sigs : List ByteArray
  deriving Inhabited

structure Finding where
  what : String
  file : String := ""

structure Sim (t : Target) where
  nodes : Array t.P.Node
  keys : Array ByteArray
  dir : Runtime.Directory.Indexed
  byz : Nat
  queue : Array Msg := #[]
  pool : Array (ByteArray × List ByteArray) := #[]
  clock : Nat := 0
  notified : Nat := 0
  steps : Nat := 0
  byzSent : Nat := 0
  maxStepNs : Nat := 0
  maxStepWhat : String := ""
  maxFoot : Nat := 0
  maxFootObjs : Nat := 0
  maxPending : Nat := 0
  drained : Nat := 0
  findings : Array Finding := #[]

def mkSim (t : Target) (o : Opts) : IO (Sim t) := do
  let total := o.n + o.clients
  let keys := (List.range total).toArray.map fun i => s!"key{i}".toUTF8
  let some dir := Runtime.Directory.Indexed.ofEntries?
      ((List.range total).toArray.map fun i => (⟨keys[i]!⟩, s!"node{i}"))
    | throw (IO.userError "directory")
  let some replicas := Runtime.Directory.Indexed.ofEntries?
      ((List.range o.n).toArray.map fun i => (⟨keys[i]!⟩, s!"node{i}"))
    | throw (IO.userError "replicas")
  let byz := if o.byzClient && o.clients > 0 then total - 1 else o.n - 1
  let byzKey : Runtime.PublicKey := ⟨keys[byz]!⟩
  let ps := Network.Params.mask (fun k => k != byzKey)
    (t.P.makeParameters (Server.Rsm.config t.app dir replicas
    { leader := 0, cduration := 10000 * 1000000, vduration := 100000 * 1000000,
      capacity := o.capacity, allotment := o.allotment, period := o.period,
      window := o.window, ppspeculate := o.ppspeculate }))
  let mut nodes : Array t.P.Node := #[]
  for i in [0:total] do
    match ps ⟨keys[i]!⟩ with
    | some p => nodes := nodes.push (t.P.init p)
    | none =>
      if i == byz then
        let some p := ps ⟨keys[0]!⟩ | throw (IO.userError "params")
        nodes := nodes.push (t.P.init p)
      else throw (IO.userError s!"no parameters for node {i}")
  return { nodes, keys, dir, byz }

def idOf {t : Target} (s : Sim t) (addr : Runtime.Address) : Option Nat :=
  if addr.startsWith "node" then (addr.drop 4).toString.toNat? else none

@[noinline] def timed {α β : Type} (f : α → β) (x : α) : IO (β × Nat) := do
  let r ← IO.mkRef x
  let t0 ← Prof.threadCpuNs
  let y := f (← r.get)
  let out ← IO.mkRef y
  let t1 ← Prof.threadCpuNs
  return (← out.get, (t1 - t0).toNat)

def stepNode {t : Target} (s : Sim t) (o : Opts) (i : Nat) (op : Option t.Op) (ev : Event)
    (what : String) (inBytes : Nat) (save : Option ByteArray := none) :
    IO (Sim t) := do
  let some cur := s.nodes[i]? | return s
  let procs := procsOf s.keys[i]! s.clock
  let ((nd, txs, qy), dt) ← timed (fun (c : t.P.Node) =>
    let r := t.P.handle c procs op ev
    let n := r.2.1.foldl (fun a t => a + t.msg.size) 0
    (r, n)) cur |>.map fun ((r, _), dt) => (r, dt)
  let outBytes := txs.foldl (fun a t => a + t.msg.size) 0
  let nq := qy.notifications.length
  let k ← drainGarbage Server.Node.drainPerStep
  let p ← pendingGarbage
  let mut s := { s with nodes := s.nodes.set! i nd, notified := s.notified + nq,
                        steps := s.steps + 1, drained := s.drained + k.toNat,
                        maxPending := Nat.max s.maxPending p.toNat }
  let first := dt
  let mut dt := dt
  if dt > o.budget * 1000000 then
    for _ in [0:2] do
      let (_, d) ← timed (fun (c : t.P.Node) =>
        let r := t.P.handle c procs op ev
        r.2.1.foldl (fun a t => a + t.msg.size) 0) cur
      let mut k ← drainGarbage Server.Node.drainIdle
      while k != 0 do k ← drainGarbage Server.Node.drainIdle
      dt := Nat.min dt d
  if dt > s.maxStepNs then
    s := { s with maxStepNs := dt, maxStepWhat := what }
  if dt > o.budget * 1000000 then
    let file := s!"{o.out}/slow-{o.seed}-{s.findings.size}.bin"
    if let some b := save then
      IO.FS.createDirAll o.out
      IO.FS.writeBinFile file b
    let f : Finding :=
      { what := s!"slow step: node {i} took {dt / 1000000} ms on {what} \
          (least of three; the first {first / 1000000} ms)", file }
    s := { s with findings := s.findings.push f }
  if outBytes > o.amp * inBytes + (1 <<< 20) then
    let f : Finding := { what := s!"amplification: node {i} sent {outBytes} \
      bytes in {txs.length} messages for {inBytes} bytes of {what}" }
    s := { s with findings := s.findings.push f }
  if let some big := txs.find? fun t =>
      t.msg.size > (32 <<< 10) && t.msg.size > inBytes + 1024 then
    let file := s!"{o.out}/echo-{o.seed}-{s.findings.size}.bin"
    IO.FS.createDirAll o.out
    IO.FS.writeBinFile file big.msg
    let k := Server.Rsm.classify big.msg
    let what := s!"honest node {i} sends a {big.msg.size}-byte {k} after {what}"
    let f : Finding := { what, file }
    s := { s with findings := s.findings.push f }
  for tx in txs do
    let dest := (idOf s tx.dest).getD 1000000
    let sigs := tx.sigs.map fun | .ready v => v | _ => .empty
    s := { s with queue := s.queue.push { src := i, dest, msg := tx.msg, sigs } }
  return s

def varEnd (b : ByteArray) (p : Nat) : Nat := Id.run do
  let mut q := p
  while q < b.size && b[q]! ≥ 128 do q := q + 1
  return Nat.min b.size (q + 1)

def bigVar (g : Gen) (k : Nat) : BaseIO ByteArray := do
  let raw ← if ← g.chance 1 2 then pure (ByteArray.mk (Array.replicate k 0xff))
    else g.bytes k
  let mut out := ByteArray.emptyWithCapacity k
  for j in [0:k] do
    let x := raw[j]! &&& 0x7f
    out := out.push (if j + 1 < k then x ||| 0x80 else (if x == 0 then 1 else x))
  return out

def natBytes (v : Nat) : ByteArray := StreamCodec.encodeNat v

def splice (b : ByteArray) (p q : Nat) (mid : ByteArray) : ByteArray :=
  b.extract 0 p ++ mid ++ b.extract q b.size

def mutate {t : Target} (g : Gen) (o : Opts) (s : Sim t) (m : ByteArray × List ByteArray) :
    IO (ByteArray × List ByteArray × String) := do
  let (b, sigs) := m
  let own (x : ByteArray) := fakeSig s.keys[s.byz]! x
  let p ← g.below (b.size + 1)
  match ← g.below 12 with
  | 0 => return (b, sigs, "replay")
  | 1 => return (b, [own b], "resigned")
  | 2 =>
    let mut x := b
    for _ in [0:← g.range 1 4] do
      if x.size > 0 then
        let i ← g.below x.size
        x := x.set! i (x[i]! ^^^ (1 <<< (← g.below 8)).toUInt8)
    return (x, [own x], "bitflip")
  | 3 | 4 =>
    let k ← g.pick #[2, 3, 5, 9, 17, 64, 300, 1024, 4096, 65536, o.maxnat]
    let k := Nat.min k o.maxnat
    let x := splice b p (varEnd b p) (← bigVar g k)
    return (x, [own x], s!"bignat {k}B at {p}")
  | 5 | 6 =>
    let e ← g.pick #[7, 8, 16, 31, 32, 63, 64, 65, 128, 256, 1000]
    let v := (1 <<< e) + (← g.below 3) - 1
    let x := splice b p (varEnd b p) (natBytes v)
    return (x, [own x], s!"nat 2^{e} at {p}")
  | 7 =>
    let v ← g.below 1000
    let x := splice b p (varEnd b p) (natBytes v)
    return (x, [own x], s!"nat {v} at {p}")
  | 8 =>
    let x := b.extract 0 p ++ (← g.bytes (← g.size 300))
    return (x, [own x], s!"truncate {p} + junk")
  | 9 =>
    let (b2, _) ← g.pick s.pool
    let x := b.extract 0 p ++ b2.extract (← g.below (b2.size + 1)) b2.size
    return (x, [own x], "splice")
  | 10 =>
    let n ← g.pick #[2, 16, 100, 256]
    return (b, (List.range n).map fun _ => own b, s!"{n} sigs")
  | _ =>
    let len ← g.range 1 64
    let seg := b.extract p (p + len)
    let reps ← g.pick #[2, 10, 100, 1000]
    let mut mid := ByteArray.empty
    for _ in [0:reps] do mid := mid ++ seg
    let x := splice b p p mid
    return (x, [own x], s!"dup {seg.size}B x{reps} at {p}")

def footprints {t : Target} (s : Sim t) : IO (Sim t) := do
  let mut s := s
  for i in [0:s.nodes.size] do
    if i == s.byz then continue
    let some nd := s.nodes[i]? | continue
    let f ← Prof.footprint nd
    if f.bytes.toNat > s.maxFoot then
      s := { s with maxFoot := f.bytes.toNat, maxFootObjs := f.objs.toNat }
  return s

def run (t : Target) (o : Opts) (attack : Bool) (rounds : Nat)
    (s0 : Option (Sim t) := none) : IO (Sim t) := do
  let g ← Gen.new (mixSeed o.seed.toUInt64 (if attack then 1 else 0))
  let gd ← Gen.new (mixSeed o.seed.toUInt64 7)
  let mut s ← match s0 with | some s => pure s | none => mkSim t o
  let total := s.nodes.size
  let issuers := if o.clients > 0 then (List.range total).filter (· ≥ o.n)
    else List.range o.n
  let start ← IO.monoMsNow
  let budget := if attack then o.time * 1000 / 2 else o.time * 1000 / 2
  for round in [0:rounds] do
    if (← IO.monoMsNow) > start + budget then
      IO.eprintln s!"{if attack then "attack" else "control"}: time limit \
        ({budget / 1000} s) at round {round}"
      break
    let big ← gd.chance 1 60
    s := { s with clock := s.clock + (if big then 20000 * 1000000 else 1000000) }
    for i in [0:total] do
      if i == s.byz then continue
      let op : Option t.Op :=
        if issuers.contains i && round % total == i % total then some (t.mkOp round)
        else none
      let ev := if op.isSome then Event.interrupt else Event.timeout s.clock
      s ← stepNode s o i op ev (if op.isSome then "operation" else "timeout") 0
    if attack && s.pool.size > 0 then
      for _ in [0:o.rate] do
        let base ← g.pick s.pool
        let (x, sigs, what) ← mutate g o s base
        let honestIds := (List.range total).filter (· != s.byz)
        let dest := honestIds[← g.below honestIds.length]!
        s := { s with queue := s.queue.push { src := s.byz, dest, msg := x, sigs },
                      byzSent := s.byzSent + 1 }
        if o.verbose then IO.eprintln s!"byz -> {dest}: {what} ({x.size}B)"
    let mut n := 0
    while s.queue.size > 0 && n < 4000 do
      n := n + 1
      let k ← gd.below (Nat.min 8 s.queue.size)
      let m := s.queue[k]!
      s := { s with queue := s.queue.eraseIdx! k }
      if m.dest == s.byz then
        if s.pool.size < 512 then s := { s with pool := s.pool.push (m.msg, m.sigs) }
        else s := { s with pool := s.pool.set! (← gd.below 512) (m.msg, m.sigs) }
        continue
      if m.dest ≥ total then continue
      if m.src != s.byz && (← gd.chance 1 16) then
        if s.pool.size < 512 then s := { s with pool := s.pool.push (m.msg, m.sigs) }
        else s := { s with pool := s.pool.set! (← gd.below 512) (m.msg, m.sigs) }
      let what := s!"{Server.Rsm.classify m.msg} from {m.src} ({m.msg.size}B, \
        {m.sigs.length} sigs)"
      s ← stepNode s o m.dest none (.message m.msg m.sigs) what
        (m.msg.size + m.sigs.foldl (· + ·.size) 0)
        (if m.src == s.byz then some m.msg else none)
    let mut k ← drainGarbage Server.Node.drainIdle
    while k != 0 do
      s := { s with drained := s.drained + k.toNat }
      k ← drainGarbage Server.Node.drainIdle
    if round % o.every == 0 || round + 1 == rounds then s ← footprints s
  return s

def report {t : Target} (label : String) (s : Sim t) : IO Unit :=
  IO.eprintln s!"{label}: steps {s.steps} notified {s.notified} byz-sent \
    {s.byzSent} max-step {s.maxStepNs / 1000} us ({s.maxStepWhat}) \
    max-state {s.maxFoot / 1024} KiB ({s.maxFootObjs} objects) \
    released {s.drained} max-pending {s.maxPending} \
    findings {s.findings.size}"

def runMode (t : Target) (o : Opts) : IO UInt32 := do
  let ctl ← run t o false o.rounds
  report "control" ctl
  let att ← run t o true o.rounds
  report "attack " att
  let mut fails := att.findings ++ ctl.findings
  if att.maxFoot > o.growth * ctl.maxFoot + (4 <<< 20) then
    fails := fails.push { what := s!"state growth: the attack's largest honest \
      state {att.maxFoot / 1024} KiB, the control's {ctl.maxFoot / 1024} KiB" }
  for f in fails do
    IO.eprintln s!"FINDING {f.what}{if f.file == "" then "" else s!" [{f.file}]"}"
  if fails.isEmpty then
    IO.eprintln s!"ok seed={o.seed}"
    return 0
  IO.eprintln s!"FAIL seed={o.seed}: rerun with fuzzpbft run --seed {o.seed} \
    --rounds {o.rounds} --rate {o.rate} --n {o.n} --clients {o.clients} \
    --app {o.app} --rep {o.rep}\
    {if o.byzClient then " --byz-client" else ""}"
  return 1

def samples (t : Target) (o : Opts) : IO (Sim t × Array (String × ByteArray)) := do
  let s ← run t o false (Nat.min o.rounds 120)
  let mut kinds : Array (String × ByteArray) := #[]
  for (b, _) in s.pool do
    let k := Server.Rsm.classify b
    unless kinds.any (·.1 == k) do kinds := kinds.push (k, b)
  return (s, kinds)

def varStarts (b : ByteArray) : Array Nat := Id.run do
  let mut out := #[]
  let mut p := 0
  while p < Nat.min 48 b.size do
    out := out.push p
    p := varEnd b p
  return out

def probeOne {t : Target} (o : Opts) (s : Sim t) (b : ByteArray) (p lg : Nat) : IO Nat := do
  let k := 1 <<< lg
  let mut big := ByteArray.emptyWithCapacity k
  for j in [0:k] do big := big.push (if j + 1 < k then 0xff else 0x7f)
  let x := splice b p (varEnd b p) big
  let own := fakeSig s.keys[s.byz]! x
  let node := 0
  let procs := procsOf s.keys[node]! s.clock
  let some nd := s.nodes[node]? | return 0
  let (_, dt) ← timed (fun nd =>
    let (_, txs, qy) := t.P.handle nd procs none (.message x [own])
    txs.foldl (fun a (t : Transmission) => a + t.msg.size) 0 + qy.notifications.length) nd
  return dt

def natdecode (o : Opts) : IO UInt32 := do
  for lg in [8:o.maxlog + 1] do
    let k := 1 <<< lg
    let mut b := ByteArray.emptyWithCapacity k
    for j in [0:k] do b := b.push (if j + 1 < k then 0xff else 0x7f)
    let ((v, e), d1) ← timed (StreamCodec.decodeNatAt · 0) b
    let (enc, d2) ← timed StreamCodec.encodeNat v
    let (c, d3) ← timed (fun v => decide (v + 1 > v)) v
    IO.eprintln s!"{k}B: decode {d1 / 1000} us (end {e}), encode \
      {d2 / 1000} us ({enc.size}B), compare {d3 / 1000} us {c}"
  return 0

def blobCost (t : Target) (o : Opts) (lg : Nat) : IO Nat := do
    let mut s ← run t o false 60
    let k := 1 <<< lg
    let some blob := Blob.ofBytes? (ByteArray.mk (Array.replicate k 0xab))
      | return 0
    s := { s with queue := #[] }
    s ← stepNode s { o with budget := 1000000 } 1 (some (t.ofBlob blob)) .interrupt "write" 0
    let mut worst := 0
    let mut n := 0
    while s.queue.size > 0 && n < 2000 do
      n := n + 1
      let m := s.queue[0]!
      s := { s with queue := s.queue.eraseIdx! 0 }
      if m.dest ≥ s.nodes.size || m.dest == s.byz then continue
      let before := s.maxStepNs
      s := { s with maxStepNs := 0 }
      s ← stepNode s { o with budget := 1000000 } m.dest none (.message m.msg m.sigs) "blob" 0
      if m.msg.size ≥ k then worst := Nat.max worst s.maxStepNs
      s := { s with maxStepNs := Nat.max before s.maxStepNs }
    return worst

def blobprobe (t : Target) (o : Opts) : IO UInt32 := do
  for lg in [8:o.maxlog + 1] do
    if (← IO.monoMsNow) > o.deadline then
      IO.eprintln "blobprobe: time limit"
      break
    let k := 1 <<< lg
    let worst ← blobCost t o lg
    IO.eprintln s!"{k}B blob: largest step on a message holding it {worst / 1000} us, \
      {worst / k} ns/B"
  return 0

def natprobe (t : Target) (o : Opts) : IO UInt32 := do
  let (s, kinds) ← samples t o
  if let some (ki, vi, lg) := o.child then
    let (_, b) := kinds[ki]!
    let p := (varStarts b)[vi]!
    let ns ← probeOne o s b p lg
    IO.println s!"{ns}"
    return 0
  let exe ← IO.appPath
  let mut fails := 0
  let base := (← blobCost t o 20) / (1 <<< 20)
  let base := Nat.max base 1
  IO.eprintln s!"natprobe: an ordinary payload costs {base} ns/B; a number may \
    cost {o.ratio}x that, {o.ratio * base} ns/B"
  for ki in [0:kinds.size] do
    let (kind, b) := kinds[ki]!
    let starts := varStarts b
    for vi in [0:starts.size] do
      let mut prev : Option Nat := none
      let mut line := s!"{kind} varint {vi} (at {starts[vi]!}):"
      for lg in [8:o.maxlog + 1] do
        if (← IO.monoMsNow) > o.deadline then
          IO.eprintln "natprobe: time limit"
          break
        let ns ← if o.isolate then do
            let out ← IO.Process.output { cmd := exe.toString, args := #["natprobe",
              "--seed", toString o.seed, "--rounds", toString o.rounds,
              "--n", toString o.n, "--clients", toString o.clients,
              "--app", o.app, "--rep", toString o.rep,
              "--child", toString ki, toString vi, toString lg] }
            if out.exitCode != 0 then
              IO.eprintln s!"FINDING {kind} varint {vi}: a {1 <<< lg}-byte \
                number crashed the step (exit {out.exitCode}): \
                {out.stderr.take 200}"
              fails := fails + 1
              break
            pure out.stdout.trimAscii.toString.toNat!
          else probeOne o s b starts[vi]! lg
        line := line ++ s!" {1 <<< lg}B:{ns / 1000}us"
        if ns > Nat.max (o.budget * 1000000) (o.ratio * base * (1 <<< lg)) then
          IO.eprintln s!"FINDING {kind} varint {vi}: a {1 <<< lg}-byte number \
            took {ns / 1000000} ms, {ns / (1 <<< lg)} ns/B, over {o.ratio}x an \
            ordinary payload's {base} ns/B"
          fails := fails + 1
          break
        if let some pv := prev then
          if lg ≥ 16 && ns > 3 * pv && ns > 2000000 then
            IO.eprintln s!"FINDING {kind} varint {vi}: superlinear, \
              {1 <<< (lg - 1)}B {pv / 1000} us -> {1 <<< lg}B {ns / 1000} us"
            fails := fails + 1
            break
        prev := some ns
      IO.eprintln line
  IO.eprintln (if fails == 0 then "ok natprobe" else s!"FAIL natprobe: {fails}")
  return (if fails == 0 then 0 else 1)

def replay (t : Target) (o : Opts) : IO UInt32 := do
  let b ← IO.FS.readBinFile o.file
  let (s, _) ← samples t o
  let own := fakeSig s.keys[s.byz]! b
  let some nd := s.nodes[o.node]? | throw (IO.userError "no such node")
  let procs := procsOf s.keys[o.node]! s.clock
  IO.eprintln s!"replay: {b.size}B {Server.Rsm.classify b} to node {o.node}"
  for _ in [0:Nat.max 1 o.rate] do
    let ((n, out), dt) ← timed (fun nd =>
      let (_, txs, _) := t.P.handle nd procs none (.message b [own])
      (txs.length, txs.foldl (fun a (t : Transmission) => a + t.msg.size) 0)) nd
    discard <| drainGarbage Server.Node.drainIdle
    IO.eprintln s!"  {dt / 1000} us, {n} transmissions, {out} bytes"
  return 0

end PbftFuzz

def main (args : List String) : IO UInt32 := do
  match PbftFuzz.parse args {} with
  | .error e => IO.eprintln e; return 2
  | .ok o =>
    let o := { o with deadline := (← IO.monoMsNow) + o.time * 1000 }
    let t := if o.app == "null" then PbftFuzz.nullTarget o.rep else PbftFuzz.kvTarget
    if o.mode == "natprobe" then PbftFuzz.natprobe t o
    else if o.mode == "natdecode" then PbftFuzz.natdecode o
    else if o.mode == "blobprobe" then PbftFuzz.blobprobe t o
    else if o.mode == "replay" then PbftFuzz.replay t o
    else if o.mode == "ledger" then PbftFuzz.Ledger.run o.seed o.time o.budget
    else PbftFuzz.runMode t o
