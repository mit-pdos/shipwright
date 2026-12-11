import Framework.Server.Node
import FrameworkFuzz.NodeProto

namespace FuzzByz

open Server Server.Net Server.Wire Server.Node FuzzNode

structure Cfg where
  num : Nat := 4
  port : Nat := 24000
  keys : String := ""
  control : String := ""
  seed : Nat := 1
  time : Nat := 30
  churn : Nat := 0
  churnAs : Nat := 0
  churnTarget : Nat := 0

def table : List (Flags.Flag Cfg) :=
  [ .nat "num" "nodes" fun c v => { c with num := v },
    .nat "port" "base port" fun c v => { c with port := v },
    .str "keys" "keygen's directory (none: no valid key)" fun c v => { c with keys := v },
    .str "control" "control file" fun c v => { c with control := v },
    .nat "seed" "seed" fun c v => { c with seed := v },
    .nat "time" "seconds" fun c v => { c with time := v },
    .nat "churn" "churn mode: reconnects" fun c v => { c with churn := v },
    .nat "churn-as" "churn mode: the node id whose key it uses" fun c v => { c with churnAs := v },
    .nat "churn-target" "churn mode: the node attacked" fun c v => { c with churnTarget := v } ]

def localhost : ByteArray := ⟨#[127, 0, 0, 1]⟩

def log (s : String) : IO Unit := do println s!"byz t={← IO.monoMsNow} {s}"

def connect (port : Nat) : IO (Option UInt32) := do
  try return some (← tcpConnect false localhost port.toUInt16 1000)
  catch _ => return none

def closeFd (fd : UInt32) : IO Unit := do
  try tcpShutdown fd catch _ => pure ()
  try tcpClose fd catch _ => pure ()

def nonce (fd : UInt32) : IO (Option ByteArray) := do
  let t ← IO.asTask (readNonce fd) (prio := .dedicated)
  let timer ← IO.asTask (IO.sleep 2000) (prio := .dedicated)
  IO.waitAny [t.map (·.toOption), timer.map fun _ => none]

def send (fd : UInt32) (bs : Array ByteArray) : IO Bool := do
  try tcpSend fd bs; return true catch _ => return false

def frame (msg : ByteArray) (sigs : List ByteArray) : ByteArray :=
  match encodeFrame { msg, sigs } with
  | .ok f => f
  | .error _ => .empty

def sleepMs (n : Nat) : IO Unit := if n > 0 then IO.sleep n.toUInt32 else pure ()

structure Ctx where
  cfg : Cfg
  seeds : Array (Option ByteArray)
  ranks : Array Nat := #[]
  dead : IO.Ref (List Nat)
  captured : IO.Ref (Array ByteArray)
  active : IO.Ref Nat
  deadline : Nat

def Ctx.rk (c : Ctx) (i : Nat) : Nat := c.ranks[i]?.getD i

def Ctx.hm (c : Ctx) (src dest : Nat) (n : ByteArray) : ByteArray :=
  helloMsg (c.rk src) (c.rk dest) n

def Ctx.live (c : Ctx) : IO (List Nat) := do
  let d ← c.dead.get
  return (List.range c.cfg.num).filter (!d.contains ·)

def Ctx.deadKey (c : Ctx) (g : Fuzz.Gen) : IO (Option (Nat × ByteArray)) := do
  let d := ((← c.dead.get).filterMap fun i =>
    (c.seeds[i]?.join).map (i, ·)).toArray
  if d.isEmpty then return none
  return some d[← g.below d.size]!

def byzMsg (g : Fuzz.Gen) (num : Nat) (seed : Option ByteArray) :
    IO (ByteArray × List ByteArray) := do
  let n ← g.below 40
  let mut m := putU16 byzMagic n
  let mut sigs := #[]
  for _ in [0:n] do
    let signer ← g.below (num + 2)
    let bytes ← g.bytes (← g.size 300)
    m := putU16 (putU32 m signer) bytes.size ++ bytes
    let sig ← match seed with
      | some s => if ← g.chance 1 2 then pure (Crypto.signMessage s bytes)
                  else g.bytes 64
      | none => do
        let len ← if ← g.chance 7 8 then pure 64 else g.below 100
        g.bytes len
    sigs := sigs.push sig
  let extra ← g.size 2000
  m := m ++ (← g.bytes extra)
  return (m, (sigs.extract 0 (Nat.min sigs.size maxSigs)).toList)

def garbage (c : Ctx) (g : Fuzz.Gen) (t : Nat) : IO Unit := do
  let some fd ← connect (c.cfg.port + t) | return
  if ← g.chance 1 2 then discard <| nonce fd
  let b ← g.bytes (← g.size 70000)
  let ok ← send fd #[b]
  log s!"garbage target={t} bytes={b.size} sent={ok}"
  sleepMs (← g.below 1500)
  closeFd fd

def header (c : Ctx) (g : Fuzz.Gen) (t : Nat) : IO Unit := do
  let some fd ← connect (c.cfg.port + t) | return
  discard <| nonce fd
  let v ← g.below 4
  let b := match v with
    | 0 => putU32 .empty (maxFrame + 1)
    | 1 => putU32 .empty 0xFFFFFFFF
    | 2 => putU32 (putU32 .empty 10) 1000 ++ ⟨#[1, 2, 3, 4, 5, 6]⟩
    | _ => putU32 .empty 0 ++ putU32 .empty 3
  let ok ← send fd #[b]
  log s!"header target={t} variant={v} sent={ok}"
  sleepMs (← g.below 1000)
  closeFd fd

def badHello (c : Ctx) (g : Fuzz.Gen) (t : Nat) : IO Unit := do
  let some fd ← connect (c.cfg.port + t) | return
  let some n ← nonce fd | closeFd fd; return
  let num := c.cfg.num
  let other := (t + 1 + (← g.below (num - 1))) % num
  let rkey ← g.bytes 32
  let dk ← c.deadKey g
  let v ← g.below 10
  let f ← match v with
    | 0 => pure (frame ("livebft-hellx-1".toUTF8 ++ (← g.bytes 40)) [← g.bytes 64])
    | 1 => pure (frame (c.hm t t n) [Crypto.signMessage rkey (c.hm t t n)])
    | 2 => pure (frame (c.hm (num + (← g.below 5)) t n) [← g.bytes 64])
    | 3 => pure (frame (c.hm other t n) [Crypto.signMessage rkey (c.hm other t n)])
    | 4 =>
      let (i, s) := dk.getD (other, rkey)
      pure (frame (c.hm i ((t + 1) % num) n) [Crypto.signMessage s (c.hm i ((t + 1) % num) n)])
    | 5 =>
      let (i, s) := dk.getD (other, rkey)
      let n' ← g.bytes 32
      pure (frame (c.hm i t n') [Crypto.signMessage s (c.hm i t n')])
    | 6 => pure (frame (c.hm other t n) [])
    | 7 =>
      let (i, s) := dk.getD (other, rkey)
      let sg := Crypto.signMessage s (c.hm i t n)
      pure (frame (c.hm i t n) [sg, sg])
    | 8 =>
      let (i, s) := dk.getD (other, rkey)
      pure (frame (c.hm i t n ++ ⟨#[0]⟩) [Crypto.signMessage s (c.hm i t n ++ ⟨#[0]⟩)])
    | _ =>
      let cap ← c.captured.get
      if cap.isEmpty then pure (frame (c.hm other t (← g.bytes 32)) [← g.bytes 64])
      else pure cap[← g.below cap.size]!
  let (m, sigs) ← byzMsg g num none
  let ok ← send fd #[f, frame m sigs]
  log s!"hello target={t} variant={v} sent={ok}"
  sleepMs (← g.below 1000)
  closeFd fd

def flood (c : Ctx) (g : Fuzz.Gen) (t : Nat) : IO Unit := do
  let m ← g.range 65 300
  let mut fds := #[]
  for _ in [0:m] do
    if let some fd ← connect (c.cfg.port + t) then
      if ← g.chance 1 5 then discard <| send fd #[← g.bytes (← g.below 30)]
      fds := fds.push fd
  log s!"flood target={t} conns={fds.size}"
  sleepMs (← g.range 1000 6000)
  for fd in fds do closeFd fd

def slowloris (c : Ctx) (g : Fuzz.Gen) (t : Nat) : IO Unit := do
  let some fd ← connect (c.cfg.port + t) | return
  let some n ← nonce fd | closeFd fd; return
  let other := (t + 1) % c.cfg.num
  let bytes ← if ← g.chance 1 2 then
      pure (frame (c.hm other t n) [← g.bytes 64])
    else pure (putU32 .empty (← g.pick #[100, 70000, maxFrame]) ++ (← g.bytes 4000))
  let every ← g.pick #[200, 500, 1000]
  log s!"slowloris target={t} every={every}ms"
  let t0 ← IO.monoMsNow
  let mut i := 0
  while i < bytes.size && (← IO.monoMsNow) < t0 + 12000 do
    unless ← send fd #[bytes.extract i (i + 1)] do break
    i := i + 1
    sleepMs every
  log s!"slowloris target={t} done bytes={i}"
  closeFd fd

def bigPending (c : Ctx) (g : Fuzz.Gen) (t : Nat) : IO Unit := do
  let some fd ← connect (c.cfg.port + t) | return
  discard <| nonce fd
  let size ← g.pick #[maxFrame, maxFrame / 2, 4 * 1024 * 1024]
  let body ← g.bytes (size - 4)
  let t0 ← IO.monoMsNow
  let ok ← send fd #[putU32 .empty size, putU32 .empty (size - 6), body]
  log s!"bigpending target={t} size={size} sent={ok} ms={(← IO.monoMsNow) - t0}"
  sleepMs 1000
  closeFd fd

def impersonate (c : Ctx) (g : Fuzz.Gen) (t : Nat) : IO Unit := do
  let some (d, seed) ← c.deadKey g | return
  let some fd ← connect (c.cfg.port + t) | return
  let some n ← nonce fd | closeFd fd; return
  let h := hello seed (c.rk d) (c.rk t) n
  unless ← send fd #[h] do closeFd fd; return
  let k ← g.range 1 200
  let mut sent := 0
  for _ in [0:k] do
    unless (← c.dead.get).contains d do break
    let (m, sigs) ← byzMsg g c.cfg.num (some seed)
    unless ← send fd #[frame m sigs] do break
    sent := sent + 1
    if ← g.chance 1 10 then sleepMs (← g.below 50)
  let v ← g.below 5
  if (← c.dead.get).contains d then
    match v with
    | 0 => discard <| send fd #[putU32 (putU32 .empty 10) 1000]
    | 1 => discard <| send fd #[putU32 .empty (maxFrame + 7)]
    | 2 => discard <| send fd #[h]
    | 3 =>
      if let some fd2 ← connect (c.cfg.port + t) then
        discard <| nonce fd2
        discard <| send fd2 #[h]
        sleepMs 300
        closeFd fd2
    | _ => sleepMs (← g.below 3000)
  log s!"impersonate as={d} target={t} frames={sent} end={v}"
  sleepMs (← g.below 500)
  closeFd fd

def listenRole (c : Ctx) (g : Fuzz.Gen) (d : Nat) (held : IO.Ref (List Nat)) :
    IO Unit := do
  let lfd ← try tcpListen false (ByteArray.mk #[0, 0, 0, 0]) (c.cfg.port + d).toUInt16 128
    catch e => log s!"listen as={d} failed: {e}"; return
  held.modify (d :: ·)
  log s!"listen as={d} port={c.cfg.port + d}"
  let conns ← IO.mkRef (#[] : Array UInt32)
  let acceptor ← IO.asTask (prio := .dedicated) do
    repeat
      let fd ← try tcpAccept lfd catch _ => break
      conns.modify (·.push fd)
      let noNonce ← g.chance 1 6
      unless noNonce do
        let n ← IO.getRandomBytes 32
        discard <| send fd #[n]
      log s!"listen as={d} accepted nonce={!noNonce}"
      if !noNonce && (← g.chance 1 2) then
        let _ ← IO.asTask (prio := .dedicated) do
          let b ← try tcpRecv fd .empty 0 4096 catch _ => pure .empty
          if b.size > 4 then c.captured.modify fun a => (a.push b).extract 0 16
  repeat
    sleepMs 50
    if !(← c.dead.get).contains d || (← IO.monoMsNow) > c.deadline then break
  try tcpShutdown lfd catch _ => pure ()
  try tcpClose lfd catch _ => pure ()
  let _ ← IO.wait acceptor
  for fd in ← conns.get do closeFd fd
  held.modify (·.filter (· != d))
  log s!"listen as={d} released conns={(← conns.get).size}"

def readSeeds (cfg : Cfg) : IO (Array (Option ByteArray)) := do
  if cfg.keys == "" then return Array.replicate cfg.num none
  (List.range cfg.num).toArray.mapM fun i => do
    try
      let t ← IO.FS.readFile s!"{cfg.keys}/node{i}.key"
      return Crypto.ofHex? (String.ofList (t.toList.filter (!·.isWhitespace)))
    catch _ => return none

def readRanks (cfg : Cfg) : IO (Array Nat) := do
  if cfg.keys == "" then return #[]
  let t ← IO.FS.readFile s!"{cfg.keys}/pub.json"
  let some arr := (Lean.Json.parse t >>= (·.getArr?)).toOption | return #[]
  let pubs := arr.filterMap fun j => (j.getStr?.toOption.bind Crypto.ofHex?)
  let book := (List.range pubs.size).toArray.map toString
  let (dir, _) ← directory book pubs
  return book.map fun a => (dir.entries.findIdx? (·.2 == a)).getD 0

def parseDead (s : String) : List Nat :=
  match (s.splitOn "\n").head?.map (·.splitOn " ") with
  | some ("dead" :: ids) => ids.filterMap (·.trimAscii.toString.toNat?)
  | _ => []

def churn (cfg : Cfg) (seeds : Array (Option ByteArray)) (ranks : Array Nat) :
    IO UInt32 := do
  let rk (i : Nat) : Nat := ranks[i]?.getD i
  let some seed := seeds[cfg.churnAs]?.join | log "churn: no key"; return 2
  let g ← Fuzz.Gen.new cfg.seed.toUInt64
  let t := cfg.churnTarget
  let t0 ← IO.monoMsNow
  let mut ok := 0
  for k in [0:cfg.churn] do
    let some fd ← connect (cfg.port + t) | sleepMs 10; continue
    let some n ← nonce fd | closeFd fd; continue
    let (m, sigs) ← byzMsg g cfg.num (some seed)
    let fs := if k % 2 == 0 then #[hello seed (rk cfg.churnAs) (rk t) n, frame m sigs]
      else #[hello seed (rk cfg.churnAs) (rk t) n]
    if ← send fd fs then ok := ok + 1
    closeFd fd
    if k % 5000 == 0 then log s!"churn {k} ok={ok} ms={(← IO.monoMsNow) - t0}"
  log s!"churn done {ok} ms={(← IO.monoMsNow) - t0}"
  return 0

def main (args : List String) : IO UInt32 := do
  let (cfg, _) ← Flags.parse "fuzznode byz" table args {}
  let seeds ← readSeeds cfg
  let ranks ← readRanks cfg
  if cfg.churn > 0 then return ← churn cfg seeds ranks
  let t0 ← IO.monoMsNow
  let c : Ctx := { cfg, seeds, ranks, dead := ← IO.mkRef [], captured := ← IO.mkRef #[],
                   active := ← IO.mkRef 0, deadline := t0 + cfg.time * 1000 }
  let g ← Fuzz.Gen.new (mix cfg.seed.toUInt64 0xb42)
  log s!"start num={cfg.num} port={cfg.port} keys={seeds.filter (·.isSome) |>.size}"
  let held ← IO.mkRef ([] : List Nat)
  let gl ← g.split
  let _ ← IO.asTask (prio := .dedicated) do
    let mut running : List Nat := []
    repeat
      if (← IO.monoMsNow) > c.deadline + 3000 then break
      let s ← try IO.FS.readFile cfg.control catch _ => pure ""
      let dead := parseDead s
      c.dead.modify fun _ => dead
      running := running.filter (← held.get).contains
      for d in dead do
        if !running.contains d && !(← held.get).contains d && (← gl.chance 1 2) then
          running := d :: running
          let g' ← gl.split
          let _ ← IO.asTask (listenRole c g' d held) (prio := .dedicated)
      let h ← held.get
      try IO.FS.writeFile (cfg.control ++ ".ack") s!"held {" ".intercalate (h.map toString)}\n"
      catch _ => pure ()
      sleepMs 100
  let attacks : Array (String × (Ctx → Fuzz.Gen → Nat → IO Unit)) := #[
    ("garbage", garbage), ("header", header), ("hello", badHello),
    ("hello", badHello), ("flood", flood), ("slowloris", slowloris),
    ("bigpending", bigPending), ("impersonate", impersonate),
    ("impersonate", impersonate), ("impersonate", impersonate)]
  while (← IO.monoMsNow) < c.deadline do
    sleepMs (← g.range 30 400)
    let live ← c.live
    if live.isEmpty then continue
    if (← c.active.get) ≥ 12 then continue
    let t := live[← g.below live.length]!
    let (name, act) ← g.pick attacks
    if name == "bigpending" && !(← g.chance 1 6) then continue
    if name == "flood" && !(← g.chance 1 2) then continue
    let g' ← g.split
    c.active.modify (· + 1)
    let _ ← IO.asTask (prio := .dedicated) do
      try act c g' t catch e => log s!"{name} target={t} error {e}"
      c.active.modify (· - 1)
  log "done"
  sleepMs 1500
  IO.Process.exit 0

end FuzzByz
