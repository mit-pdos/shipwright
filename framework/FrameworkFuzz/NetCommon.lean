import FrameworkFuzz.Harness
import Framework.Server.Node

namespace Fuzz.Net

open Server Server.Net Server.Wire

def loopback : ByteArray := ⟨#[127, 0, 0, 1]⟩

def mkKeys (n : Nat) : IO (Array ByteArray × Array ByteArray) := do
  let mut seeds := #[]
  for _ in [0:n] do seeds := seeds.push (← IO.getRandomBytes 32)
  return (seeds, seeds.map Crypto.ed25519PublicKey)

def freePort (lo hi : Nat) : IO Nat := do
  let pid ← IO.Process.getPID
  let span := hi + 1 - lo
  for k in [0:span] do
    let p := lo + (pid.toNat * 7 + k) % span
    match ← (tcpListen false ⟨#[0, 0, 0, 0]⟩ p.toUInt16 1).toBaseIO with
    | .ok fd => tcpClose fd; return p
    | .error _ => pure ()
  fail s!"no free port in [{lo}, {hi}]"

def fnv (b : ByteArray) (upto : Nat := b.size) : UInt64 := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  for i in [0:upto] do
    h := (h ^^^ (b.get! i).toUInt64) * 0x100000001b3
  return h

def rngBytes (r : Rng) (n : Nat) : ByteArray × Rng := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  let mut r := r
  let mut i := 0
  while i < n do
    let (w, r') := r.next
    r := r'
    for j in [0:8] do
      if i + j < n then out := out.push (w >>> (8 * j).toUInt64).toUInt8
    i := i + 8
  return (out, r)

def rngBelow (r : Rng) (n : Nat) : Nat × Rng :=
  let (w, r) := r.next
  (if n == 0 then 0 else w.toNat % n, r)

def payloadSize (r : Rng) : Nat × Rng :=
  let (k, r) := rngBelow r 32
  if k < 20 then rngBelow r 200
  else if k < 29 then rngBelow r 20000
  else if k < 31 then rngBelow r 70000
  else rngBelow r 300000

def mkMsg (tag : String) (uid seq extra : Nat) : ByteArray := Id.run do
  let r : Rng := ⟨mixSeed (uid.toUInt64 * 0x9E3779B97F4A7C15 + 17) seq⟩
  let (n, r) := payloadSize r
  let (payload, _) := rngBytes r n
  let mut m := tag.toUTF8
  m := putU64 m uid
  m := putU64 m seq
  m := putU64 m extra
  m := putU32 m n
  m := m ++ payload
  return putU64 m (fnv m).toNat

def readMsg (tag : String) (m : ByteArray) : Option (Nat × Nat × Nat) :=
  let t := tag.toUTF8
  if m.size < t.size + 36 || m.extract 0 t.size != t then none
  else
    let n := getBE m (t.size + 24) 4
    if m.size != t.size + 28 + n + 8 then none
    else if getBE m (m.size - 8) 8 != (fnv m (m.size - 8)).toNat then none
    else some (getBE m t.size 8, getBE m (t.size + 8) 8, getBE m (t.size + 16) 8)

def mkJunkSigs (uid seq : Nat) : List ByteArray := Id.run do
  let mut r : Rng := ⟨mixSeed (uid.toUInt64 + 0xABCDEF) (seq + 7)⟩
  let (k, r1) := rngBelow r 4
  r := r1
  let mut out := []
  for _ in [0:k] do
    let (c, r2) := rngBelow r 3
    let (l, r3) := rngBelow r2 100
    let len := if c == 0 then l else 64
    let (b, r4) := rngBytes r3 len
    r := r4
    out := out ++ [b]
  return out

def sendChunked (g : Gen) (fd : UInt32) (bytes : ByteArray) (byByte := false)
    (sleepy := true) : IO Bool := do
  let cuts ← if byByte then pure (Array.replicate bytes.size 1)
    else g.chunks bytes.size
  let mut off := 0
  for c in cuts do
    match ← (tcpSend fd #[bytes.extract off (off + c)]).toBaseIO with
    | .ok () => pure ()
    | .error _ => return false
    off := off + c
    if sleepy then
      if ← g.chance 1 6 then IO.sleep (← g.below 3).toUInt32
  return true

structure EofWatch where
  at? : IO.Ref (Option Nat)
  bytes : IO.Ref Nat
  task : Task (Except IO.Error Unit)

partial def watchEof (fd : UInt32) : IO EofWatch := do
  let at? ← IO.mkRef none
  let bytes ← IO.mkRef 0
  let rec go : IO Unit := do
    match ← (tcpRecv fd .empty 0 65536).toBaseIO with
    | .ok b =>
      if b.size == 0 then
        let now ← IO.monoMsNow
        at?.modify fun _ => some now
      else
        bytes.modify (· + b.size)
        go
    | .error _ =>
      let now ← IO.monoMsNow
      at?.modify fun _ => some now
  let task ← spawn go
  return { at?, bytes, task }

def EofWatch.ended (w : EofWatch) : IO Bool := return (← w.at?.get).isSome

def closeWatched (fd : UInt32) (w : EofWatch) : IO Unit := do
  tcpShutdown fd
  discard <| IO.wait w.task
  tcpClose fd

def rssMiB : IO Nat := do
  let s ← IO.FS.readFile "/proc/self/statm"
  match s.splitOn " " with
  | _ :: rss :: _ => return (rss.toNat?.getD 0) * 4 / 1024
  | _ => return 0

def threadCount : IO Nat := do
  let s ← IO.FS.readFile "/proc/self/status"
  for l in s.splitOn "\n" do
    if l.startsWith "Threads:" then
      return ((l.drop 8).trimAscii.toString.toNat?).getD 0
  return 0

def fdCount : IO Nat := do
  return (← System.FilePath.readDir "/proc/self/fd").size

partial def recvExact (fd : UInt32) (buf : ByteArray) (n : Nat) :
    IO (Option ByteArray) := do
  let want := buf.size + n
  let rec go (b : ByteArray) : IO (Option ByteArray) := do
    if b.size ≥ want then return some b
    match ← (tcpRecv fd .empty 0 (want - b.size).toUSize).toBaseIO with
    | .ok more => if more.size == 0 then return none else go (b ++ more)
    | .error _ => return none
  go buf

def localPort (fd : UInt32) : IO String := do
  try
    let pid ← IO.Process.getPID
    let out ← IO.Process.output { cmd := "readlink", args := #[s!"/proc/{pid}/fd/{fd}"] }
    let ino := ((out.stdout.trimAscii.toString.drop 8).takeWhile (· != ']')).toString
    let tcp ← IO.FS.readFile "/proc/net/tcp"
    for l in tcp.splitOn "\n" do
      let ws := (l.splitOn " ").filter (· != "")
      if ws.length > 9 && ws[9]! == ino then
        let addr := ws[1]!
        match addr.splitOn ":" with
        | [_, p] =>
          let n := p.foldl (fun acc c =>
            acc * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 55)) 0
          return toString n
        | _ => pure ()
    return s!"?(ino {ino})"
  catch _ => return "?"

end Fuzz.Net
