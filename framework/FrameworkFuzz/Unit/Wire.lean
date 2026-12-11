import FrameworkFuzz.Harness
import FrameworkFuzz.Unit.Ref

namespace FuzzUnit

open Fuzz Server.Wire

def cheapBytes (g : Gen) (n : Nat) : BaseIO ByteArray := do
  if n ≤ 4096 then return ← g.bytes n
  let head ← g.bytes 64
  let mut out := ByteArray.emptyWithCapacity n
  for i in [0:n] do out := out.push head[i % 64]!
  return out

def genSigSize (g : Gen) : BaseIO Nat := do
  match ← g.below 20 with
  | 0 => g.pick #[65534, 65535, 65536, 65537, 70000]
  | 1 | 2 | 3 => g.size 300
  | _ => g.pick #[64, 64, 64, 0, 1, 63, 65]

def genSigCount (g : Gen) : BaseIO Nat := do
  match ← g.below 12 with
  | 0 => g.pick #[255, 256, 257, 258, 300]
  | 1 => g.below 260
  | _ => g.below 5

def genPacket (g : Gen) (bigOk : Bool := true) : BaseIO Packet := do
  let k ← g.below 400
  if bigOk && k == 0 then
    let nsig ← g.below 4
    let sigs ← (List.range nsig).mapM fun _ => g.bytes 64
    let d ← g.range 0 4
    let fixed := 4 + 2 + nsig * 66
    let m := refMaxFrame + d - 2 - fixed
    return { msg := ← cheapBytes g m, sigs }
  if bigOk && k == 1 then
    let n ← g.pick #[255, 256, 257]
    let s ← cheapBytes g (← g.pick #[65000, 65535])
    return { msg := ← g.bytes 3, sigs := List.replicate n s }
  let n ← genSigCount g
  let mut sigs := #[]
  let mut big := 0
  for _ in [0:n] do
    let s ← genSigSize g
    let s := if s > 300 && big > 2 then 64 else s
    if s > 300 then big := big + 1
    sigs := sigs.push (← cheapBytes g s)
  let m ← g.size 70000
  return { msg := ← cheapBytes g m, sigs := sigs.toList }

def setByte (b : ByteArray) (i : Nat) (f : UInt8 → UInt8) : ByteArray :=
  if i < b.size then b.set! i (f b[i]!) else b

def setBE (b : ByteArray) (i n x : Nat) : ByteArray := Id.run do
  let mut b := b
  let bs := beBytes n x
  for j in [0:n] do b := setByte b (i + j) fun _ => bs[j]!
  return b

def fieldPositions (p : Packet) : List (Nat × Nat) := Id.run do
  let mut out := [(0, 4)]
  let mut pos := 4 + p.msg.size
  out := (pos, 2) :: out
  pos := pos + 2
  for s in p.sigs do
    out := (pos, 2) :: out
    pos := pos + 2 + s.size
  return out

def mutate (g : Gen) (p : Packet) (body : ByteArray) : BaseIO ByteArray := do
  let fields := (fieldPositions p).toArray
  let mut b := body
  for _ in [0:← g.range 1 3] do
    match ← g.below 8 with
    | 0 =>
      let (i, n) ← g.pick fields
      let j ← g.below n
      let bit ← g.below 8
      b := setByte b (i + j) (· ^^^ (1 <<< bit.toUInt8))
    | 1 =>
      let (i, n) ← g.pick fields
      let cur := rdBE b i n
      let v ← g.pick #[cur + 1, cur - 1, cur + 2, 0, 256, 257, 255,
        2 ^ (8 * n) - 1, ← g.below (2 ^ (8 * n))]
      b := setBE b i n v
    | 2 => b := b.extract 0 (← g.below (b.size + 1))
    | 3 => b := b ++ (← g.bytes (← g.range 1 10))
    | 4 =>
      if b.size > 0 then
        let i ← g.below b.size
        b := setByte b i fun _ => 0
    | 5 =>
      if b.size > 0 then
        let i ← g.below b.size
        let v ← g.u64
        b := setByte b i fun _ => v.toUInt8
    | 6 => b := ← g.bytes (← g.size 300)
    | _ =>
      if b.size > 0 then
        let i ← g.below b.size
        b := b.extract 0 i ++ b.extract (i + 1) b.size
  return b

def showResult : Except String Packet → String
  | .ok p => s!"ok msg={p.msg.size}B sigs={p.sigs.map (·.size)}"
  | .error e => s!"error {e}"

def agreeParse (body : ByteArray) (what : String) : IO Unit := do
  let real := parseFrame body
  let ref := refParse body
  match real, ref with
  | .ok a, some b =>
    check (packetEq a b) fun _ =>
      s!"{what}: parseFrame and the reference disagree on the packet of body \
        {showBytes body}: {showResult real} vs {showResult (.ok b)}"
  | .error _, none => pure ()
  | _, _ =>
    fail s!"{what}: parseFrame {showResult real}, reference \
      {if ref.isSome then "accepts" else "rejects"}, body {showBytes body 64}"

def wireIter (g : Gen) (_ : Nat) : IO Unit := do
  let p ← genPacket g
  let ok := encodable p
  match encodeFrame p with
  | .error e =>
    check (!ok) fun _ =>
      s!"encodeFrame refused an encodable packet (body {bodyLen p}, \
        {p.sigs.length} sigs, max sig {(p.sigs.map (·.size)).foldl max 0}): {e}"
  | .ok frame =>
    check ok fun _ =>
      s!"encodeFrame accepted a packet the spec refuses: body {bodyLen p}, \
        {p.sigs.length} sigs, max sig {(p.sigs.map (·.size)).foldl max 0}"
    let want := refEncode p
    check (frame == want) fun _ =>
      s!"encodeFrame's bytes differ from the format's: {showBytes frame 64} vs \
        {showBytes want 64}"
    check (rdBE frame 0 4 == frame.size - 4) fun _ => "size field wrong"
    let body := frame.extract 4 frame.size
    match parseFrame body with
    | .ok q => check (packetEq p q) fun _ => "parseFrame ∘ encodeFrame ≠ id"
    | .error e => fail s!"parseFrame refused encodeFrame's frame: {e}"
    match refParse body with
    | some q => check (packetEq p q) fun _ => "reference parse ≠ packet"
    | none => fail "the reference refused encodeFrame's frame"
  for _ in [0:8] do
    let q ← genPacket g (bigOk := false)
    if encodable q then
      let body := (refEncode q).extract 4 (refEncode q).size
      agreeParse (← mutate g q body) "mutated"

def wireTarget : Target where
  name := "wire"
  doc := "encodeFrame vs the format's validity and bytes; parseFrame and a \
    reference parser on round trips and mutated bodies"
  run := wireIter
  iters := 2000

end FuzzUnit
