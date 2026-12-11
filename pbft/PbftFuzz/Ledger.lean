import Server.Apps
import FrameworkFuzz.Gen

namespace PbftFuzz.Ledger

open Server Fuzz

def lexLt (a b : ByteArray) : Bool := Id.run do
  let n := min a.size b.size
  for i in [0:n] do
    if a.get! i < b.get! i then return true
    if b.get! i < a.get! i then return false
  return a.size < b.size

structure Model where
  bal : Std.HashMap ByteArray UInt64 := {}

def Model.lookup (m : Model) (k : ByteArray) : UInt64 := m.bal.getD k 0

def Model.pay (m : Model) (src dest : ByteArray) (amt : UInt64) : Model × Bool :=
  let sb := m.lookup src
  if amt > sb then (m, false)
  else
    let m1 : Model := ⟨m.bal.insert src (sb - amt)⟩
    (⟨m1.bal.insert dest (m1.lookup dest + amt)⟩, true)

def Model.entries (m : Model) : Array (ByteArray × UInt64) :=
  m.bal.toArray.qsort (fun x y => lexLt x.1 y.1)

def showKey (k : ByteArray) : String := showBytes k 12

def checkMap (bal : Balances) (m : Model) (what : String) : IO Unit := do
  let got := bal.arr
  let want := m.entries
  check (got.size == want.size) fun _ =>
    s!"{what}: {got.size} accounts, the model {want.size}"
  for i in [0:got.size] do
    let (k, v) := got[i]!
    let (k', v') := want[i]!
    check (k.bytes == k' && v == v') fun _ =>
      s!"{what}: entry {i} is {showKey k.bytes}={v}, the model's \
        {showKey k'}={v'}"
  match decodeBalances (encodeBalances bal) with
  | some b => check (b.arr.toList.map (fun (k, v) => (k.bytes.toList, v)) ==
        got.toList.map (fun (k, v) => (k.bytes.toList, v))) fun _ =>
      s!"{what}: the encoding decodes to another map"
  | none => fail s!"{what}: the encoding does not decode"

@[noinline] def exec (bal : Balances) (src : ByteArray) (tx : Transaction) :
    IO (Balances × Receipt) :=
  pure (executePayment default bal ⟨src⟩ 0 tx)

@[noinline] def execAt (bal : Balances) (src : ByteArray) (rank : Nat)
    (tx : Transaction) : IO (Balances × Receipt) :=
  pure (executePaymentAt default bal rank ⟨src⟩ 0 tx)

def iter (g : Gen) (budget : Nat) (many : Bool) : IO (Nat × Nat) := do
  let mut keys : Array ByteArray := #[]
  let base ← g.bytes 40
  for _ in [0:← g.range 1 24] do keys := keys.push (← g.bytes 32)
  for _ in [0:← g.range 0 12] do
    let k := base.extract 0 (← g.below 41)
    if k.size > 0 && (← g.chance 1 3) then
      let j ← g.below k.size
      keys := keys.push (k.set! j (← g.pick #[0, 1, 127, 128, 254, 255]).toUInt8)
    else keys := keys.push k
  let nacc ← if many then g.range 2000 20000 else g.below 65
  let amount : IO UInt64 := do
    match ← g.below 6 with
    | 0 => pure 0
    | 1 => pure (← g.pick #[1, 2, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFE,
                            0x8000000000000000, 0x7FFFFFFFFFFFFFFF])
    | 2 => pure (← g.u64)
    | _ => pure (← g.below 1000).toUInt64
  let mut bal : Balances := {}
  let mut m : Model := {}
  for i in [0:nacc] do
    let k ← if i < keys.size && (← g.chance 1 2) then pure keys[i]!
      else if many then pure ((← g.bytes 24) ++ ByteArray.mk #[(i % 256).toUInt8])
      else g.bytes (← g.pick #[0, 1, 2, 31, 32, 33])
    let a ← amount
    bal := bal.insert ⟨k⟩ a
    m := ⟨m.bal.insert k a⟩
    if many && i % 997 == 0 then
      keys := keys.push k
  checkMap bal m "initial balances"
  let nops ← if many then g.range 200 2000 else g.range 1 600
  let mut slow := 0
  let mut worst := 0
  let mut stale := 0
  for op in [0:nops] do
    let src ← if ← g.chance 1 8 then g.bytes 32 else g.pick keys
    let dest ← match ← g.below 8 with
      | 0 => g.bytes (← g.size 64)
      | 1 => pure src
      | _ => g.pick keys
    let sb := m.lookup src
    let amt ← match ← g.below 6 with
      | 0 => pure sb
      | 1 => pure (sb + 1)
      | 2 => pure (sb - 1)
      | _ => amount
    let tx : Transaction ← if ← g.chance 1 6 then pure .read
      else pure (.pay ⟨dest⟩ amt)
    match decodeTransaction (encodeTransaction tx) with
    | some tx' => check (tx' == tx) fun _ => s!"op {op}: a transaction decodes to another"
    | none => fail s!"op {op}: a transaction does not decode"
    let t0 ← IO.monoMsNow
    let at? := (bal.arr.findIdx? fun (k, _) => k.bytes == src)
    let hint : Option Nat ← match ← g.below 7 with
      | 0 => pure none
      | 1 | 2 => pure (some (at?.getD (← g.below (bal.arr.size + 1))))
      | 3 => pure (some (at?.getD 0 + 1))
      | 4 => pure (some stale)
      | 5 => pure (some (bal.arr.size + (← g.below 3)))
      | _ => pure (some (← g.below (bal.arr.size + 1)))
    if let some i := at? then stale := i
    let (bal', r) ← match hint with
      | none => exec bal src tx
      | some i => execAt bal src i tx
    let sz := bal'.arr.size
    let t1 ← IO.monoMsNow
    let dt := t1 - t0
    if dt > worst then worst := dt
    if dt > budget then slow := slow + 1
    check (dt ≤ budget) fun _ =>
      s!"op {op}: {dt} ms over {sz} accounts (budget {budget})"
    match tx with
    | .read =>
      check (r == .status (m.lookup src)) fun _ =>
        s!"op {op}: read of {showKey src}: {r}, the model Status({m.lookup src})"
    | .pay dest amt =>
      let (m', ok) := m.pay src dest.bytes amt
      check (r == .processed ok) fun _ =>
        s!"op {op}: pay {amt} from {showKey src} ({sb}) to {showKey dest.bytes}: \
          {r}, the model Processed({ok})"
      m := m'
    bal := bal'
    if op % 50 == 0 || (← g.chance 1 20) then checkMap bal m s!"after op {op}"
  checkMap bal m "the end"
  return (bal.arr.size, worst)

def run (seed time budget : Nat) : IO UInt32 := do
  let deadline := (← IO.monoMsNow) + time * 1000
  let mut i := 0
  let mut worst := 0
  let mut most := 0
  while (← IO.monoMsNow) < deadline do
    let g ← Gen.new (mixSeed seed.toUInt64 i)
    let many ← g.chance 1 10
    try
      let (n, w) ← iter g budget many
      if w > worst then worst := w
      if n > most then most := n
    catch e =>
      IO.eprintln s!"FAIL ledger seed={seed} iteration={i} many={many}: {e}"
      return 1
    i := i + 1
  IO.eprintln s!"ok ledger seed={seed} iterations={i} most accounts {most} \
    slowest op {worst} ms"
  return 0

end PbftFuzz.Ledger
