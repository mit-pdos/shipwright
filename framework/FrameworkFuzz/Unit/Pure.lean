import FrameworkFuzz.Harness
import FrameworkFuzz.Unit.Ref
import Framework.Server.Net
import Framework.Server.Crypto

namespace FuzzUnit

open Fuzz Server

def genNat (g : Gen) : BaseIO Nat := do
  match ← g.below 6 with
  | 0 => g.pick #[0, 1, 255, 256, 65535, 65536, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 64 - 1,
                  2 ^ 64, 2 ^ 70 + 5]
  | 1 => return (← g.u64).toNat * 2 ^ 64 + (← g.u64).toNat
  | 2 => g.below 70000
  | _ => return (← g.u64).toNat

def checkPut (g : Gen) : IO Unit := do
  let pre ← g.bytes (← g.size 20)
  let x ← genNat g
  for (n, f) in [(2, putU16), (4, putU32), (8, putU64)] do
    let b := f pre x
    check (b.size == pre.size + n) fun _ => s!"putU{8*n}: size {b.size}"
    check (b.extract 0 pre.size == pre) fun _ => s!"putU{8*n}: prefix changed"
    check (b.extract pre.size b.size == ofList (beBytes n x)) fun _ =>
      s!"putU{8*n} {x}: bytes {showBytes (b.extract pre.size b.size)}"
    check (getBE b pre.size n == x % 2 ^ (8 * n)) fun _ =>
      s!"getBE ∘ putU{8*n} {x} = {getBE b pre.size n}"
  let b ← g.bytes (← g.size 40)
  if b.size > 0 then
    let off ← g.below b.size
    let len ← g.below (b.size - off + 1)
    check (getBE b off len == rdBE b off len) fun _ => "getBE vs reference"

def refGetBytes (d : ByteArray) : Option (ByteArray × ByteArray) :=
  if d.size < 8 then none
  else
    let n := rdBE d 0 8
    if 8 + n ≤ d.size then some (d.extract 8 (8 + n), d.extract (8 + n) d.size)
    else none

def checkBytes (g : Gen) : IO Unit := do
  let pre ← g.bytes (← g.size 10)
  let x ← g.bytes (← g.size 300)
  let rest ← g.bytes (← g.size 30)
  let enc := putBytes pre x
  check (enc == pre ++ ofList (beBytes 8 x.size) ++ x) fun _ => "putBytes bytes"
  match getBytes (enc.extract pre.size enc.size ++ rest) with
  | some (a, r) => check (a == x && r == rest) fun _ => "getBytes ∘ putBytes"
  | none => fail "getBytes refused putBytes's"
  let mut d ← g.bytes (← g.size 40)
  if ← g.chance 1 2 then
    d := ofList (beBytes 8 (← g.pick #[0, 1, x.size, x.size + 1, x.size - 1,
      2 ^ 63, 2 ^ 64 - 1, 2 ^ 64 - 8])) ++ x
    if ← g.chance 1 3 then d := d.extract 0 (← g.below (d.size + 1))
  let real := getBytes d
  let ref := refGetBytes d
  check (real.map (fun (a, b) => (a.toList, b.toList)) ==
      ref.map (fun (a, b) => (a.toList, b.toList))) fun _ =>
    s!"getBytes {showBytes d}: {real.isSome} vs reference {ref.isSome}"

def refUnwritten (frames : Array ByteArray) (w : Nat) : Array ByteArray :=
  Id.run do
  let mut off := 0
  let mut out := #[]
  for f in frames do
    if off + f.size > w then
      let from_ := if w > off then w - off else 0
      out := out.push (f.extract from_ f.size)
    off := off + f.size
  return out.filter (·.size > 0)

def checkUnwritten (g : Gen) : IO Unit := do
  let n ← g.below 6
  let mut frames := #[]
  for _ in [0:n] do frames := frames.push (← g.bytes (← g.size 40))
  let total := frames.foldl (· + ·.size) 0
  let w ← match ← g.below 4 with
    | 0 => g.pick #[0, total, total + 1, total + 100]
    | _ => g.below (total + 2)
  let real := Server.Net.unwritten frames w
  let ref := refUnwritten frames w
  check (real.filter (·.size > 0) == ref) fun _ =>
    s!"unwritten {frames.map (·.size)} {w}: {real.map (·.size)} vs \
      {ref.map (·.size)}"
  check (real.all (·.size > 0)) fun _ =>
    s!"unwritten kept an empty frame: {frames.map (·.size)} {w}"

def goSplit (s : String) : Option (String × String) := do
  let cs := s.toList.toArray
  let some i := (List.range cs.size).reverse.find? (cs[·]! == ':') | none
  let mut j := 0
  let mut k := 0
  let mut host := ""
  if cs[0]! == '[' then
    let some e := (List.range cs.size).find? (cs[·]! == ']') | none
    if e + 1 == cs.size then none
    else if e + 1 != i then none
    host := String.ofList (cs.extract 1 e).toList
    j := 1
    k := e + 1
  else
    host := String.ofList (cs.extract 0 i).toList
    if host.contains ':' then none
  if (cs.extract j cs.size).contains '[' then none
  if (cs.extract k cs.size).contains ']' then none
  return (host, String.ofList (cs.extract (i + 1) cs.size).toList)

def genStr (g : Gen) (alpha : Array Char) (n : Nat) : BaseIO String := do
  let mut s := ""
  for _ in [0:n] do s := s.push (← g.pick alpha)
  return s

def checkHostPort (g : Gen) : IO Unit := do
  let host ← genStr g #['a', 'b', '1', '.', ':', ':', 'f'] (← g.size 12)
  let port ← genStr g #['0', '1', '9'] (← g.size 6)
  let j := Server.Net.joinHostPort host port
  match Server.Net.splitHostPort j with
  | .ok hp => check (hp == (host, port)) fun _ =>
      s!"splitHostPort (joinHostPort {host} {port}) = {hp}"
  | .error e => fail s!"splitHostPort refused joinHostPort {host} {port} = {j}: {e}"
  check (goSplit j == some (host, port)) fun _ => s!"go model: {j}"

def checkHex (g : Gen) : IO Unit := do
  let b ← g.bytes (← g.size 80)
  let h := Crypto.toHex b
  check (h.length == 2 * b.size) fun _ => "toHex length"
  check (h.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) fun _ =>
    s!"toHex not lowercase hex: {h}"
  check (Crypto.ofHex? h == some b) fun _ => s!"ofHex? ∘ toHex on {h}"
  check (Crypto.ofHex? h.toUpper == some b) fun _ => s!"ofHex? upper {h}"
  let s ← genStr g #['0', '9', 'a', 'f', 'A', 'F', 'g', 'G', 'x', ' ', 'é', '/',
    ':', '@', '`'] (← g.size 12)
  let hexd (c : Char) : Option Nat :=
    "0123456789abcdef".toList.idxOf? c.toLower
  let ref : Option ByteArray := do
    let cs := s.toList
    if cs.length % 2 != 0 then none
    let ds ← cs.mapM hexd
    let rec pairs : List Nat → List UInt8
      | a :: b :: r => (a * 16 + b).toUInt8 :: pairs r
      | _ => []
    return ofList (pairs ds)
  check (Crypto.ofHex? s == ref) fun _ =>
    s!"ofHex? {s.quote}: {(Crypto.ofHex? s).map showBytes} vs {ref.map showBytes}"

def pureIter (g : Gen) (_ : Nat) : IO Unit := do
  for _ in [0:20] do
    checkPut g
    checkBytes g
    checkUnwritten g
    checkHostPort g
    checkHex g

def pureTarget : Target where
  name := "pure"
  doc := "putU*/getBE, putBytes/getBytes, unwritten, split/joinHostPort, \
    toHex/ofHex? against reference models"
  run := pureIter
  iters := 2000

def hostportGoIter (g : Gen) (_ : Nat) : IO Unit := do
  for _ in [0:50] do
    let s ← genStr g #['a', '1', ':', '[', ']'] (← g.size 9)
    let real := (Server.Net.splitHostPort s).toOption
    let ref := goSplit s
    let tolerated := real.isSome && ref.isNone
    check (real == ref || tolerated) fun _ =>
      s!"splitHostPort {s.quote} = {real} but Go's = {ref}"

def hostportGoTarget : Target where
  name := "hostport-go"
  doc := "splitHostPort vs Go's net.SplitHostPort on random strings \
    (informational divergences)"
  run := hostportGoIter
  iters := 1000

end FuzzUnit
