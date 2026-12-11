import Framework.Server.Wire

namespace FuzzUnit

open Server.Wire (Packet)

def beBytes (n x : Nat) : List UInt8 :=
  (List.range n).map fun i => ((x / 256 ^ (n - 1 - i)) % 256).toUInt8

instance : Inhabited Packet := ⟨⟨.empty, []⟩⟩

def ofList (l : List UInt8) : ByteArray := ⟨l.toArray⟩

def rdBE (b : ByteArray) (i : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => rdBE b i n * 256 + (b.get! (i + n)).toNat

def refMaxFrame : Nat := 33554432
def refMaxSigs : Nat := 256

def packetEq (a b : Packet) : Bool :=
  a.msg == b.msg && a.sigs.length == b.sigs.length &&
    (a.sigs.zip b.sigs).all fun (x, y) => x == y

def bodyLen (p : Packet) : Nat :=
  4 + p.msg.size + 2 + (p.sigs.map (2 + ·.size)).foldl (· + ·) 0

def encodable (p : Packet) : Bool :=
  p.sigs.all (·.size ≤ 65535) && bodyLen p ≤ refMaxFrame &&
    p.sigs.length ≤ refMaxSigs

def refEncode (p : Packet) : ByteArray := Id.run do
  let mut out := ofList (beBytes 4 (bodyLen p) ++ beBytes 4 p.msg.size)
  out := out ++ p.msg
  out := out ++ ofList (beBytes 2 p.sigs.length)
  for s in p.sigs do
    out := out ++ ofList (beBytes 2 s.size) ++ s
  return out

def refParse (body : ByteArray) : Option Packet := do
  let n := body.size
  let need (pos k : Nat) : Option Unit := if pos + k ≤ n then some () else none
  need 0 4
  let mlen := rdBE body 0 4
  need 4 mlen
  let msg := body.extract 4 (4 + mlen)
  let mut pos := 4 + mlen
  need pos 2
  let nsigs := rdBE body pos 2
  pos := pos + 2
  if nsigs > refMaxSigs then none
  let mut sigs : Array ByteArray := #[]
  for _ in [0:nsigs] do
    need pos 2
    let slen := rdBE body pos 2
    pos := pos + 2
    need pos slen
    sigs := sigs.push (body.extract pos (pos + slen))
    pos := pos + slen
  if pos != n then none
  return { msg, sigs := sigs.toList }

partial def refFrames (s : ByteArray) (pos : Nat) (acc : Array Packet) :
    Array Packet × Option Nat :=
  if s.size < pos + 4 then (acc, some pos)
  else
    let size := rdBE s pos 4
    if size > refMaxFrame then (acc, none)
    else if s.size < pos + 4 + size then (acc, some pos)
    else match refParse (s.extract (pos + 4) (pos + 4 + size)) with
      | none => (acc, none)
      | some p => refFrames s (pos + 4 + size) (acc.push p)

end FuzzUnit
