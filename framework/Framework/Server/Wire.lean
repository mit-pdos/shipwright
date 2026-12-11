import Framework.Server.Bytes

namespace Server.Wire

def maxFrame : Nat := 1 <<< 25
def maxSigs : Nat := 256

structure Packet where
  msg : ByteArray
  sigs : List ByteArray

instance : ToString Packet where
  toString p := s!"\{{p.msg.toList} {p.sigs.map (·.toList)}}"

def encodeFrame (tx : Packet) : Except String ByteArray := do
  let mut size := 4 + tx.msg.size + 2
  for sig in tx.sigs do
    if sig.size > 65535 then throw s!"a signature of {sig.size} bytes"
    size := size + 2 + sig.size
  if size > maxFrame then
    throw s!"frame of {size} bytes, over the limit of {maxFrame}"
  if tx.sigs.length > maxSigs then
    throw s!"{tx.sigs.length} signatures, over the limit of {maxSigs}"
  let mut frame := ByteArray.emptyWithCapacity (4 + size)
  frame := putU32 frame size
  frame := putU32 frame tx.msg.size
  frame := frame ++ tx.msg
  frame := putU16 frame tx.sigs.length
  for sig in tx.sigs do
    frame := putU16 frame sig.size
    frame := frame ++ sig
  return frame

def parseFrame (body : ByteArray) : Except String Packet := do
  let mut pos := 0
  let split (pos n : Nat) : Except String Nat :=
    if body.size - pos < n then
      .error s!"a field of {n} bytes with {body.size - pos} left in the frame"
    else .ok (pos + n)
  let p ← split pos 4
  let mlen := getBE body pos 4
  pos := p
  let p ← split pos mlen
  let msg := body.extract pos p
  pos := p
  let p ← split pos 2
  let nsigs := getBE body pos 2
  pos := p
  if nsigs >
      maxSigs then throw s!"{nsigs} signatures, over the limit of {maxSigs}"
  let mut sigs := #[]
  for _ in [0:nsigs] do
    let p ← split pos 2
    let slen := getBE body pos 2
    pos := p
    let p ← split pos slen
    sigs := sigs.push (body.extract pos p)
    pos := p
  if pos != body.size then
    throw s!"{body.size - pos} bytes left over at the end of the frame"
  return { msg, sigs := sigs.toList }

end Server.Wire
