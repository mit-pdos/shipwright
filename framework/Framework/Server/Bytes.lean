namespace Server

def putU64 (b : ByteArray) (x : Nat) : ByteArray :=
  (List.range 8).foldl (fun b i => b.push ((x >>> (8 * (7 - i))) % 256).toUInt8)
    b

def putU32 (b : ByteArray) (x : Nat) : ByteArray :=
  (List.range 4).foldl (fun b i => b.push ((x >>> (8 * (3 - i))) % 256).toUInt8)
    b

def putU16 (b : ByteArray) (x : Nat) : ByteArray :=
  (b.push ((x >>> 8) % 256).toUInt8).push (x % 256).toUInt8

def getBE (b : ByteArray) (off len : Nat) : Nat :=
  (List.range len).foldl (fun acc i => acc * 256 + (b.get! (off + i)).toNat) 0

def getBEImpl (b : ByteArray) (off len : Nat) : Nat := go 0 0
where
  go (i acc : Nat) : Nat :=
    if i < len then go (i + 1) (acc * 256 + (b.get! (off + i)).toNat) else acc
  termination_by len - i

theorem getBEImpl_go (b : ByteArray) (off len : Nat) (i acc : Nat) :
    getBEImpl.go b off len i acc =
      (List.range' i (len - i)).foldl
        (fun acc i => acc * 256 + (b.get! (off + i)).toNat) acc := by
  induction h : len - i generalizing i acc with
  | zero =>
    unfold getBEImpl.go; simp [show ¬ i < len by omega]
  | succ n ih =>
    unfold getBEImpl.go
    simp only [show i < len by omega, ite_true]
    rw [ih (i + 1) _ (by omega), List.range'_succ]
    rfl

@[csimp] theorem getBE_eq_impl : @getBE = @getBEImpl := by
  funext b off len
  simp [getBE, getBEImpl, getBEImpl_go, List.range_eq_range']

def putBytes (buf b : ByteArray) : ByteArray := putU64 buf b.size ++ b

def getBytes (data : ByteArray) : Option (ByteArray × ByteArray) :=
  if data.size < 8 then none
  else
    let n := getBE data 0 8
    if n > data.size - 8 then none
    else some (data.extract 8 (8 + n), data.extract (8 + n) data.size)

def zeroBytes (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    b := b.push 0
  return b

end Server
