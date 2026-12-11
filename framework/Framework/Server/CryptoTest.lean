import Framework.Server.Crypto

open Server.Crypto

def testSeed (id : Nat) : ByteArray :=
  (sha512 s!"cryptotest seed {id}".toUTF8).extract 0 32

def hex (b : ByteArray) : String := toHex b

def check (what : String) (ok : Bool) : IO Unit :=
  unless ok do throw <| IO.userError s!"FAILED: {what}"

def opensslMain : IO Unit := do
  let msg := "hello".toUTF8
  check "sha512 length" ((sha512 msg).size == 64)
  check "sha512 abc" (hex (sha512 "abc".toUTF8) ==
    "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a" ++
    "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f")
  for id in [0, 1] do
    let seed := testSeed id
    let pub := ed25519PublicKey seed
    check s!"pub {id} length" (pub.size == 32)
    check s!"hex {id} round trip" (ofHex? (hex seed) == some seed)
    check s!"hex {id} upper case" (ofHex? (hex pub).toUpper == some pub)
    IO.println s!"pub {id}: {hex pub}"
    let sig := signMessage seed msg
    check s!"sig {id} length" (sig.size == 64)
    IO.println s!"sig {id} hello: {hex sig}"
    check s!"verify {id}" (verifyMessage pub msg sig)
    let flipped := sig.set! 0 (sig.get! 0 ^^^ 1)
    check s!"flipped {id} rejected" (!verifyMessage pub msg flipped)
    check s!"63-byte {id} rejected" (!verifyMessage pub msg (sig.extract 0 63))
    check s!"other message {id} rejected"
        (!verifyMessage pub "hellp".toUTF8 sig)
  check "odd hex rejected" (ofHex? "abc" == none)
  check "non-hex rejected" (ofHex? "zz" == none)
  IO.println "OK"

def addL (sig : ByteArray) (k : Nat) : ByteArray := Id.run do
  let l : Array Nat :=
    #[0xed, 0xd3, 0xf5, 0x5c, 0x1a, 0x63, 0x12, 0x58, 0xd6, 0x9c,
    0xf7, 0xa2, 0xde, 0xf9, 0xde, 0x14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0x10]
  let mut out := sig
  let mut c := 0
  for i in [0:32] do
    let v := (sig.get! (32 + i)).toNat + k * l[i]! + c
    out := out.set! (32 + i) (v % 256).toUInt8
    c := v / 256
  return if c == 0 then out else sig

instance : Inhabited PreparedKey := ⟨ed25519Prepare .empty⟩

def donnaMain : IO Unit := do
  let n := 10
  let seeds := (List.range n).toArray.map testSeed
  let pubs := seeds.map ed25519PublicKey
  let keys := pubs.map ed25519Prepare
  let mut cases : Array (Nat × ByteArray × ByteArray × String) := #[]
  let mut signed := 0
  for r in [0:200] do
    let id := r % n
    let digest := sha512 s!"message {r}".toUTF8
    let sig := ed25519Sign seeds[id]! digest
    check s!"donna sign {r}"
        (ed25519SignFast seeds[id]! pubs[id]! digest == sig)
    signed := signed + 1
    cases := cases.push (id, digest, sig, "valid")
    cases := cases.push ((id + 1) % n, digest, sig, "other key")
    cases :=
        cases.push (id, sha512 s!"message {r}!".toUTF8, sig, "other message")
    cases := cases.push (id, digest, sig.extract 0 63, "63 bytes")
    cases := cases.push (id, digest, sig.push 0, "65 bytes")
    cases := cases.push (id, digest, .empty, "empty")
    cases := cases.push (id, digest.extract 0 32, sig, "short message")
    for k in [1:16] do
      cases := cases.push (id, digest, addL sig k, s!"s + {k}L")
    for b in [0:512] do
      if b % 37 == r % 37 then
        cases := cases.push (id, digest, sig.set! (b / 8)
          (sig.get! (b / 8) ^^^ (1 <<< (b % 8)).toUInt8), s!"bit {b} flipped")
  let mut badKeys : Array (PreparedKey × ByteArray) := #[]
  for r in [0:64] do
    let pub := pubs[r % n]!
    badKeys := badKeys.push (ed25519Prepare
      (pub.set! (r % 32) (pub.get! (r % 32) ^^^ (1 <<< (r % 8)).toUInt8)),
      pub.set! (r % 32) (pub.get! (r % 32) ^^^ (1 <<< (r % 8)).toUInt8))
    let garbage := sha512 s!"key {r}".toUTF8 |>.extract 0 32
    badKeys := badKeys.push (ed25519Prepare garbage, garbage)
  let mut accepted := 0
  for (id, d, s, what) in cases do
    let ref := ed25519Verify pubs[id]! d s
    if ref then accepted := accepted + 1
    check s!"prepared verify: {what}"
        (ed25519VerifyPrepared keys[id]! d s == ref)
  for h : j in [0:badKeys.size] do
    let (k, pub) := badKeys[j]
    let (_, d, s, _) := cases[j % cases.size]!
    check s!"bad key {j}" (ed25519VerifyPrepared k d s == ed25519Verify pub d s)
  check "short key"
      (!ed25519VerifyPrepared (ed25519Prepare (pubs[0]!.extract 0 31))
      cases[0]!.2.1 cases[0]!.2.2.1)
  IO.println
      s!"donna: {signed} signatures OpenSSL's bytes; {cases.size + badKeys.size + 1} verifications ({accepted} valid) agree with OpenSSL"

def main : IO Unit := do
  opensslMain
  donnaMain
