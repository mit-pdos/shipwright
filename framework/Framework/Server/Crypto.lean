namespace Server.Crypto

@[extern "livebft_sha512"]
opaque sha512 : @& ByteArray → ByteArray

@[extern "livebft_ed25519_keypair_from_seed"]
opaque ed25519PublicKey : @& ByteArray → ByteArray

@[extern "livebft_ed25519_sign"]
opaque ed25519Sign : @& ByteArray → @& ByteArray → ByteArray

@[extern "livebft_ed25519_verify"]
opaque ed25519Verify : @& ByteArray → @& ByteArray → @& ByteArray → Bool

opaque PreparedKeyImpl : NonemptyType
def PreparedKey : Type := PreparedKeyImpl.type
instance : Nonempty PreparedKey := PreparedKeyImpl.property

@[extern "livebft_ed25519_prepare"]
opaque ed25519Prepare : @& ByteArray → PreparedKey

@[extern "livebft_ed25519_verify_prepared"]
opaque ed25519VerifyPrepared : @& PreparedKey → @& ByteArray →
    @& ByteArray → Bool

@[extern "livebft_ed25519_sign_fast"]
opaque ed25519SignFast : @& ByteArray → @& ByteArray → @& ByteArray → ByteArray

axiom ed25519SignFast_verifies (seed d : ByteArray) (h : seed.size = 32) :
    (ed25519SignFast seed (ed25519PublicKey seed) d).size = 64 ∧
    ed25519VerifyPrepared (ed25519Prepare (ed25519PublicKey seed)) d
      (ed25519SignFast seed (ed25519PublicKey seed) d) = true

@[extern "livebft_md5"]
opaque md5 : @& ByteArray → ByteArray

@[extern "livebft_hmac"]
opaque hmac : UInt8 → @& ByteArray → @& ByteArray → ByteArray

opaque RsaKeyImpl : NonemptyType
def RsaKey : Type := RsaKeyImpl.type
instance : Nonempty RsaKey := RsaKeyImpl.property

@[extern "livebft_rsa_priv"]
opaque rsaPriv : @& ByteArray → RsaKey

@[extern "livebft_rsa_pub"]
opaque rsaPub : @& ByteArray → RsaKey

@[extern "livebft_rsa_valid"]
opaque rsaValid : @& RsaKey → Bool

@[extern "livebft_rsa_sign_sha1"]
opaque rsaSignSha1 : @& RsaKey → @& ByteArray → ByteArray

@[extern "livebft_rsa_verify_sha1"]
opaque rsaVerifySha1 : @& RsaKey → @& ByteArray → @& ByteArray → Bool

@[extern "livebft_dh_shared_dec"]
opaque dhSharedDec : @& ByteArray → @& ByteArray → ByteArray

def toHex (b : ByteArray) : String :=
  let d := "0123456789abcdef".toList.toArray
  b.foldl (init := "") fun s x =>
    (s.push d[x.toNat / 16]!).push d[x.toNat % 16]!

def hexDigit? (c : Char) : Option Nat :=
  let n := c.toNat
  if '0'.toNat ≤ n ∧ n ≤ '9'.toNat then some (n - '0'.toNat)
  else if 'a'.toNat ≤ n ∧ n ≤ 'f'.toNat then some (n - 'a'.toNat + 10)
  else if 'A'.toNat ≤ n ∧ n ≤ 'F'.toNat then some (n - 'A'.toNat + 10)
  else none

def ofHex? (s : String) : Option ByteArray := Id.run do
  let cs := s.toList.toArray
  if cs.size % 2 != 0 then return none
  let mut out := ByteArray.empty
  for i in [0:cs.size / 2] do
    match hexDigit? cs[2 * i]!, hexDigit? cs[2 * i + 1]! with
    | some h, some l => out := out.push (h * 16 + l).toUInt8
    | _, _ => return none
  return some out

def signMessage (seed msg : ByteArray) : ByteArray :=
  ed25519Sign seed (sha512 msg)

def verifyMessage (pub msg sig : ByteArray) : Bool :=
  ed25519Verify pub (sha512 msg) sig

end Server.Crypto
