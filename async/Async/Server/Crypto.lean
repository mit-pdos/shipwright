import Framework.Server.Crypto

namespace Async.Server.Crypto

open _root_.Server.Crypto (sha512)

def thresholdSeed : ByteArray := "livebft-threshold-master-seed-01".toUTF8

@[extern "livebft_tsig_share_secret"]
opaque tsigShareSecret : @& ByteArray → @& Nat → @& Nat → @& Nat → ByteArray

@[extern "livebft_tsig_group_key"]
opaque tsigGroupKey : @& ByteArray → @& Nat → @& Nat → ByteArray

@[extern "livebft_tsig_public_key"]
opaque tsigPublicKey : @& ByteArray → ByteArray

@[extern "livebft_tsig_sign"]
opaque tsigSign : @& ByteArray → @& ByteArray → ByteArray

opaque PreparedShareKeyImpl : NonemptyType
def PreparedShareKey : Type := PreparedShareKeyImpl.type
instance : Nonempty PreparedShareKey := PreparedShareKeyImpl.property

@[extern "livebft_tsig_prepare"]
opaque tsigPrepare : @& ByteArray → PreparedShareKey

instance : Inhabited PreparedShareKey := ⟨tsigPrepare .empty⟩

@[extern "livebft_tsig_verify_prepared"]
opaque tsigVerifyPrepared : @& PreparedShareKey → @& ByteArray →
    @& ByteArray → Bool

@[extern "livebft_tsig_combine"]
opaque tsigCombine : @& Nat → @& Array Nat → @& Array ByteArray → ByteArray

def signShareMessage (sk msg : ByteArray) : ByteArray :=
  tsigSign sk (sha512 msg)

def verifyShareMessage (key : PreparedShareKey) (msg s : ByteArray) : Bool :=
  tsigVerifyPrepared key (sha512 msg) s

end Async.Server.Crypto
