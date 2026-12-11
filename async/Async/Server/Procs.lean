import Framework.Server.Procs
import Framework.Dafny.Map
import Async.Server.Crypto
import Mathlib.Data.Finset.Sort

namespace Async.Server.Procs

open _root_.Server.Procs (Pending Pool Bytes)
open VerifyMemo (Memo)

structure ThresholdKeys where
  secret : ByteArray
  pubs : Array ByteArray
  group : ByteArray
  threshold : Nat

abbrev ShareKeys := Array Crypto.PreparedShareKey

def checkShareWith (pub : Crypto.PreparedShareKey) (msg s : ByteArray) : Bool :=
  s.size == 48 && Crypto.tsigVerifyPrepared pub
    (_root_.Server.Crypto.sha512 msg) s

def checkShare (keys : ShareKeys) : VerifyMemo.Check := fun i msg s =>
  match keys[i]? with
  | some pub => checkShareWith pub msg s
  | none => false

def checkThreshold (group : Crypto.PreparedShareKey) : VerifyMemo.Check :=
  fun _ msg ts => checkShareWith group msg ts

def thresholdId : Nat := 0

structure SignedShare (sk : ByteArray) where
  digest : ByteArray
  sig : Pending ByteArray
  sound : sig.val = Crypto.tsigSign sk digest

structure TProcs where
  tkeys : ThresholdKeys
  sharekeys : ShareKeys
  groupkey : Crypto.PreparedShareKey
  pool : Pool
  sharecache : IO.Ref (Memo Bytes (SignedShare tkeys.secret))
  shareverifycache : IO.Ref (VerifyMemo.Cache (Pending Bool) Pending.val
    (checkShare sharekeys))
  thresholdcache : IO.Ref (VerifyMemo.Cache (Pending Bool) Pending.val
    (checkThreshold groupkey))

def TProcs.new (tkeys : ThresholdKeys) (pool : Pool) : IO TProcs := do
  return { tkeys, sharekeys := tkeys.pubs.map Crypto.tsigPrepare,
           groupkey := Crypto.tsigPrepare tkeys.group, pool,
           sharecache := ← IO.mkRef {}, shareverifycache := ← IO.mkRef {},
           thresholdcache := ← IO.mkRef {} }

def TProcs.signShare (p : TProcs) (msg : ByteArray) :
    IO (Pending ByteArray) := do
  let digest := _root_.Server.Crypto.sha512 msg
  let key : Bytes := ⟨digest⟩
  let hit ← p.sharecache.modifyGet fun m0 => m0.get? key
  if let some e := hit then return e.sig
  let sk := p.tkeys.secret
  let ⟨sig, h⟩ ← p.pool.start fun () => Crypto.tsigSign sk digest
  let signed : SignedShare p.tkeys.secret := ⟨digest, sig, h⟩
  p.sharecache.modify (·.insert key signed)
  return sig

def TProcs.verifyShare (p : TProcs) (i : Nat) (msg s : ByteArray) :
    BaseIO {r : Pending Bool // r.val = checkShare p.sharekeys i msg s} := do
  match hk : p.sharekeys[i]? with
  | none => return ⟨.ready false, by simp [Pending.val, checkShare, hk]⟩
  | some pub =>
  let cached ← p.shareverifycache.modifyGet fun c0 =>
    match hl : c0.lookup i msg s with
    | (some r, c) =>
      (some (⟨r, VerifyMemo.Cache.lookup_sound _ (by rw [hl])⟩ :
        {r : Pending Bool // r.val = checkShare p.sharekeys i msg s}), c)
    | (none, c) => (none, c)
  if let some r := cached then return r
  let ⟨res, hr⟩ ← p.pool.start fun () => checkShareWith pub msg s
  have h : res.val = checkShare p.sharekeys i msg s := by
    simp [hr, checkShare, hk]
  p.shareverifycache.modify (·.insert ⟨i, msg, s, res, h⟩)
  return ⟨res, h⟩

def TProcs.verifyThreshold (p : TProcs) (msg ts : ByteArray) :
    BaseIO {r : Pending Bool //
      r.val = checkThreshold p.groupkey thresholdId msg ts} := do
  let cached ← p.thresholdcache.modifyGet fun c0 =>
    match hl : c0.lookup thresholdId msg ts with
    | (some r, c) =>
      (some (⟨r, VerifyMemo.Cache.lookup_sound _ (by rw [hl])⟩ :
        {r : Pending Bool //
          r.val = checkThreshold p.groupkey thresholdId msg ts}), c)
    | (none, c) => (none, c)
  if let some r := cached then return r
  let ⟨res, hr⟩ ← p.pool.start fun () => checkShareWith p.groupkey msg ts
  have h : res.val = checkThreshold p.groupkey thresholdId msg ts := by
    simp [hr, checkThreshold]
  p.thresholdcache.modify (·.insert ⟨thresholdId, msg, ts, res, h⟩)
  return ⟨res, h⟩

def TProcs.combine (p : TProcs) (msg : ByteArray)
    (shares : Dafny.Map Nat ByteArray) : BaseIO (Option ByteArray) := do
  let t := p.tkeys.threshold
  let mut started : Array (Nat × ByteArray × Pending Bool) := #[]
  for i in shares.keys.sort (· ≤ ·) do
    if let some s := shares.get? i then
      let ⟨r, _⟩ ← p.verifyShare i msg s
      started := started.push (i, s, r)
  p.pool.flush
  let mut ids : Array Nat := #[]
  let mut ss : Array ByteArray := #[]
  for (i, s, r) in started do
    if ids.size ≥ t then break
    if ← r.wait then
      ids := ids.push i
      ss := ss.push s
  if ids.size < t then return none
  let ts := Crypto.tsigCombine t ids ss
  return if ts.isEmpty then none else some ts

unsafe def signShareImpl (p : TProcs) (msg : ByteArray) : Pending ByteArray :=
  unsafeBaseIO do
    match ← (p.signShare msg).toBaseIO with
    | .ok s => pure s
    | .error _ => pure (.ready .empty)

unsafe def verifyShareImpl (p : TProcs) (i : Nat) (msg s : ByteArray) :
    Pending Bool :=
  unsafeBaseIO do return (← p.verifyShare i msg s).1

unsafe def verifyThresholdImpl (p : TProcs) (msg ts : ByteArray) :
    Pending Bool :=
  unsafeBaseIO do return (← p.verifyThreshold msg ts).1

unsafe def combineImpl (p : TProcs) (msg : ByteArray)
    (shares : Dafny.Map Nat ByteArray) : Option ByteArray :=
  unsafeBaseIO (p.combine msg shares)

@[implemented_by signShareImpl]
opaque signSharePure (p : TProcs) (msg : ByteArray) : Pending ByteArray

@[implemented_by verifyShareImpl]
opaque verifySharePure (p : TProcs) (i : Nat) (msg s : ByteArray) : Pending Bool

@[implemented_by verifyThresholdImpl]
opaque verifyThresholdPure (p : TProcs) (msg ts : ByteArray) : Pending Bool

@[implemented_by combineImpl]
opaque combinePure (p : TProcs) (msg : ByteArray)
    (shares : Dafny.Map Nat ByteArray) : Option ByteArray

end Async.Server.Procs
