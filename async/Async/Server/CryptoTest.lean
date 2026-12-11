import Async.Server.Bridge

namespace AsyncCryptoTest

open Async.Server.Crypto
open _root_.Server.Crypto (sha512 toHex)

def check (what : String) (ok : Bool) : IO Unit :=
  unless ok do throw <| IO.userError s!"FAILED: {what}"

def thresholdMain : IO Unit := do
  let seed := thresholdSeed
  check "master seed length" (seed.size == 32)
  let mut verified := 0
  let mut combined := 0
  for n in [4, 7, 10] do
    let f := (n - 1) / 3
    let t := n - f
    let sks := (Array.range n).map (tsigShareSecret seed t n ·)
    let pubs := sks.map tsigPublicKey
    for i in [0:n] do
      check s!"share secret {n}/{i} length" (sks[i]!.size == 32)
      check s!"share public {n}/{i} length" (pubs[i]!.size == 96)
      check s!"share secrets {n}/{i} distinct"
          ((Array.range i).all fun j => sks[j]! != sks[i]!)
    let group := tsigGroupKey seed t n
    check s!"group key {n} length" (group.size == 96)
    check s!"group key {n} is no share key" (pubs.all (· != group))
    IO.println s!"group key ({t} of {n}): {toHex group}"
    let keys := pubs.map tsigPrepare
    let gkey := tsigPrepare group
    for r in [0:20] do
      let msg := s!"threshold message {r}".toUTF8
      let digest := sha512 msg
      let other := sha512 s!"threshold message {r}!".toUTF8
      let shares := sks.map (tsigSign · digest)
      for i in [0:n] do
        let s := shares[i]!
        check s!"share {n}/{i}/{r} length" (s.size == 48)
        check s!"share {n}/{i}/{r} verifies"
            (tsigVerifyPrepared keys[i]! digest s)
        check s!"share {n}/{i}/{r} by message"
            (verifyShareMessage keys[i]! msg (signShareMessage sks[i]! msg) &&
              signShareMessage sks[i]! msg == s)
        check s!"share {n}/{i}/{r} other key"
            (!tsigVerifyPrepared keys[(i + 1) % n]! digest s)
        check s!"share {n}/{i}/{r} other digest"
            (!tsigVerifyPrepared keys[i]! other s)
        check s!"share {n}/{i}/{r} not under group"
            (!tsigVerifyPrepared gkey digest s)
        let b := (i + r) % 384
        let flipped :=
          s.set! (b / 8) (s.get! (b / 8) ^^^ (1 <<< (b % 8)).toUInt8)
        check s!"share {n}/{i}/{r} bit {b} flipped"
            (!tsigVerifyPrepared keys[i]! digest flipped)
        check s!"share {n}/{i}/{r} 47 bytes"
            (!tsigVerifyPrepared keys[i]! digest (s.extract 0 47))
        verified := verified + 7
      let ids0 := Array.range t
      let of (ids : Array Nat) : Array ByteArray := ids.map (shares[·]!)
      let ts := tsigCombine t ids0 (of ids0)
      check s!"combined {n}/{r} length" (ts.size == 48)
      check s!"combined {n}/{r} verifies" (tsigVerifyPrepared gkey digest ts)
      check s!"combined {n}/{r} by message" (verifyShareMessage gkey msg ts)
      check s!"combined {n}/{r} other digest"
          (!tsigVerifyPrepared gkey other ts)
      check s!"combined {n}/{r} not under a share key"
          (keys.all fun k => !tsigVerifyPrepared k digest ts)
      for k in [1:n] do
        let ids := (Array.range t).map fun j => (j + k) % n
        check s!"combined {n}/{r} rotation {k} same bytes"
            (tsigCombine t ids (of ids) == ts)
        combined := combined + 1
      check s!"combined {n}/{r} reversed same bytes"
          (tsigCombine t ids0.reverse (of ids0.reverse) == ts)
      check s!"combined {n}/{r} extra shares same bytes"
          (tsigCombine t (Array.range n) (of (Array.range n)) == ts)
      let fewer := ids0.extract 0 (t - 1)
      check s!"combined {n}/{r} fewer than t refused"
          (tsigCombine t fewer (of fewer)).isEmpty
      check s!"combined {n}/{r} t = 0 refused"
          (tsigCombine 0 ids0 (of ids0)).isEmpty
      check s!"combined {n}/{r} duplicate id refused"
          (tsigCombine t (ids0.set! 1 0) (of (ids0.set! 1 0))).isEmpty
      check s!"combined {n}/{r} sizes differ refused"
          (tsigCombine t ids0 (of fewer)).isEmpty
      check s!"combined {n}/{r} short share refused"
          (tsigCombine t ids0
            ((of ids0).set! 0 (shares[0]!.extract 0 47))).isEmpty
      let s0 := shares[0]!
      let bad := tsigCombine t ids0
        ((of ids0).set! 0 (s0.set! 10 (s0.get! 10 ^^^ 1)))
      check s!"combined {n}/{r} tampered share"
          (bad.isEmpty || !tsigVerifyPrepared gkey digest bad)
      let wrongT := tsigCombine (t - 1) fewer (of fewer)
      check s!"combined {n}/{r} t-1 shares do not verify"
          (wrongT.size == 48 && !tsigVerifyPrepared gkey digest wrongT)
      let mixed := (of ids0).set! 0 (tsigSign sks[0]! other)
      let wrongMsg := tsigCombine t ids0 mixed
      check s!"combined {n}/{r} a share of another digest does not verify"
          (wrongMsg.size == 48 && !tsigVerifyPrepared gkey digest wrongMsg)
      combined := combined + 2
    check s!"short group key {n}"
        (!tsigVerifyPrepared (tsigPrepare (group.extract 0 95))
          (sha512 .empty) (tsigSign sks[0]! (sha512 .empty)))
    let garbage := (sha512 "key".toUTF8 ++ sha512 "key2".toUTF8).extract 0 96
    check s!"garbage group key {n}"
        (!tsigVerifyPrepared (tsigPrepare garbage) (sha512 .empty)
          (tsigSign sks[0]! (sha512 .empty)))
  check "t = 0 refused" (tsigShareSecret seed 0 4 0).isEmpty
  check "t > n refused" (tsigShareSecret seed 5 4 0).isEmpty
  check "i ≥ n refused" (tsigShareSecret seed 3 4 4).isEmpty
  check "short seed refused" (tsigShareSecret (seed.extract 0 31) 3 4 0).isEmpty
  check "group key of a bad setup empty" (tsigGroupKey seed 5 4).isEmpty
  check "key of the zero scalar empty"
      (tsigPublicKey (ByteArray.mk (Array.replicate 32 0))).isEmpty
  check "key of a short secret empty"
      (tsigPublicKey ((tsigShareSecret seed 3 4 0).extract 0 31)).isEmpty
  let shortSk := (tsigShareSecret seed 3 4 0).extract 0 31
  check "share under a short secret empty"
      (tsigSign shortSk (sha512 .empty)).isEmpty
  check "setups differ by t"
      (tsigShareSecret seed 3 4 0 != tsigShareSecret seed 2 4 0)
  IO.println s!"threshold: {verified} share verifications and {combined} \
    combinations as expected"

def procsMain : IO Unit := do
  let seed := thresholdSeed
  let mut cases := 0
  for threads in [0, 2] do
    let pool ← _root_.Server.Procs.Pool.new threads
    for n in [4, 7] do
      let f := (n - 1) / 3
      let t := n - f
      let sks := (Array.range n).map (tsigShareSecret seed t n ·)
      let tkeys : Async.Server.Procs.ThresholdKeys :=
        { secret := sks[0]!, pubs := sks.map tsigPublicKey,
          group := tsigGroupKey seed t n, threshold := t }
      let p ← Async.Server.Procs.TProcs.new tkeys pool
      for r in [0:5] do
        let msg := s!"procs message {r}".toUTF8
        let digest := sha512 msg
        let shares := sks.map (tsigSign · digest)
        let s0 := shares[0]!
        let tampered := s0.set! 10 (s0.get! 10 ^^^ 1)
        let mapOf (l : List (Nat × ByteArray)) : Dafny.Map Nat ByteArray :=
          l.foldl (fun m (i, s) => m.insert i s) ∅
        let of (ids : List Nat) := mapOf (ids.map fun i => (i, shares[i]!))
        let ids0 := List.range t
        let ts := tsigCombine t ids0.toArray (ids0.toArray.map (shares[·]!))
        let ts1 := tsigCombine t (List.range' 1 t).toArray
          ((List.range' 1 t).toArray.map (shares[·]!))
        let tag := s!"procs {threads}/{n}/{r}"
        check s!"{tag} t shares" ((← p.combine msg (of ids0)) == some ts)
        check s!"{tag} n shares"
            ((← p.combine msg (of (List.range n))) == some ts)
        check s!"{tag} t with one tampered refused"
          ((← p.combine msg ((of ids0).insert 0 tampered)) == none)
        check s!"{tag} n with one tampered"
          ((← p.combine msg ((of (List.range n)).insert 0 tampered)) == some
              ts1)
        check s!"{tag} t - 1 refused"
          ((← p.combine msg (of (List.range (t - 1)))) == none)
        check s!"{tag} an id with no node does not count"
          ((← p.combine msg ((of (List.range' 1 (t - 1))).insert n s0)) == none)
        check s!"{tag} a bad share replaced by a good one"
          ((← p.combine msg (((of ids0).insert 0 tampered).insert 0 s0)) == some
              ts)
        cases := cases + 7
  IO.println s!"procs: {cases} combinations as expected"

def keyedMain : IO Unit := do
  let seed := thresholdSeed
  let mut cases := 0
  for n in [4, 7] do
    let f := (n - 1) / 3
    let t := n - f
    let entries := (Array.range n).map fun i =>
      ((⟨sha512 s!"key{i}".toUTF8⟩ : Runtime.PublicKey), s!"node{i}")
    let some dir := Runtime.Directory.Indexed.ofEntries? entries
      | throw <| IO.userError "FAILED: directory"
    let sks := (Array.range n).map (tsigShareSecret seed t n ·)
    let tkeys := Async.Server.Bridge.thresholdKeys n 0
    check s!"keyed {n} thresholdKeys" (tkeys.threshold == t &&
      tkeys.secret == sks[0]! && tkeys.pubs == sks.map tsigPublicKey)
    let pool ← _root_.Server.Procs.Pool.new 0
    let tp ← Async.Server.Procs.TProcs.new tkeys pool
    let th := Async.Server.Bridge.threshold tp dir
    let stranger : Runtime.PublicKey := ⟨sha512 "stranger".toUTF8⟩
    for r in [0:5] do
      let msg := s!"keyed message {r}".toUTF8
      let shares := sks.map (signShareMessage · msg)
      for i in [0:n] do
        let k := dir.key! i
        check s!"keyed {n}/{r}/{i} verifies at its key"
          (th.verifyShare k msg shares[i]! ())
        check s!"keyed {n}/{r}/{i} not at another's"
          (!th.verifyShare (dir.key! ((i + 1) % n)) msg shares[i]! ())
        check s!"keyed {n}/{r}/{i} not at a stranger's"
          (!th.verifyShare stranger msg shares[i]! ())
        cases := cases + 3
      let byKey (ids : List Nat) : Dafny.Map Runtime.PublicKey ByteArray :=
        ids.foldl (fun m i => m.insert (dir.key! i) shares[i]!) ∅
      let ids0 := List.range t
      let ts := tsigCombine t ids0.toArray (ids0.toArray.map (shares[·]!))
      check s!"keyed {n}/{r} all n"
          (th.combine msg (byKey (List.range n)) == some ts)
      check s!"keyed {n}/{r} t" (th.combine msg (byKey ids0) == some ts)
      check s!"keyed {n}/{r} t - 1 and a stranger's refused"
        (th.combine msg ((byKey (List.range (t - 1))).insert stranger
          shares[t - 1]!) == none)
      check s!"keyed {n}/{r} combination verifies"
        (th.verifyThreshold msg ts ())
      check s!"keyed {n}/{r} tampered combination refused"
        (!th.verifyThreshold msg (ts.set! 10 (ts.get! 10 ^^^ 1)) ())
      check s!"keyed {n}/{r} own share made by signShare"
        (_root_.Server.Procs.force (th.signShare msg) == shares[0]!)
      cases := cases + 6
  IO.println s!"keyed: {cases} checks as expected"

end AsyncCryptoTest

def main : IO Unit := do
  AsyncCryptoTest.thresholdMain
  AsyncCryptoTest.procsMain
  AsyncCryptoTest.keyedMain
  IO.println "asynccryptotest: ok"
  (← IO.getStdout).flush
  IO.Process.exit 0
