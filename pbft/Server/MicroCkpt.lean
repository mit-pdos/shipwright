import Lib4.Pbft3.LogManagerImplementation
import Lib4.Pbft3.ReplicatedLogServiceImplementation

open Runtime (Future)
open NodeRuntime (Verifier)

namespace MicroCkpt

open CheckpointCodec (Record)

def oldDecodeRecords (data : Runtime.Message) : Option (List Record) :=
  if h : data.size < 1 then
    none
  else if data[0]'(by omega) = 0 then
    some []
  else if data[0]'(by omega) ≠ 1 then
    none
  else
    let r1 := StreamCodec.decodeNat (data.drop 1)
    let src := r1.1
    let data1 := r1.2
    let r2 := StreamCodec.decodeNat data1
    let rawlen := r2.1
    let data2 := r2.2
    if rawlen > data2.size ∨ data2.size ≥ data.size then
      none
    else
      let raw := data2.take rawlen
      let r3 := StreamCodec.decodeNat (data2.drop rawlen)
      let siglen := r3.1
      let data3 := r3.2
      if hs : siglen > data3.size ∨ data3.size ≥ data.size then
        none
      else
        let rest := oldDecodeRecords (data3.drop siglen)
        if rest.isNone then
          none
        else
          some ([{ src := src, raw := raw, sig := data3.take siglen }] ++
              rest.get!)
termination_by data.size
decreasing_by
  simp +zetaDelta only [ByteArray.size_drop] at *
  omega

open LogManagerImplementation (stateOf) in
open CoreImplementation (allHold) in
def oldCheckStable (codec : Codec.Bytes LogManagerAPI.Message) (verify : Verifier)
    (size : Nat) (num : Nat)
    (cert : Runtime.Message) : RuntimeLibrary.FutureOption Runtime.Message :=
  if num = 0 then
    (fun () => if cert = ByteArray.empty then some ByteArray.empty else none)
  else
    let orecs := oldDecodeRecords cert
    match orecs with
    | none => RuntimeLibrary.futureNone
    | some recs =>
      if !Quorum.supermajority size (CheckpointCodec.voters recs).card then
        RuntimeLibrary.futureNone
      else
        let checks := Dafny.Seq.gen recs.length (fun i : Fin recs.length =>
          let r := recs[i]
          let om := codec.dec r.raw
          if r.src ≥ size then
            RuntimeLibrary.futureFalse
          else
            match om with
            | some (.rawCheckpoint cnum _) =>
              if cnum ≠
                  num then RuntimeLibrary.futureFalse else
                            verify r.src r.raw r.sig
            | _ => RuntimeLibrary.futureFalse)
        let agreed := CheckpointCodec.agreed size recs 0
        fun () =>
          if agreed.isSome &&
              allHold checks () then some (stateOf codec agreed.get!) else none

def oldCheckWithin (checkEpoch : EpochMultiviewAPI.CheckEpochQ)
    (checkCheckpoint : CoreAPI.CheckCheckpointQ) : LogAPI.CheckEpochQ :=
  fun (epoch : Nat) (pf : ProtocolDefinitions.ViewProof) =>
    let p := RuntimeLibrary.unpackPair pf
    match p with
    | none => RuntimeLibrary.futureFalse
    | some pv =>
      let (num, cert) := StreamCodec.decodeNat pv.2
      let f1 := checkEpoch epoch pv.1
      let f2 := checkCheckpoint num cert
      fun () => f1 () && (f2 ()).isSome

end MicroCkpt

open MicroCkpt
open CheckpointCodec (Record)

def bytesOf (n seed : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for j in [0:n] do b := b.push ((j * 131 + seed * 7 + 3) % 251).toUInt8
  return b

def codec : Codec.Bytes LogManagerAPI.Message := LogManagerImplementation.leafCodec

def verify : Verifier := fun src msg sig =>
  { force := fun _ => hash msg != 0 || hash sig != 0 || src == 1000000 }

@[noinline] def bench (label : String) (iters : Nat) (f : Nat → Nat) : IO Unit := do
  let mut acc := 0
  for i in [0:iters / 10 + 1] do acc := acc + f i
  let t0 ← IO.monoNanosNow
  for i in [0:iters] do acc := acc + f i
  let t1 ← IO.monoNanosNow
  let us := (t1 - t0).toFloat / iters.toFloat / 1000.0
  IO.println s!"{label}: {(us * 100).round / 100} us/op  (check {acc % 997})"

def optLen (o : Option (List Record)) : Nat := (o.map (·.length)).getD 0
def optSize (o : Option ByteArray) : Nat := (o.map (·.size)).getD 0

def main (args : List String) : IO Unit := do
  let iters := (args.head? >>= String.toNat?).getD 200
  let S := ((args.drop 1).head? >>= String.toNat?).getD 20000
  let R := ((args.drop 2).head? >>= String.toNat?).getD 5
  let mode := ((args.drop 3).head?).getD "all"
  let size := 7
  let num := 448
  let state := bytesOf S 5
  let raw := codec.enc (.rawCheckpoint num state)
  let recs : List Record := (List.range R).map fun i =>
    { src := i, raw := raw, sig := bytesOf 64 (100 + i) }
  let cert := CheckpointCodec.encodeRecords recs
  let certs := #[cert, (cert.extract 0 cert.size), (cert.extract 0 cert.size)]
  let ecert := bytesOf 600 9
  let pfs := certs.map fun c => ReplicatedLogServiceImplementation.payCert ecert num c
  IO.println s!"S={S} R={R}: raw {raw.size} B, certificate {cert.size} B, proof field {pfs[0]!.size} B"
  let checkEpoch : EpochMultiviewAPI.CheckEpochQ := fun _ _ => { force := fun _ => true }
  let run (m : String) := mode == "all" || mode == m
  if run "dec-old" then
    bench "decodeRecords old (drop)" iters fun i => optLen (oldDecodeRecords certs[i % 3]!)
  if run "dec-new" then
    bench "decodeRecords new (in place)" iters fun i => optLen (CheckpointCodec.decodeRecords certs[i % 3]!)
  if run "ck-old" then
    bench "checkStable old (drop decode), forced" iters fun i =>
      optSize ((oldCheckStable codec verify size num certs[i % 3]!) ())
  if run "ck-new" then
    bench "checkStable new (in place), forced" iters fun i =>
      optSize ((LogManagerImplementation.checkStable codec verify size num certs[i % 3]!) ())
  if run "within-old" then
    bench "pp check old: checkWithin old + checkStable old, forced" iters fun i =>
      ((oldCheckWithin checkEpoch (oldCheckStable codec verify size) 1 pfs[i % 3]!) ()).toNat
  if run "within-new" then
    bench "pp check fix 1: checkWithin new + checkStable new, forced" iters fun i =>
      ((ReplicatedLogServiceImplementation.checkWithin checkEpoch
        (LogManagerImplementation.checkStable codec verify size) 1 pfs[i % 3]!) ()).toNat
