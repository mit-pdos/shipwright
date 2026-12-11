import FrameworkFuzz.Unit.Jobs
import Framework.Server.Node

namespace FuzzUnit

open Fuzz Server Server.Procs

def modelVerify (pubs : Array ByteArray) (i : Option Nat) (msg sig : ByteArray) :
    Bool :=
  match i with
  | some i => match pubs[i]? with
    | some pub => sig.size == 64 && Crypto.verifyMessage pub msg sig
    | none => false
  | none => false

@[noinline] def callVerify (sys : Server.Procedures) (pk : Runtime.PublicKey)
    (msg sig : ByteArray) : IO Runtime.Future :=
  pure (sys.verify pk msg sig)

structure Asked where
  i : Option Nat
  msg : ByteArray
  sig : ByteArray
  want : Bool
  fut : Runtime.Future
  deriving Inhabited

def procsIter (g : Gen) (_ : Nat) : IO Unit := do
  let n ← g.range 1 5
  let mut seeds : Array ByteArray := #[]
  for _ in [0:n] do seeds := seeds.push (← g.bytes 32)
  let pubs := seeds.map Crypto.ed25519PublicKey
  let threads ← g.pick #[0, 1, 2, 8]
  let pool ← if threads == 0 then pure ({ jobs := none } : Pool) else thePool threads
  let member ← g.chance 3 4
  let meK ← g.below n
  let seed ← if member then pure seeds[meK]! else g.bytes 32
  let procs ← Procs.new seed pubs pool
  let keyIds : Std.HashMap Runtime.PublicKey Nat :=
    pubs.zipIdx.foldl (init := {}) fun m (p, k) => m.insert ⟨p⟩ k
  let sys := Node.procedures procs keyIds 0
  let modelSign (m : ByteArray) : ByteArray := Crypto.signMessage seed m
  let many ← g.chance 1 8
  let nmsgs ← if many then g.range 9000 20000 else g.range 1 12
  let mut msgs : Array ByteArray := #[]
  for k in [0:nmsgs] do
    let tail ← g.bytes (← g.size 300)
    msgs := msgs.push ((ByteArray.mk #[(k % 256).toUInt8, (k / 256 % 256).toUInt8,
      (k / 65536).toUInt8]) ++ tail)
  let nops ← if many then pure (nmsgs * 2) else g.range 1 400
  let mut asked : Array Asked := #[]
  let mut signed : Array (ByteArray × Pending ByteArray) := #[]
  let outsider := Crypto.ed25519PublicKey (← g.bytes 32)
  for op in [0:nops] do
    let msg ← if many && op < nmsgs then pure msgs[op]! else g.pick msgs
    match ← g.below 10 with
    | 0 =>
      let p := sys.sign msg
      if ← g.chance 1 2 then
        let s := Procs.force p
        check (s == modelSign msg) fun _ =>
          s!"sign {showBytes msg}: {showBytes s}, not the model's"
      else signed := signed.push (msg, p)
    | _ =>
      let k ← g.below n
      let atKey ← g.chance 9 10
      let pk : ByteArray := if atKey then pubs[k]! else outsider
      let other ← g.pick msgs
      let sig ← match ← g.below 8 with
        | 0 => pure (Procs.force (sys.sign msg))
        | 1 => pure (Crypto.signMessage seeds[k]! other)
        | 2 => do
          let s := Crypto.signMessage seeds[k]! msg
          let j ← g.below 64
          let b ← g.range 1 255
          pure (s.set! j (s.get! j ^^^ b.toUInt8))
        | 3 => do
          let s := Crypto.signMessage seeds[k]! msg
          if ← g.chance 1 2 then pure (s.extract 0 (← g.below 64))
          else pure (s ++ (← g.bytes (← g.range 1 8)))
        | 4 => g.bytes (← g.pick #[0, 63, 64, 65])
        | 5 => pure (Crypto.signMessage seeds[← g.below n]! msg)
        | _ => pure (Crypto.signMessage seeds[k]! msg)
      let i : Option Nat := if atKey then some k else none
      let want := modelVerify pubs i msg sig
      let fut ← callVerify sys ⟨pk⟩ msg sig
      if let some i := i then
        let c ← procs.cached? i msg sig
        check c.isSome fun _ =>
          s!"verify at node {i} of {showBytes msg}: nothing in the cache after \
            the call (the check was not started)"
        if let some ⟨r, _⟩ := c then
          if threads > 0 && (← g.chance 1 20) then
            let ok ← waitFor 3000 (do return (← r.peek).isSome)
            check ok fun _ => s!"verify at node {i}: the pool did not make the \
              check within 3 s, with no force"
      match ← g.below 4 with
      | 0 =>
        let got := fut ()
        check (got == want) fun _ =>
          s!"verify at {i} of {showBytes msg} with {showBytes sig} \
            (size {sig.size}): {got}, the model {want}"
      | 1 => pure ()
      | _ => asked := asked.push { i, msg, sig, want, fut }
    if asked.size > 0 && (← g.chance 1 6) then
      let a := asked[← g.below asked.size]!
      let got := a.fut ()
      check (got == a.want) fun _ =>
        s!"verify (later) at {a.i} of {showBytes a.msg} with {showBytes a.sig}: \
          {got}, the model {a.want}"
  let mut order := asked
  for j in [0:order.size] do
    let r := j + (← g.below (order.size - j))
    order := order.swapIfInBounds j r
  for a in order do
    let got := a.fut ()
    check (got == a.want) fun _ =>
      s!"verify (end) at {a.i} of {showBytes a.msg} with {showBytes a.sig}: \
        {got}, the model {a.want}"
    if ← g.chance 1 4 then
      check (a.fut () == got) fun _ => s!"verify at {a.i}: a second force differs"
  for (msg, p) in signed do
    let s := Procs.force p
    check (s == modelSign msg) fun _ =>
      s!"sign (later) {showBytes msg}: {showBytes s}, not the model's"

def procsTarget : Target where
  name := "procs"
  doc := "server procedures: sign/verify through the caches (modifyGet) and \
    the pool, eager verify, against raw ed25519"
  run := procsIter
  iters := 300
  hang := 120

end FuzzUnit
