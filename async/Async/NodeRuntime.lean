import Framework.NodeRuntime
import Async.Progop.ProgramQuery

open Runtime (NodeID Message Signature Signer Hasher PublicKey)
open Runtime.Directory (Indexed)

namespace Async.NodeRuntime

export _root_.NodeRuntime (Verifier Transmitter)

abbrev Combiner :=
  Message → Dafny.Map NodeID Signature → Option Signature

structure Threshold (LazySignature : Type) where
  signShare : Signer LazySignature
  verifyShare : Verifier
  combine : Combiner
  verifyThreshold : Async.Runtime.ThresholdVerifier

structure Procedures (Environment LazySignature : Type) where
  sign : Signer LazySignature
  verify : Verifier
  hash : Hasher
  transmit : Transmitter Environment LazySignature
  threshold : Threshold LazySignature

structure Input (Environment Context LazySignature : Type) where
  sys : Procedures Environment LazySignature
  env : Environment
  ctx : Context
  evt : Async.Runtime.Event

structure Cryptography (LazySig : Type) where
  sign : Signer LazySig
  verify : Verifier
  hash : Hasher
  threshold : Threshold LazySig

structure QueryInput (LazySignature : Type) where
  sys : Cryptography LazySignature
  evt : Async.Runtime.Event

@[inline] def keyAt (d : Indexed) (i : NodeID) : Option PublicKey :=
  if h : i < d.entries.size then some (d.entries[i]'h).1 else none

theorem keyAt_inj (d : Indexed) :
    ∀ a b k, keyAt d a = some k → keyAt d b = some k → a = b := by
  intro a b k ha hb
  unfold keyAt at ha hb
  split at ha
  · split at hb
    · rename_i h h'
      exact d.eq_of_fst_eq h h' ((Option.some.inj ha).trans
        (Option.some.inj hb).symm)
    · cases hb
  · cases ha

@[inline] def combiner (d : Indexed) (c : Async.Runtime.Combiner) : Combiner :=
  fun msg shares => c msg (shares.rekey (keyAt d) (keyAt_inj d))

end Async.NodeRuntime

namespace Async.Runtime.Threshold

@[inline] def atNodes {L : Type} (d : Indexed) (t : Async.Runtime.Threshold L) :
    NodeRuntime.Threshold L :=
  { signShare := t.signShare, verifyShare := d.verifier t.verifyShare,
    combine := NodeRuntime.combiner d t.combine,
    verifyThreshold := t.verifyThreshold }

@[simp] theorem atNodes_signShare {L : Type} (d : Indexed)
    (t : Async.Runtime.Threshold L) : (t.atNodes d).signShare = t.signShare :=
  rfl

@[simp] theorem atNodes_verifyShare {L : Type} (d : Indexed)
    (t : Async.Runtime.Threshold L) :
    (t.atNodes d).verifyShare = d.verifier t.verifyShare := rfl

@[simp] theorem atNodes_combine {L : Type} (d : Indexed)
    (t : Async.Runtime.Threshold L) :
    (t.atNodes d).combine = NodeRuntime.combiner d t.combine := rfl

@[simp] theorem atNodes_verifyThreshold {L : Type} (d : Indexed)
    (t : Async.Runtime.Threshold L) :
    (t.atNodes d).verifyThreshold = t.verifyThreshold := rfl

end Async.Runtime.Threshold

namespace Async.Runtime.Procedures

@[inline] def atNodes {E L : Type} (d : Indexed)
    (sys : Async.Runtime.Procedures E L) : NodeRuntime.Procedures E L :=
  { sign := sys.sign, verify := d.verifier sys.verify, hash := sys.hash,
    transmit := d.transmitter sys.transmit,
    threshold := sys.threshold.atNodes d }

@[simp] theorem atNodes_sign {E L : Type} (d : Indexed)
    (sys : Async.Runtime.Procedures E L) : (sys.atNodes d).sign = sys.sign :=
  rfl

@[simp] theorem atNodes_verify {E L : Type} (d : Indexed)
    (sys : Async.Runtime.Procedures E L) :
    (sys.atNodes d).verify = d.verifier sys.verify := rfl

@[simp] theorem atNodes_hash {E L : Type} (d : Indexed)
    (sys : Async.Runtime.Procedures E L) : (sys.atNodes d).hash = sys.hash :=
  rfl

@[simp] theorem atNodes_transmit {E L : Type} (d : Indexed)
    (sys : Async.Runtime.Procedures E L) :
    (sys.atNodes d).transmit = d.transmitter sys.transmit := rfl

@[simp] theorem atNodes_threshold {E L : Type} (d : Indexed)
    (sys : Async.Runtime.Procedures E L) :
    (sys.atNodes d).threshold = sys.threshold.atNodes d := rfl

end Async.Runtime.Procedures

namespace Async.Runtime.Input

@[inline] def atNodes {E C L : Type} (d : Indexed)
    (input : Async.Runtime.Input E C L) : NodeRuntime.Input E C L :=
  { sys := input.sys.atNodes d, env := input.env, ctx := input.ctx,
    evt := input.evt }

end Async.Runtime.Input

namespace Async.ProgramQuery.Cryptography

@[inline] def atNodes {L : Type} (d : Indexed)
    (sys : Async.ProgramQuery.Cryptography L) : NodeRuntime.Cryptography L :=
  { sign := sys.sign, verify := d.verifier sys.verify, hash := sys.hash,
    threshold := sys.threshold.atNodes d }

end Async.ProgramQuery.Cryptography

namespace Async.ProgramQuery.Input

@[inline] def atNodes {L : Type} (d : Indexed)
    (input : Async.ProgramQuery.Input L) : NodeRuntime.QueryInput L :=
  { sys := input.sys.atNodes d, evt := input.evt }

end Async.ProgramQuery.Input
