import Framework.Std.Program.RuntimeLibrary
import Lib4.Pbft3.CoreAPI
import Framework.Quorum
import Lib4.Pbft3.NatMap

open Runtime (NodeID Time Future)
open ProtocolDefinitions (SeqNum ViewProof)

namespace FrontendAPI

abbrev Counter := ProtocolDefinitions.Counter

abbrev Key := NodeID × Counter

@[ext]
structure PublicParameters where
  duration : Time
  allotment : SeqNum
  replicas : List NodeID
  deriving DecidableEq, Repr, Inhabited

structure Parameters extends PublicParameters where
  dir : Runtime.Directory.Indexed
  id : NodeID
  leader0 : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev Parameters.size (p : Parameters) : NodeID :=
  p.dir.size

inductive InterruptR where
  | sendRequest (pay : Runtime.Message)
  | noop
  deriving DecidableEq, Repr, Inhabited

abbrev InterruptQ := Unit → InterruptR

abbrev Ingress := CoreAPI.Candidate

structure Context where
  interrupt : InterruptQ
  results : Unit → List (Key × Runtime.Message)
  epoch : Unit → Nat
  deriving Nonempty

structure Query where
  freshCounter : Unit → Counter
  ingress : Unit → Option Ingress
  checkRequest : ViewProof → RuntimeLibrary.FutureOption ProtocolDefinitions.Value
  readRequest : ViewProof → Option Ingress
  accepted : Unit → List (Counter × Runtime.Message)

abbrev Replies := Dafny.Map Counter (Dafny.Map NodeID Runtime.Message)

abbrev Kept := NatMap (Dafny.Map Counter Runtime.Message)

inductive Message where
  | request (src : NodeID) (raw : Runtime.Message)
  | rawRequest (cnt : Counter) (pay : Runtime.Message)
  | reply (replier : NodeID) (raw : Runtime.Message)
  | rawReply (issuer : NodeID) (cnt : Counter) (epoch : Nat)
      (result : Runtime.Message)
  deriving DecidableEq, Repr, Inhabited

def pruneBound (low submitted e : Counter) : Counter :=
  let b := if e < submitted then e else submitted
  if low < b then b else low

def keepResult (allot : Nat) (kept : Kept) (kr : Key × Runtime.Message) : Kept :=
  let m := (kept.getD kr.1.1 Dafny.Map.empty).filter
    (fun c => decide (kr.1.2 < c + allot))
  kept.insert kr.1.1 (m.insert kr.1.2 kr.2)

def keepResults (allot : Nat) (kept : Kept) (rs : List (Key × Runtime.Message)) :
    Kept :=
  rs.foldl (keepResult allot) kept

abbrev ReplyReading := NodeID × NodeID × Counter × Runtime.Message

def countFor (reps : List NodeID) (m : Dafny.Map NodeID Runtime.Message)
    (r : Runtime.Message) : Nat :=
  reps.countP (fun h => m.get? h == some r)

def winner (reps : List NodeID) (m : Dafny.Map NodeID Runtime.Message) :
    Option Runtime.Message :=
  reps.findSome? (fun h =>
    match m.get? h with
    | some r => if Quorum.superminority reps.length (countFor reps m r) then some r
      else none
    | none => none)

def acceptLoop (reps : List NodeID) :
    Nat → Counter → Replies → List (Counter × Runtime.Message) →
      Counter × Replies × List (Counter × Runtime.Message)
  | 0, n, rs, acc => (n, rs, acc)
  | b + 1, n, rs, acc =>
    match winner reps (rs.getD n Dafny.Map.empty) with
    | some r => acceptLoop reps b (n + 1) (rs.erase n) (acc ++ [(n, r)])
    | none => (n, rs, acc)

def collect (reps : List NodeID) (self : Nat) (notified submitted : Counter)
    (replies : Replies)
    (reading : Option ReplyReading) :
    Counter × Replies × List (Counter × Runtime.Message) :=
  match reading with
  | some (h, i, c, r) =>
    let m := replies.getD c Dafny.Map.empty
    if i = self ∧ notified ≤ c ∧ c < submitted ∧ m.get? h = none then
      acceptLoop reps (submitted - notified) notified
        (replies.insert c (m.insert h r)) []
    else (notified, replies, [])
  | none => (notified, replies, [])

end FrontendAPI
