import Lib4.Pbft3.FrontendImplementation
import Framework.Route
import Lib4.Pbft3.LogManagerImplementation
import Lib4.Pbft3.DirWrapBase

open Runtime (NodeID Event)
open Runtime.Directory (Indexed)

namespace FrontendImplementation

derive_route readReplyRelR (codec : Codec.Bytes FrontendAPI.Message) (size : Nat)
    (v : Runtime.Verifier) (d : Indexed) (self : Nat) (notified submitted : Counter)
    (replies : FrontendAPI.Replies) (evt : Event) :
    readReplyRel codec size (d.verifier v) self notified submitted replies evt
  using [readReplyRel]

theorem readReplyRel_atNodes {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message)
    (size : Nat) (s : Runtime.Procedures Env LazySig) (d : Indexed) (self : Nat)
    (notified submitted : Counter) (replies : FrontendAPI.Replies) (evt : Event) :
    readReplyRel codec size (s.atNodes d).verify self notified submitted replies evt =
      readReplyRelR codec size s.verify d self notified submitted replies evt :=
  readReplyRelR.eq ..

derive_route rereplyR (codec : Codec.Bytes FrontendAPI.Message) (size : Nat)
    (v : Runtime.Verifier) (d : Indexed) (kept : FrontendAPI.Kept) (evt : Event) :
    rereplyImpl codec size (d.verifier v) kept evt
  using [rereplyImpl]

theorem rereply_atNodes {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message)
    (size : Nat) (s : Runtime.Procedures Env LazySig) (d : Indexed)
    (kept : FrontendAPI.Kept) (evt : Event) :
    rereply codec size (s.atNodes d).verify kept evt =
      rereplyR codec size s.verify d kept evt := by
  rw [rereply_eq_impl]; exact rereplyR.eq ..

derive_route replyOneR {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message)
    (self : NodeID) (epoch : Nat) (s : Runtime.Procedures Env LazySig) (d : Indexed)
    (env : Env) (kr : Key × Runtime.Message) :
    replyOne codec self epoch (s.atNodes d) env kr
  using [replyOne, Runtime.Procedures.atNodes]

theorem replyOne_atNodes {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message)
    (self : NodeID) (epoch : Nat) (s : Runtime.Procedures Env LazySig) (d : Indexed)
    (env : Env) (kr : Key × Runtime.Message) :
    replyOne codec self epoch (s.atNodes d) env kr = replyOneR codec self epoch s d env kr :=
  replyOneR.eq ..

def replyAllR {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message) (self : NodeID)
    (epoch : Nat) (s : Runtime.Procedures Env LazySig) (d : Indexed) (env : Env)
    (rs : List (Key × Runtime.Message)) : Env :=
  match rs with
  | [] => env
  | _ => replyAll codec self epoch (s.atNodes d) env rs

theorem replyAll_atNodes {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message)
    (self : NodeID) (epoch : Nat) (s : Runtime.Procedures Env LazySig) (d : Indexed)
    (env : Env) (rs : List (Key × Runtime.Message)) :
    replyAll codec self epoch (s.atNodes d) env rs = replyAllR codec self epoch s d env rs := by
  cases rs <;> rfl

def submitR {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message) (node : Node)
    (s : Runtime.Procedures Env LazySig) (d : Indexed) (env : Env) (expected : Counter)
    (budget : Nat) (p : NodeID) : Node × Env :=
  if budget = 0 ∨ node.submitted ≥ node.nextCounter ∨
      node.submitted ≥ expected + node.params.allotment then
    (node, env)
  else
    submit codec node (s.atNodes d) env expected budget p

theorem submit_atNodes {Env LazySig : Type} (codec : Codec.Bytes FrontendAPI.Message)
    (node : Node) (s : Runtime.Procedures Env LazySig) (d : Indexed) (env : Env)
    (expected : Counter) (budget : Nat) (p : NodeID) :
    submit codec node (s.atNodes d) env expected budget p =
      submitR codec node s d env expected budget p := by
  unfold submitR
  split
  · rename_i h; rw [submit]; simp only [h, dite_true]
  · rfl

end FrontendImplementation

namespace LogManagerImplementation

open Runtime (NodeID Time)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum)

@[noinline] def answerStableR {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (sys : Runtime.Procedures Env LazySig) (d : Indexed) (env : Env)
    (dest : NodeID) (full : Bool) (now : Time) : Node × Env :=
  answerStable codec node (sys.atNodes d) env dest full now

theorem answerStable_atNodes {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (sys : Runtime.Procedures Env LazySig) (d : Indexed) (env : Env)
    (dest : NodeID) (full : Bool) (now : Time) :
    answerStable codec node (sys.atNodes d) env dest full now =
      answerStableR codec node sys d env dest full now := rfl

@[noinline] def transmitVoteDR {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (sys : Runtime.Procedures Env LazySig) (d : Indexed) (env : Env)
    (num : SeqNum) (dg : Runtime.Message) : Env :=
  transmitVoteD codec node (sys.atNodes d) env num dg

theorem transmitVoteD_atNodes {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (sys : Runtime.Procedures Env LazySig) (d : Indexed) (env : Env)
    (num : SeqNum) (dg : Runtime.Message) :
    transmitVoteD codec node (sys.atNodes d) env num dg =
      transmitVoteDR codec node sys d env num dg := rfl

@[noinline] def checkStableR (codec : Codec.Bytes Message) (v : Runtime.Verifier) (d : Indexed)
    (size : NodeID) (num : SeqNum) (cert : Runtime.Message) :
    RuntimeLibrary.FutureOption Runtime.Message :=
  checkStable codec (d.verifier v) size num cert

theorem checkStable_atNodes (codec : Codec.Bytes Message) (v : Runtime.Verifier) (d : Indexed)
    (size : NodeID) (num : SeqNum) (cert : Runtime.Message) :
    checkStable codec (d.verifier v) size num cert = checkStableR codec v d size num cert := rfl

@[inline] def handleHelperR {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : Runtime.Input Env LogManagerAPI.Context LazySig) (d : Indexed) :
    Node × Env :=
  handleHelper codec node (rt.atNodes d)

end LogManagerImplementation
