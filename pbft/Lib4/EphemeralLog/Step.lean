import Lib4.EphemeralLog.Interpretation
import Framework.Link.Spec
import Lib4.Pbft3.EphemeralLogImplementation

open Runtime (NodeID Signature)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace EphemeralLogRestriction

noncomputable def simVertex {M P Nonce : Type} :
    Vertex (PrePrivateCall M P) P (Message M) Nonce :=
  ProofBuilder.treeOverNatVertex EphemeralLogImplementation.pp
    (AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
        (Nonce := Nonce))

noncomputable def simNext {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) : State P :=
  let vx := simVertex (M := M) (P := P) (Nonce := Nonce)
  let brtr :=
    ProofBuilder.restrictTransition EphemeralLogImplementation.context crypto
    codec vx.ctx0 qy tr.base
  let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
    { base := brtr, abs := tr.abs }
  ProofBuilder.next vx.Tickp (vx.extra' crypto codec pcall0)
    (vx.node' crypto codec pcall0) st rtr

noncomputable def interpretTransition {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    AbstractEphemeralLog.ExtraTransition (Private P) :=
  let st' := simNext pcall0 cparams crypto codec st tr qy
  let e' := interpretExtra codec st'
  let vproof :=
    match tr.base with
    | .local_ dest _ _ =>
      if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome then
        (interpretNodeAt st'.nodes[dest]!.get!).vproof.map (·.1)
      else
        none
    | .global _ => none
  let nprepare :=
    match tr.base with
    | .local_ dest _ _ =>
      if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome then
        (interpretNodeAt st'.nodes[dest]!.get!).pcert
      else
        none
    | .global _ => none
  { priv := e'.priv,
    msend := e'.send.isSome,
    evalues := e'.evalues,
    vproof := vproof,
    nprepare := nprepare,
    deadline := e'.deadline,
    pstable := e'.pstable }

def interpretCommit {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (unseal_ : EphemeralLogAPI.UnsealQ)
    (priv : Private P) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option (SeqNum × ValueCertificate × ViewValue) :=
  let ores := codec.dec msg
  match ores with
  | none => none
  | some v =>
    let num := v.1
    let ecodec := JoinProgram.codecAt codec num
    match priv.extra num with
    | none => none
    | some e =>
      let phase :=
        (pcall0 ecodec).phase (EphemeralBroadcastAPI.checkViewProof unseal_)
        e.priv id msg sigs
      match phase with
      | .commit cert val => some (num, cert, val)
      | .noop => none

def interpretViewProof {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (unseal_ : EphemeralLogAPI.UnsealQ)
    (priv : Private P) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option ViewProof :=
  let ores := codec.dec msg
  match ores with
  | none => none
  | some v =>
    match priv.extra v.1 with
    | none => none
    | some e =>
      let num := v.1
      (pcall0 (JoinProgram.codecAt codec num)).vproof unseal_ e.priv id msg sigs

def interpretPreprepareProof {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (unseal_ : EphemeralLogAPI.UnsealQ)
    (priv : Private P) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option ViewProof :=
  let ores := codec.dec msg
  match ores with
  | none => none
  | some v =>
    match priv.extra v.1 with
    | none => none
    | some e =>
      let num := v.1
      (pcall0 (JoinProgram.codecAt codec num)).pproof unseal_ e.priv id msg sigs

def interpretEntryOf {M P : Type} (codec : Codec.Bytes (Message M))
    (priv : Private P) (cert : ValueCertificate) : Option SeqNum :=
  let ores := codec.dec cert.votedata
  match ores with
  | some v => some v.1
  | none => none

def interpretCertValue {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (priv : Private P)
    (cert : ValueCertificate) : Option ViewValue :=
  let ores := codec.dec cert.votedata
  match ores with
  | none => none
  | some v =>
    match priv.extra v.1 with
    | none => none
    | some e =>
      let num := v.1
      (pcall0 (JoinProgram.codecAt codec num)).certx e.priv cert

def interpretMsgEntry {M : Type} (codec : Codec.Bytes (Message M))
    (msg : Runtime.Message) : Option SeqNum :=
  let ores := codec.dec msg
  match ores with
  | some v => some v.1
  | none => none

def interpretPrivateCall {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) :
    AbstractEphemeralLog.PrivateCall (Private P) :=
  { commit := interpretCommit pcall0 codec,
    vproof := interpretViewProof pcall0 codec,
    pproof := interpretPreprepareProof pcall0 codec,
    certx := interpretCertValue pcall0 codec,
    entryx := interpretEntryOf codec,
    msgentry := interpretMsgEntry codec }

end EphemeralLogRestriction
