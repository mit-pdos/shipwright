import Framework.NodeRuntime
import Framework.Link.Params
import Framework.Codec
import ABC.Common

open Runtime (NodeID Signature)

namespace ACAPI

structure Parameters where
  dir : Runtime.Directory.Indexed
  id : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev Parameters.size (p : Parameters) : NodeID :=
  p.dir.size

def implParamsOk (params : List (Option Parameters)) : Prop :=
  ProofBuilder.Params.Identities Parameters.size Parameters.id params

def implParamsOkAt (dir : Runtime.Directory)
    (params : List (Option Parameters)) : Prop :=
  implParamsOk params ∧
    ProofBuilder.Params.DirectoryAt Parameters.dir dir params

structure Context where
  submit : Unit → Option ByteArray
  deriving Nonempty

structure Query where
  confirmed : Unit → Option ByteArray
  detected : Unit → Option (List (NodeID × ByteArray))
  checkCulprit : NodeID → ByteArray → Bool

structure Culpability where
  v1 : ByteArray
  sig1 : Signature
  v2 : ByteArray
  sig2 : Signature
  deriving DecidableEq, Repr, Inhabited

def encodeProof (p : Culpability) : ByteArray :=
  StreamCodec.encodeNat p.v1.size ++ p.v1 ++
    (StreamCodec.encodeNat p.sig1.size ++ p.sig1 ++
      (StreamCodec.encodeNat p.v2.size ++ p.v2 ++ p.sig2))

def decodeProof (data : ByteArray) : Option Culpability :=
  let r1 := StreamCodec.decodeNat data
  if r1.1 ≤ r1.2.size then
    let r2 := StreamCodec.decodeNat (r1.2.drop r1.1)
    if r2.1 ≤ r2.2.size then
      let r3 := StreamCodec.decodeNat (r2.2.drop r2.1)
      if r3.1 ≤ r3.2.size then
        some { v1 := r1.2.take r1.1, sig1 := r2.2.take r2.1,
               v2 := r3.2.take r3.1, sig2 := r3.2.drop r3.1 }
      else
        none
    else
      none
  else
    none

theorem decodeProof_encodeProof (p : Culpability) :
    decodeProof (encodeProof p) = some p := by
  simp [encodeProof, decodeProof, ByteArray.append_assoc]

end ACAPI
