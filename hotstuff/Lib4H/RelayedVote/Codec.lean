import Lib4H.HotStuff.RelayedVoteImplementation
import Lib4H.HotStuff.BlockCodec

open Runtime (NodeID Signature)
open ProtocolDefinitions (ViewValue ViewProof)
open Classical

namespace RelayedRemoveNetwork

theorem codec_invertible_rawVote (msg : RelayedVoteImplementation.Message)
    (h : match msg with | .rawVote .. => True | _ => False) :
    let codec := RelayedVoteImplementation.messageCodec
    codec.dec (codec.enc msg) = some msg := by
  intro codec
  match msg, h with
  | .rawVote val, _ =>
    cases val <;> simp [codec, RelayedVoteImplementation.messageCodec,
        RelayedVoteImplementation.encodeMessage,
          RelayedVoteImplementation.decodeMessage]
    omega

theorem codec_invertible_vote (msg : RelayedVoteImplementation.Message)
    (h : match msg with | .vote .. => True | _ => False) :
    let codec := RelayedVoteImplementation.messageCodec
    codec.dec (codec.enc msg) = some msg := by
  intro codec
  match msg, h with
  | .vote src data proof, _ =>
    have := StreamCodec.size_encodeNat_pos src
    cases proof <;> simp [codec, RelayedVoteImplementation.messageCodec,
        RelayedVoteImplementation.encodeMessage,
          RelayedVoteImplementation.decodeMessage] <;> omega

theorem codec_invertible_retry (msg : RelayedVoteImplementation.Message)
    (h : match msg with | .retry .. => True | _ => False) :
    let codec := RelayedVoteImplementation.messageCodec
    codec.dec (codec.enc msg) = some msg := by
  intro codec
  match msg, h with
  | .retry src, _ =>
    simp [codec, RelayedVoteImplementation.messageCodec,
      RelayedVoteImplementation.encodeMessage,
        RelayedVoteImplementation.decodeMessage]

theorem codec_invertible_certificate (msg : RelayedVoteImplementation.Message)
    (h : match msg with | .certificate .. => True | _ => False) :
    let codec := RelayedVoteImplementation.messageCodec
    codec.dec (codec.enc msg) = some msg := by
  intro codec
  match msg, h with
  | .certificate votedata voters proof, _ =>
    cases proof <;> simp only [codec, RelayedVoteImplementation.messageCodec,
        RelayedVoteImplementation.encodeMessage,
        RelayedVoteImplementation.decodeMessage, ByteArray.append_assoc,
        ByteArray.singleton_append_drop_one,
        StreamCodec.decodeNat_encodeNat_append, ByteArray.take_append_of_size,
        ByteArray.drop_append_of_size,
        HotStuffBlock.decodeVoters_encodeVoters] <;>
      simp

theorem codec_invertible :
    Codec.Invertible RelayedVoteImplementation.messageCodec := by
  intro msg
  simp only [Codec.invertibleFor, beq_iff_eq]
  cases msg with
  | rawVote val => exact codec_invertible_rawVote (.rawVote val) trivial
  | vote src data proof =>
    exact codec_invertible_vote (.vote src data proof) trivial
  | retry src => exact codec_invertible_retry (.retry src) trivial
  | certificate votedata voters proof =>
    exact codec_invertible_certificate (.certificate votedata voters proof)
      trivial

end RelayedRemoveNetwork
