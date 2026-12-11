import Lib4H.HotStuffView.Defs
import Lib4H.HotStuffRound.LeaderAuth

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open Classical

namespace HotStuffViewRestriction

namespace LeaderAuth

variable {M2 P2 R1 R2 R3 R4 Q1 Q2 Q3 Q4 : Type}

theorem vproof_leader_none
    {M1 : Type}
    (pcall0 : PrePrivateCall M1 M2 (HotStuffRoundRestriction.Private Q1 Q2 Q3 Q4) P2)
    (codec : Codec.Bytes (Message M1 M2))
    (rpcall0 : HotStuffRoundRestriction.PrePrivateCall R1 R2 R3 R4 Q1 Q2 Q3 Q4)
    (rc : Codec.Bytes (HotStuffRoundRestriction.Message R1 R2 R3 R4))
    (hround : (applyCodec pcall0 codec).first =
      HotStuffRoundRestriction.interpretPrivateCall rpcall0 rc)
    (unseal_ : PreprepareAPI.UnsealQ)
    (priv : Private (HotStuffRoundRestriction.Private Q1 Q2 Q3 Q4) P2)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature)
    (hpp : AbstractRelayedVote.IsLeader priv.extra.first.priv.pparams
      priv.extra.first.priv.nodes.length id)
    (hpc : AbstractRelayedVote.IsLeader priv.extra.first.priv.pcparams
      priv.extra.first.priv.nodes.length id)
    (hc : AbstractRelayedVote.IsLeader priv.extra.first.priv.cparams
      priv.extra.first.priv.nodes.length id) :
    (interpretPrivateCall pcall0 codec).vproof unseal_ priv id msg sigs = none := by
  show interpretViewProof codec (applyCodec pcall0 codec) unseal_ priv id msg sigs = none
  unfold interpretViewProof
  split
  · rw [hround]
    exact HotStuffRoundRestriction.LeaderAuth.leaderNoVProof _ _ unseal_ _ id msg sigs
      hpp hpc hc
  · rfl

theorem pproof_none_of_send_none
    {M1 : Type}
    (pcall0 : PrePrivateCall M1 M2 (HotStuffRoundRestriction.Private Q1 Q2 Q3 Q4) P2)
    (codec : Codec.Bytes (Message M1 M2))
    (rpcall0 : HotStuffRoundRestriction.PrePrivateCall R1 R2 R3 R4 Q1 Q2 Q3 Q4)
    (rc : Codec.Bytes (HotStuffRoundRestriction.Message R1 R2 R3 R4))
    (hround : (applyCodec pcall0 codec).first =
      HotStuffRoundRestriction.interpretPrivateCall rpcall0 rc)
    (unseal_ : PreprepareAPI.UnsealQ)
    (priv : Private (HotStuffRoundRestriction.Private Q1 Q2 Q3 Q4) P2)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature)
    (hok : HotStuffRoundRestriction.LeaderOkNodes priv.extra.first.priv.leader
      priv.extra.first.priv.nodes)
    (hsend : priv.extra.first.priv.ppextra.send = none) :
    (interpretPrivateCall pcall0 codec).pproof unseal_ priv id msg sigs = none := by
  show interpretProposalProof codec (applyCodec pcall0 codec) unseal_ priv id msg sigs = none
  unfold interpretProposalProof
  split
  · rw [hround]
    cases hp : (HotStuffRoundRestriction.interpretPrivateCall rpcall0 rc).pproof unseal_
        priv.extra.first.priv id msg sigs with
    | none => rfl
    | some p =>
      have := HotStuffRoundRestriction.LeaderAuth.pproofNeedsSend _ _ unseal_ _ id msg
        sigs p hok hp
      simp [hsend] at this
  · rfl

theorem messageViewProof_leader_none
    {M1 : Type}
    (pcall0 : PrePrivateCall M1 M2 (HotStuffRoundRestriction.Private Q1 Q2 Q3 Q4) P2)
    (codec : Codec.Bytes (Message M1 M2))
    (rpcall0 : HotStuffRoundRestriction.PrePrivateCall R1 R2 R3 R4 Q1 Q2 Q3 Q4)
    (rc : Codec.Bytes (HotStuffRoundRestriction.Message R1 R2 R3 R4))
    (hround : (applyCodec pcall0 codec).first =
      HotStuffRoundRestriction.interpretPrivateCall rpcall0 rc)
    (unseal_ : PreprepareAPI.UnsealQ) (stopped : Bool)
    (priv : Private (HotStuffRoundRestriction.Private Q1 Q2 Q3 Q4) P2)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature)
    (hpp : AbstractRelayedVote.IsLeader priv.extra.first.priv.pparams
      priv.extra.first.priv.nodes.length id)
    (hpc : AbstractRelayedVote.IsLeader priv.extra.first.priv.pcparams
      priv.extra.first.priv.nodes.length id)
    (hc : AbstractRelayedVote.IsLeader priv.extra.first.priv.cparams
      priv.extra.first.priv.nodes.length id)
    (hok : HotStuffRoundRestriction.LeaderOkNodes priv.extra.first.priv.leader
      priv.extra.first.priv.nodes)
    (hsend : priv.extra.first.priv.ppextra.send = none) :
    AbstractHotStuffView.messageViewProof (interpretPrivateCall pcall0 codec) unseal_
      stopped priv id msg sigs = none := by
  have hv := vproof_leader_none pcall0 codec rpcall0 rc hround unseal_ priv id msg sigs
    hpp hpc hc
  have hp := pproof_none_of_send_none pcall0 codec rpcall0 rc hround unseal_ priv id msg
    sigs hok hsend
  unfold AbstractHotStuffView.messageViewProof
  simp only [hv, hp]

end LeaderAuth

end HotStuffViewRestriction
