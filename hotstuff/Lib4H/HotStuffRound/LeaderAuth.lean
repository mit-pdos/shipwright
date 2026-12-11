import Lib4H.HotStuffRound.Defs

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open Classical

namespace HotStuffRoundRestriction

namespace LeaderAuth

theorem enters_view_leader_false {M P : Type} (codec : Codec.Bytes M)
    (pfcheck : RelayedVoteAPI.CheckViewProofQ)
    (vv : AbstractRelayedVote.PrivateCall P)
    (params : AbstractRelayedVote.Parameters) (priv : P) (size : NodeID)
    (node : AbstractRelayedVote.Node) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) (hl : AbstractRelayedVote.IsLeader params size id) :
    ¬ EntersView codec pfcheck vv params priv size node id msg sigs := by
  rintro ⟨hn, hv | hc⟩
  · have hnone : node.vproof = none := by simpa using hn
    unfold AbstractRelayedVote.AcceptVoteHelper at hv
    simp [hnone] at hv
  · have hnone : node.vproof = none := by simpa using hn
    unfold AbstractRelayedVote.AcceptCertificateMessageHelper at hc
    have := hc.2.2.2.1 hl
    simp [hnone] at this

theorem leaderNoVProof {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4) (unseal_ : PreprepareAPI.UnsealQ)
    (priv : Private P1 P2 P3 P4) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature)
    (hpp : AbstractRelayedVote.IsLeader priv.pparams priv.nodes.length id)
    (hpc : AbstractRelayedVote.IsLeader priv.pcparams priv.nodes.length id)
    (hc : AbstractRelayedVote.IsLeader priv.cparams priv.nodes.length id) :
    interpretViewProof codec pcall unseal_ priv id msg sigs = none := by
  have h1 := fun n => enters_view_leader_false (codecP codec)
    (HotStuffRoundAPI.checkViewProof unseal_) pcall.second.pp priv.pparams
    priv.prepare priv.nodes.length n id msg sigs hpp
  have h2 := fun n => enters_view_leader_false (codecPC codec)
    (HotStuffRoundAPI.checkViewProof unseal_) pcall.second.p priv.pcparams
    priv.precommit priv.nodes.length n id msg sigs hpc
  have h3 := fun n => enters_view_leader_false (codecC codec)
    (HotStuffRoundAPI.checkViewProof unseal_) pcall.second.c priv.cparams
    priv.commit priv.nodes.length n id msg sigs hc
  unfold interpretViewProof interpretViewProofHelper
  simp [h1, h2, h3]

theorem pproofNeedsSend {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4) (unseal_ : PreprepareAPI.UnsealQ)
    (priv : Private P1 P2 P3 P4) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) (p : ViewProof)
    (hl : LeaderOkNodes priv.leader priv.nodes)
    (h : interpretPreprepareProof codec pcall unseal_ priv id msg sigs = some p) :
    priv.ppextra.send.isSome = true ∧ p = priv.ppextra.send.get!.2 := by
  unfold interpretPreprepareProof interpretPreprepareProofHelper at h
  simp only [Option.ite_none_right_eq_some] at h
  obtain ⟨_, hacc, hp⟩ := h
  simp only [_root_.AbstractPreprepare.AcceptMessage] at hacc
  have hk := hacc.2.2.2.2.2 (decide_eq_true hl)
  cases hp
  exact hk

end LeaderAuth

end HotStuffRoundRestriction
