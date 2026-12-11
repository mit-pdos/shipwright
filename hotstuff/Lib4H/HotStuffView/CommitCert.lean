import Lib4H.HotStuffView.Spec

open Runtime (NodeID Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open Classical

namespace AbstractHotStuffView

variable {Private Message : Type}

theorem commitReceive_certified (pcall : PrivateCall Private)
    (codec : Codec.Bytes Message) (st : State Private) (id : NodeID)
    (evt : Event) (query : HotStuffViewAPI.Query)
    (hq : QueryValid pcall codec st id evt query) {node : Node}
    (hn : HonestNode st.nodes id node) (unseal_ : PreprepareAPI.UnsealQ)
    {msg : Runtime.Message} {sigs : List Signature}
    (hevt : evt = .message msg sigs)
    (h : CommitReceiveTransitionOk codec pcall (proxy st node) id evt
      unseal_) :
    ∃ cert : ValueCertificate, cert.view = st.extra.params.view ∧
      pcall.ccertx st.extra.priv cert =
        some (pcall.commit (HotStuffRoundAPI.checkViewProof unseal_)
          st.extra.priv id msg sigs).get!.2 := by
  obtain ⟨r0⟩ : Nonempty HotStuffViewAPI.Reads := inferInstance
  let r : HotStuffViewAPI.Reads := { r0 with unseal_ := unseal_ }
  have hnc := ((hq.1.1 node hn).1 r)
  obtain ⟨hiff, hok⟩ := hnc
  have hs := hiff.mpr h
  obtain ⟨-, hval, hview, hcx⟩ := hok hs
  refine ⟨(query.nowCommit r).get!.1, hview, ?_⟩
  change pcall.ccertx st.extra.priv (query.nowCommit r).get!.1 =
    some (query.nowCommit r).get!.2 at hcx
  change (query.nowCommit r).get!.2 = st.extra.send.get!.1 at hval
  rw [hcx, hval]
  subst hevt
  obtain ⟨-, -, -, -, hcv, -⟩ := h
  exact congrArg some hcv.symm

end AbstractHotStuffView
