import Lib4H.HotStuffLogService.Recorded

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

theorem query_condition {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (params : List (Option ImplParameters)) :
    let ee := refinement wf pcall0 params crypto
    let cvx := childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)
    let avx := aVx (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf
    ProofBuilder.TransparentSemiReducedConditionsQuery crypto codec ee.Invar
      (cvx.Qyp crypto codec pcall0)
      (avx.Qyp crypto codec (interpretPrivateCall wf pcall0)) ee.refst ee.refn
      (HotStuffLogServiceImplementation.interface wf) := by
  intro ee cvx avx st id evt qy hh
  obtain ⟨hinv, ⟨hch, hcs⟩, hcl⟩ := hh
  show ifHonest _ id _ True
  unfold ifHonest
  split
  · rename_i m hm
    obtain ⟨n, hn, rfl⟩ := honest_semiInterpret hm
    have hcl' : AbstractRClients.QueryValidHelper (clSt st) id qy.second
        n.second := by
      have h : AbstractRClients.QueryValid (clPC pcall0 codec) (clCodec codec)
          (clSt st) id qy.second := hcl
      unfold AbstractRClients.QueryValid at h
      rw [ifHonest_of_honestNode (show HonestNode (clSt st).nodes id n.second
        from honest_nodes2 hn)] at h
      exact h.1
    have hcs' : AbstractChainState.QueryValidHelper evt qy.first.second
        n.first.second := by
      have h : AbstractChainState.QueryValid (csSt st) id evt
          qy.first.second := hcs
      unfold AbstractChainState.QueryValid at h
      rwa [ifHonest_of_honestNode (show HonestNode (csSt st).nodes id
        n.first.second from honest_nodes2 (honest_nodes1 hn))] at h
    have hch1 := (hch.1 n.first.first (honest_nodes1 (honest_nodes1 hn))).1
    have hsec : AbstractChain.CheckAnySecure (chainPC pcall0 codec)
        (chainSt st) := hch.2.2.2.2.1
    refine query_helper wf pcall0 codec _ (clSt st) id evt qy n rfl hcl'
      (fun chk => ?_)
    exact (decision_eq wf codec evt qy chk (chainPC pcall0 codec) (chainSt st)
      (clSt st) id n hch1 hcs' hcl').trans
      (recorded_eq wf pcall0 codec params st hsec hinv.2.1 hn
        (hinv.2.2.2 id n hn).1 _ rfl evt chk).symm
  · trivial

end HotStuffLogServiceRestriction
