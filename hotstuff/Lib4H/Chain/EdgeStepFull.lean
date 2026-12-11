import Lib4H.Chain.JoinKey

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

theorem edgeStep_join {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (r : ChainAPI.Reads) (msgv : Option View) (entersNext : View → Prop)
    (hnodes : ∀ id n, HonestNode st.nodes id n →
      NodeClauses pcall0 codec st n)
    (hnc : NodeCertsChecked pcall0 codec st)
    (hlive : LiveViews st)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hdec' : ∀ id n, HonestNode st.nodes id n → ∀ w,
      ProofDecodes (viewNode (joinNode pcall0 crypto codec st tr id n) w))
    (hq : CheckAnyAgrees pcall0 codec qy st)
    (hvc' : ViewChecksVoted pcall0 codec
      ({ st with extra := joinExtra pcall0 crypto codec st tr,
                 nodes := joinNodes pcall0 crypto codec st tr } : State P))
    (hS : ∀ id n, HonestNode st.nodes id n →
      AbstractChain.LockCovers (interpretNode n) r ∧
      AbstractChain.AcceptCovered (interpretNode n) r)
    (hcnew : ∀ id n, HonestNode st.nodes id n → ∀ v,
      (viewNode (joinNode pcall0 crypto codec st tr id n) v).cvote = true →
      (viewNode n v).cvote = true ∨
      (msgv = some v ∧ ¬ entersNext v ∧ ¬ r.curView () > v))
    (hpnew : ∀ id n, HonestNode st.nodes id n → ∀ u val pay,
      (viewNode (joinNode pcall0 crypto codec st tr id n) u).pvote =
        some (val, pay) →
      (viewNode n u).pvote = some (val, pay) ∨
      (((ChainImplementation.unsealProposal r qy u pay).get ()).isSome = true ∧
        val = ((ChainImplementation.unsealProposal r qy u pay).get ()).get!.1 ∧
        (ChainImplementation.viewReads r qy u).mayVote pay = true ∧
        ((viewNode n u).vproof.isSome = true ∨ msgv = some u ∨
          u ≤ r.curView () ∨
          ∃ v, u = v + 1 ∧ msgv = some v ∧ entersNext v))) :
    let st' : State P := { st with extra := joinExtra pcall0 crypto codec st tr,
                                   nodes := joinNodes pcall0 crypto codec st tr }
    EdgeInvar pcall0 codec st' ∧ VotesInvar pcall0 codec st' ∧
      NodeCertsChecked pcall0 codec st' ∧ LiveViews st' ∧
      (∀ id n', HonestNode st'.nodes id n' → NodeClauses pcall0 codec st' n') := by
  intro st'
  have hnc' : NodeCertsChecked pcall0 codec st' :=
    joinNodes_certsChecked pcall0 crypto codec st tr hlive hnc
  have hlive' : LiveViews st' := joinStep_liveViews pcall0 crypto codec st tr hlive
  have hcheck : ∀ c v, privateCheckAny pcall0 codec (interpretPrivate st) c =
      some v → privateCheckAny pcall0 codec (interpretPrivate st') c = some v :=
    fun c v h => checkAny_stable pcall0 crypto codec st st' tr rfl (Or.inr rfl)
      hvc hnc hvc' hnc' c v h
  have hcl : ∀ id n', HonestNode st'.nodes id n' →
      NodeClauses pcall0 codec st' n' := by
    intro id n' hn'
    obtain ⟨n, hn, rfl⟩ :=
      joinNodes_honest_pre pcall0 crypto codec st tr id n' hn'
    have hold := hnodes id n hn
    exact edgeStep_node pcall0 codec st st' n _ r qy msgv entersNext hold
      (hS id n hn).1 (hS id n hn).2 hq hcheck
      (joinNodes_cvoteLocked pcall0 crypto codec st tr id n)
      (joinNodes_votedHeld pcall0 crypto codec st tr id n)
      (fun h => VoterEntered.joinNodes_voterEntered pcall0 crypto codec st tr id n h
        (hdec' id n hn))
      (hdec' id n hn)
      (hcnew id n hn) (hpnew id n hn)
  obtain ⟨he, hv⟩ := edgeStep_edgeInvar pcall0 codec st' hcl hvc' hnc'
  exact ⟨he, hv, hnc', hlive', hcl⟩

end ChainRestriction
