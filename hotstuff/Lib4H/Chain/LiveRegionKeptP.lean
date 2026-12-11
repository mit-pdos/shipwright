import Lib4H.Chain.LiveClosedP

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveRegionKeptP

variable {M P Nonce : Type}

open LiveRegion LiveRotateP LiveTaskP LiveClosedP

theorem regionTierP_next (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (p : NodeID) (w : View) (htier : RegionTier st)
    (hok : StepOk pcall0 crypto codec st tr qy)
    (hp : APremiseP (interpretPrivateCall pcall0 codec) crypto p w (istate codec st)
      (aTr pcall0 crypto codec st tr qy))
    (hnc : ¬ AConclusion (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
      (aTr pcall0 crypto codec st tr qy)) :
    RegionTier (nextState pcall0 crypto codec st tr qy) ∧
      regionTask (nextState pcall0 crypto codec st tr qy) = regionTask st := by
  have hF : FrontierBounded st := htier.2.2.1
  have hpF := apremiseP_frontier pcall0 crypto codec p w st tr qy hF hp
  have hls := liveStepP_toCore hp.2.2.2.2.2.2.1
  have htw := hpF.2.2.2.2.2.2.2
  have hlk := uncommitted_lacksP pcall0 crypto codec st tr qy p w htier hp
  have hcd : LiveOpenA.CommitDeliversAt pcall0 crypto codec st tr qy w :=
    fun c0 e x he hx hm =>
      childCommitDeliversP pcall0 crypto codec st tr qy p w c0 e x htier hok hp he hx hm
  exact regionTier_next pcall0 crypto codec LiveOpenA.tickpAt_holds st tr qy htier hok hlk
    (LiveTask.syncKept_of pcall0 params crypto codec st tr qy htier hok)
    (LiveOpenB.frontierStays_of pcall0 params crypto codec
      (LiveOpenC.votesEntered_holds pcall0 codec) st tr qy htier hok
      (LiveOpenG.noNewCommitEntry_of pcall0 crypto codec st tr qy w htier hok hp.2.2.1 hls hnc))
    (LiveOpenD.regionExtraKept_of pcall0 crypto codec st tr qy htier hok hls htw hlk)
    (LiveOpenF.quietKept_step pcall0 crypto codec st tr qy htier hok
      (LiveOpenG.quietStepCase_of pcall0 crypto codec st tr qy hF hok hls htw))
    (LiveOpenB.timersKeptLocal_of pcall0 crypto codec st tr qy htier hok)
    (LiveOpenA.uncommittedKept_of pcall0 crypto codec st tr qy w htier hok hlk hcd hnc)

theorem regionKeptP_holds (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : RegionKeptP pcall0 crypto codec := by
  intro st tr qy p w task htier hok hp hnc
  obtain ⟨ht, hrt⟩ := regionTierP_next pcall0 [] crypto codec st tr qy p w htier hok hp hnc
  rw [measureP_region codec p task _ ht, hrt]

theorem liveP_closedA (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (hA : ArrivePendingP pcall0 params crypto codec)
    (p : NodeID) (w : View) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hN : StepNFP pcall0 params crypto codec p w st tr qy) :
    GoalP pcall0 crypto codec p atask st tr qy :=
  liveP_closed'' pcall0 params crypto codec hA (regionKeptP_holds pcall0 crypto codec)
    p w atask st tr qy hN

end LiveRegionKeptP

end ChainRestriction
