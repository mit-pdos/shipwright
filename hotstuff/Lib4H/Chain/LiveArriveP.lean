import Lib4H.Chain.LiveRegionKeptP

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveArriveP

variable {M P Nonce : Type}

open LiveRegion LiveRotateP LiveTaskP LiveClosedP

theorem arrNF_ofP (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (p : NodeID) (w : View) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hN : StepNFP pcall0 params crypto codec p w st tr qy)
    (hs : st.stable = true) (hy : SyncOk st) (hF : FrontierBounded st)
    (hR : ¬ RegionAt st (frontier st))
    (hF' : FrontierBounded (nextState pcall0 crypto codec st tr qy))
    (hfr : frontier (nextState pcall0 crypto codec st tr qy) = frontier st + 1)
    (hPP : PrimedP st p (frontier st)) :
    LiveOpenE.ArrNF pcall0 params crypto codec (.decideF w) st tr qy :=
  ⟨hN.1, ⟨hN.2.1.toCore, hN.2.2, p, hPP.1.1, hN.2.1.2.2.2.2.2.2.1⟩, hs, hy, hF, hR, trivial,
    hF', hfr, ⟨⟨p, hPP.1.1, hPP.1.2⟩, trivial, hPP.2.1, hPP.2.2, trivial⟩⟩

theorem arrivePendingP_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : ArrivePendingP pcall0 params crypto codec := by
  intro p w st tr qy hN hs hy hF hR _hPR hF' hfr hPP
  have hNN := arrNF_ofP pcall0 params crypto codec p w st tr qy hN hs hy hF hR hF' hfr hPP
  by_cases hE : LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st + 1)
  · exact Or.inl (LiveOpenH.arriveHeardRegion_holds pcall0 params crypto codec
      (LiveOpenM.arriveHeardStep_holds pcall0 params crypto codec
        (LiveRelayArrive.arriveProposal_holds pcall0 params crypto codec))
      (LiveOpenH.arriveHeardTimers_holds pcall0 params crypto codec)
      (LiveOpenG.arriveQuiet_holds pcall0 params crypto codec) (.decideF w) st tr qy hNN hE)
  · exact Or.inr (LiveRelayLive.arrive_pendingR_final pcall0 params crypto codec
      (.decideF w) st tr qy hNN hE)

theorem liveP_closed (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (p : NodeID) (w : View) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hN : StepNFP pcall0 params crypto codec p w st tr qy) :
    GoalP pcall0 crypto codec p atask st tr qy :=
  LiveRegionKeptP.liveP_closedA pcall0 params crypto codec
    (arrivePendingP_holds pcall0 params crypto codec) p w atask st tr qy hN

end LiveArriveP

end ChainRestriction
