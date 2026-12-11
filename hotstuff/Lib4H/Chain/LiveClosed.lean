import Lib4H.Chain.LiveTask
import Lib4H.Chain.LiveOpenA
import Lib4H.Chain.LiveOpenB
import Lib4H.Chain.LiveOpenC
import Lib4H.Chain.LiveOpenD
import Lib4H.Chain.LiveOpenE
import Lib4H.Chain.LiveOpenF
import Lib4H.Chain.LiveOpenG
import Lib4H.Chain.LiveOpenH
import Lib4H.Chain.LiveOpenI
import Lib4H.Chain.LiveOpenJ
import Lib4H.Chain.LiveOpenK
import Lib4H.Chain.LiveOpenL
import Lib4H.Chain.LiveOpenM
import Lib4H.Chain.LiveOpenN
import Lib4H.Chain.LiveOpenO
import Lib4H.Chain.LiveOpenQ
import Lib4H.Chain.LiveOpenS
import Lib4H.Chain.LiveOpenT
import Lib4H.Chain.StaticLaws
import Lib4H.Chain.LiveRelayLaws
import Lib4H.Chain.LiveRelayLive
import Lib4H.Chain.LiveRelayAssemble
import Lib4H.Chain.LiveRelayArrive

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveClosed

variable {M P Nonce : Type}

structure LiveOpenFinal (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop where
  newTasks : LiveTask.NewTaskCond pcall0 params crypto codec
  precommitVoters : KeptExtra.PrecommitVotersKept pcall0 params crypto codec

theorem liveOpen_of_final (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (_h : LiveOpenFinal pcall0 params crypto codec) :
    LiveTask.LiveOpen pcall0 params crypto codec := by
  have votesEntered := LiveOpenC.votesEntered_holds pcall0 codec
  have invarKept := StaticLawsThms.invarKept_of_view pcall0 params crypto codec
  have beyondClean := LiveOpenS.beyondCleanInvar' pcall0 codec
    (LiveOpenS.unenteredCleanInvar_holds pcall0 codec)
    (LiveOpenS.unenteredVStableInvar_holds pcall0 codec)
  have deadlineStep := LiveOpenO.deadlineStep_of pcall0 params crypto codec
    (LiveOpenQ.deadlineAcquire_holds pcall0 params crypto codec)
  have arriveHeardStep := LiveOpenM.arriveHeardStep_holds pcall0 params crypto codec
    (LiveRelayArrive.arriveProposal_holds pcall0 params crypto codec)
  have arriveQuiet := LiveOpenG.arriveQuiet_holds pcall0 params crypto codec
  have arriveHeardRegion := LiveOpenH.arriveHeardRegion_holds pcall0 params crypto codec
    arriveHeardStep (LiveOpenH.arriveHeardTimers_holds pcall0 params crypto codec)
    arriveQuiet
  have togo_bound := LiveOpenT.togo_bound_of_consecutive pcall0 params crypto codec
    (fun _ hI => hI.2.2.2.2.consecutive)
  exact
    { votesEntered := votesEntered
      primedKept := LiveOpenI.primedKeptS_holds pcall0 params crypto codec invarKept
        beyondClean deadlineStep
      rotate := fun atask st tr qy hpre hnf hs hy hF hR hP =>
        { good_iff := LiveOpenA.good_iff_holds pcall0 params crypto codec atask st tr qy
            hpre hnf hs hy hF hR hP
          fresh_primed := LiveOpenI.fresh_primed_holds pcall0 params crypto codec
            invarKept beyondClean deadlineStep atask st tr qy hpre hnf hs hy hF hR hP
          arrive_pending := fun hF' hfr hPr => by
            have hN : LiveOpenE.ArrNF pcall0 params crypto codec atask st tr qy :=
              LiveOpenE.ArrNF.ofOld pcall0 params crypto codec atask st tr qy hpre hnf hs hy hF hR hF' hfr hPr
            by_cases hE : LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st + 1)
            · exact Or.inl (arriveHeardRegion atask st tr qy hN hE)
            · exact Or.inr (LiveRelayLive.arrive_pendingR_final pcall0 params crypto codec
                atask st tr qy hN hE)
          fair_delivers := fun hc _ _ =>
            LiveOpenD.fair_delivers_holds pcall0 params crypto codec atask st tr qy
              hpre hnf hs hF hc
          togo_bound := togo_bound atask st tr qy hpre hnf hs hy hF hR hP }
      frontierStays := LiveOpenB.frontierStays_holds pcall0 params crypto codec
        votesEntered (LiveOpenG.noNewCommitEntry_holds pcall0 crypto codec)
      regionExtraKept := LiveOpenD.regionExtraKept_holds pcall0 crypto codec
      quietKept := LiveOpenF.quietKept_of pcall0 crypto codec
        (LiveOpenG.quietStepCases_holds pcall0 crypto codec)
      tickpAt := LiveOpenA.tickpAt_holds
      timersKeptLocal := LiveOpenB.timersKeptLocal_holds pcall0 crypto codec
      uncommittedKept := LiveOpenA.uncommittedKept_holds pcall0 crypto codec
      pendingRFrontierKept := LiveOpenB.pendingRFrontierKept_holds pcall0 params crypto codec
        votesEntered (LiveOpenE.pendingRUncommitted_proved pcall0 codec)
      pendingRExit := fun st tr qy w hps hs hy hF hP hfr hE =>
        LiveRelayAssemble.pendingR_exit_final pcall0 params crypto codec
          st tr qy w hps hs hy hF hP hfr hE
      pendingRKept := fun st tr qy w hps hs hy hF hP hfr hE =>
        LiveRelayKept.pendingR_kept_holds pcall0 params crypto codec st tr qy w
          ⟨hps, hs, hy, hF, hP, hfr, hE⟩
      pendingRUnfair := fun st tr qy hlive hs hF hP hE =>
        LiveRelay.pendingR_unfair pcall0 crypto codec st tr qy hlive hs hF hP hE
      leaderIdKept := fun st tr qy hlive w => by
        simp [leaderId, LiveRelay.leaderAt_next pcall0 crypto codec st tr qy hlive w]
      newTasks := _h.newTasks
      precommitVoters := _h.precommitVoters }

theorem proof_ok_closed [DecidableEq M]
    (hopen : ∀ (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
      (addr : EnumeratedNetwork.Addresses crypto.members)
      (codec : Codec.Bytes (View × M))
      (params : List (Option ChainAPI.Parameters)),
      ChainFrom (crypto.directory addr) params →
      LiveOpenFinal pcall0 params crypto codec) :
    ProofBuilder.EdgeOk (proof (M := M) (P := P) (Nonce := Nonce)) :=
  LiveTask.proof_ok_live fun pcall0 crypto addr codec params hc =>
    liveOpen_of_final pcall0 params crypto codec (hopen pcall0 crypto addr codec params hc)

theorem proof_from_closed [DecidableEq M]
    (hopen : ∀ (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
      (addr : EnumeratedNetwork.Addresses crypto.members)
      (codec : Codec.Bytes (View × M))
      (params : List (Option ChainAPI.Parameters)),
      ChainFrom (crypto.directory addr) params →
      LiveOpenFinal pcall0 params crypto codec) :
    ProofBuilderImplementation.EdgeFrom ChainFrom ViewsJoinFrom
      (proof (M := M) (P := P) (Nonce := Nonce)) :=
  LiveTask.proof_from_live fun pcall0 crypto addr codec params hc =>
    liveOpen_of_final pcall0 params crypto codec (hopen pcall0 crypto addr codec params hc)

end LiveClosed

end ChainRestriction
