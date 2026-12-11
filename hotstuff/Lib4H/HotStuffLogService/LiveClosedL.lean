import Lib4H.HotStuffLogService.PhaseViewsL
import Lib4H.HotStuffLogService.PhaseGhostL
import Lib4H.HotStuffLogService.GhostOpenFacts

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveClosedLS

open LiveRef LiveGlue LiveTaskLS PhaseViewsL ExtraLFacts Measure MeasureV2

variable {M CS P1 P2 Nonce : Type}

theorem xsL_init {pcall0 : PrePrivateCall M CS CL P1 P2} {codec : Codec.Bytes (Message M CS CL)}
    {st : State P1 P2} (hi : ChildInit pcall0 st) : xsL pcall0 codec st :=
  ⟨extraL_init _ hi, ExtraL2Facts.extraL2_init hi⟩

theorem xsL_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hI : InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy) (hx : ExtraX reqValue wf st)
    (h : xsL pcall0 codec st) :
    xsL pcall0 codec (nextState wf pcall0 crypto codec st tr qy) :=
  ⟨extraL_next wf pcall0 crypto codec st tr qy hI hq h.1,
   ExtraL2Facts.extraL2_next wf pcall0 crypto codec st tr qy hI hq h.1 hx.2.2.2.2.2.2.1
    hx.2.2.2.2.2.2.2.2.2.1 h.2⟩

section Steps

variable {wf : Runtime.Message → Bool} {pcall0 : PrePrivateCall M CS CL P1 P2}
  {params : List (Option ImplParameters)} {crypto : Cryptosystem Nonce}
  {codec : Codec.Bytes (Message M CS CL)}

theorem ghostStepL :
    GhostStepAt (lsPXL wf pcall0 codec) wf pcall0 params crypto codec :=
  ghostStepX (lsVGL wf pcall0 codec) (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ h => h.1)
    (fun st _ _ _ _ _ hp =>
      let hX := extraLL_of hp.2.1
      sendCoversLock_of pcall0 codec st hX.2.2.2.2.2.2.2.2.2.1 hX.2.2.2.2.2.2.2.2.2.2)
    (fun st tr qy h src cnt hp hpos hg _ => by
      have hX := extraLL_of hp.2.1
      obtain ⟨hx, -, -, -, -, -, -, -, hT, hxL, hL2⟩ := hX
      have hI := hp.1
      have hq : StepQueryValid pcall0 crypto codec st tr qy := ⟨hp.2.2.1, hp.2.2.2.1⟩
      have hall : AllHold st (nextKey st h src) := hp.2.2.2.2.1.2
      obtain ⟨ns, hsrc⟩ := honest_of_aComp_pos hpos
      exact PhaseGhostL.ghostSrcProposesL wf pcall0 crypto codec st tr qy h src hg hall
        hT.2.2.2.2.2 hI.2.2.2.2.2.1 (decRecKey_of hxL) (ExtraL2Facts.decRecCover_of hL2)
        hT.2.2.2.2.2.2.1 (DecidedAuth.decidedKeyExec_of hI.1.1)
        (hsz_of pcall0 codec st hxL hall hsrc)
        (srcPickExp_of wf pcall0 crypto codec st tr qy h src hI hq hx hxL hL2 hg.2.2.2.1))

theorem lsLiveOpen_L :
    LsLiveOpen (lsPXL wf pcall0 codec) wf pcall0 params crypto codec :=
  lsLiveOpen_with (lsVGL wf pcall0 codec) viewsStepL ghostStepL

end Steps

end LiveClosedLS

end HotStuffLogServiceRestriction
