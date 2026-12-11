import Lib4H.HotStuffLogService.LearnArms

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LearnArms2

open IndepFacts LiveRef LiveGlue LiveViews LiveTaskLS PhaseCover CoverFacts MeasureV3

variable {M CS P1 P2 Nonce : Type}

theorem honestCommitPCs_of {wf : Runtime.Message → Bool} {pcall0 : PrePrivateCall M CS CL P1 P2}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (Message M CS CL)}
    {st : State P1 P2} (hI : InvarLive wf pcall0 crypto codec st) :
    LearnArms.HonestCommitPCs st := by
  intro id x cv hx hq
  obtain ⟨n, hn, rfl⟩ := IndepFacts.honest_cs_back hx
  obtain ⟨hP, -, hPC⟩ := (hI.1.1.2.2.2 id n hn).1.2.commitQC cv hq
  exact ⟨hP.2.1, hP.2.2, hPC⟩

theorem honestCommitMono_of {wf : Runtime.Message → Bool} {pcall0 : PrePrivateCall M CS CL P1 P2}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (Message M CS CL)}
    {st : State P1 P2} (hI : InvarLive wf pcall0 crypto codec st) :
    LearnArms.HonestCommitMono st := by
  intro id id' x x' cv cv' b hx hx' hq hq' hle hb
  obtain ⟨n, hn, rfl⟩ := IndepFacts.honest_cs_back hx
  obtain ⟨n', hn', rfl⟩ := IndepFacts.honest_cs_back hx'
  obtain ⟨hP, -, hPC⟩ := (hI.1.1.2.2.2 id n hn).1.2.commitQC cv hq
  obtain ⟨hP', -, -⟩ := (hI.1.1.2.2.2 id' n' hn').1.2.commitQC cv' hq'
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hP'.2.1
  refine ⟨b', hb', ?_⟩
  exact commitHeight_mono_at hI.1.1.1 hPC (hP.2.2.trans hb) (hP'.2.2.trans hb') hle

theorem sendsHonest_of
    (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) : LearnArms.SendsHonest wf crypto codec st tr qy := by
  intro k
  generalize JoinStep.csTr wf crypto codec st tr qy = T
  unfold AbstractChainState.SendsCommit
  cases hb : T.base with
  | global g => simp
  | local_ d ctx l =>
    cases l with
    | timeout t => intro h; exact ⟨d, ctx, _, h.1.choose, rfl, h.1.choose_spec⟩
    | _ => simp

end LearnArms2
end HotStuffLogServiceRestriction
