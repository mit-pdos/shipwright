import Lib4H.HotStuffLogService.SrcPick
import Lib4H.HotStuffLogService.RunExec
import Lib4H.HotStuffLogService.NodeStep

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace DecidedAuth

open MeasureV3 _root_.HotStuffLogServiceRestriction.Measure

variable {M CS P1 P2 Nonce : Type}

def DecidedWf (value : ViewProof → ProtocolDefinitions.Value) (wf : Runtime.Message → Bool)
    (st : State P1 P2) : Prop :=
  ∀ h b w, DecidedBlock (Ex st) h b → HotStuffBlock.valueOf b value = some w →
    ClientValueCodec.isBatch w = false ∧ wf (ClientValueCodec.decode w).pay = true

theorem execAt_single (wf : Runtime.Message → Bool) (size : NodeID)
    {L : Nat → Option ViewValue} {h : Nat} {w : ProtocolDefinitions.Value} {k : RClientsAPI.Key}
    (hw : L h = some (some w)) (hnb : ClientValueCodec.isBatch w = false)
    (hkey : ClientValueCodec.keyOf (ClientValueCodec.decode w) = k) (hsz : k.1 < size)
    (hc : ExecKey.canonRun wf size L h k.1 = k.2)
    (hwf : wf (ClientValueCodec.decode w).pay = true) :
    ExecKey.ExecAt wf size L h k := by
  have hs : (ClientValueCodec.decode w).src = k.1 := congrArg Prod.fst hkey
  have hcnt : (ClientValueCodec.decode w).cnt = k.2 := congrArg Prod.snd hkey
  unfold ExecKey.ExecAt
  rw [hw]
  simp only [ExecKey.slotRun, ClientValueCodec.decodeBatch, hnb, Bool.false_eq_true, ite_false]
  rw [ExecKey.batchRun, ite_eq_left ?_]
  · rw [← hkey]; simp [ClientValueCodec.keyOf]
  · rw [hs]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨hsz, ?_⟩, hwf⟩
    rw [hcnt, hc]

theorem decidedWf_of {wf : Runtime.Message → Bool}
    {pcall0 : PrePrivateCall M CS CL P1 P2} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes (Message M CS CL)} {st : State P1 P2}
    (hinv : Invar wf pcall0 crypto codec st) : DecidedWf reqValue wf st := by
  intro h b w hbd hbw
  obtain ⟨_, _, u, -, -, hcert, -, -⟩ := id hbd
  unfold HotStuffBlock.valueOf at hbw
  obtain ⟨rq, hrq, hrw⟩ := Option.map_eq_some_iff.1 hbw
  obtain ⟨p, v, hun, hwf, -, hvb⟩ := hinv.2.2.1.1 u b rq hcert hrq
  have hv : reqValue rq = v := by
    simp [reqValue, RClientsImplementation.valueOfRequest, hun]
  rw [← hrw, hv]
  exact ⟨hvb, hwf⟩

theorem decidedKeyExec_holds {value : ViewProof → ProtocolDefinitions.Value}
    {wf : Runtime.Message → Bool} {size : NodeID} {st : State P1 P2}
    (hdw : DecidedWf value wf st) (hu : ExecKey.Uniq (Ex st)) :
    SrcPick.DecidedKeyExec value wf size st := by
  intro s b k hb hbk hsz hce
  unfold blockKey HotStuffLogServiceImplementation.keyOf at hbk
  obtain ⟨w, hw, hkw⟩ := Option.map_eq_some_iff.1 hbk
  obtain ⟨hnb, hwf⟩ := hdw s b w hb hw
  have hlog : ExecKey.decLog value (Ex st) s = some (some w) := by
    simp [ExecKey.decLog, ExecKey.decidedBlock_eq hu hb, hw]
  exact execAt_single wf size hlog hnb hkw hsz hce hwf

theorem decidedKeyExec_of {wf : Runtime.Message → Bool}
    {pcall0 : PrePrivateCall M CS CL P1 P2} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes (Message M CS CL)} {st : State P1 P2} {size : NodeID}
    (hinv : Invar wf pcall0 crypto codec st) :
    SrcPick.DecidedKeyExec reqValue wf size st :=
  decidedKeyExec_holds (decidedWf_of hinv) (LogFacts.decided_unique hinv.1)

theorem srcPickRest_of_wf {wfL : Runtime.Message → Bool} {size : NodeID}
    {pcall0 : PrePrivateCall M CS CL P1 P2}
    (p src : NodeID) (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query)
    (hinv : Invar wfL pcall0 crypto codec st)
    (hkey : SrcPick.DecRecKey reqValue st) (hda : ClientsMarks.DecidedAboveExec st)
    (hc : ExecKey.ExpectedCanon reqValue wfL size st)
    (hnot : ¬ ExecKey.ExecKey reqValue wfL size (Ex st) (nextKey st p src))
    (hsz : src < size)
    (hE : SrcPick.SrcPickExp (M := M) (CS := CS) p src wf crypto codec st tr qy) :
    LiveClosedLS.SrcPickRest (M := M) (CS := CS) p src wf crypto codec st tr qy :=
  SrcPick.srcPickRest_of p src wf crypto codec st tr qy hkey hda (decidedKeyExec_of hinv) hc hnot
    hsz hE

end DecidedAuth

end HotStuffLogServiceRestriction
