import Lib4H.HotStuffLogService.PhaseViewsAhead
import Lib4H.HotStuffLogService.DecidedAuth

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace AheadFacts

open Measure MeasureV3 AheadCount PhaseViews LearnTargets PhaseViewsAhead

variable {M CS P1 P2 Nonce : Type}

def ArrivalsAboveExpected (st : State P1 P2) : Prop :=
  ∀ id n, HonestNode st.nodes id n → ∀ x ∈ n.second.arrivals,
    ExecutionLedger.expected n.second.ledger x.1 ≤ x.2

section Pure

variable {value : ViewProof → ProtocolDefinitions.Value} {wf : Runtime.Message → Bool}
  {size : NodeID}

theorem exec_le_execHeight {st : State P1 P2} (hc : ExecKey.ExpectedCanon value wf size st)
    {id : NodeID} {n : Node} (hn : HonestNode st.nodes id n) {x : RClientsAPI.Key}
    (hx : ExecKey.ExecKey value wf size (Ex st) x)
    (ha : ExecutionLedger.expected n.second.ledger x.1 ≤ x.2) :
    n.second.ledger.exec ≤ execHeight value wf size (Ex st) x := by
  unfold execHeight
  rw [dif_pos hx]
  apply Nat.le_of_not_lt
  intro hlt
  have hcnt := (ExecKey.execAt_counter wf size (Nat.find_spec hx)).2
  have hm := ExecKey.canonRun_mono wf size (ExecKey.decLog value (Ex st)) x.1
    (Nat.succ_le_of_lt hlt)
  have he := (hc id n hn).1 x.1
  unfold ExecKey.canonExpected at he
  have h2 : ExecKey.canonRun wf size (ExecKey.decLog value (Ex st)) n.second.ledger.exec x.1
      ≤ x.2 := he ▸ ha
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hcnt (Nat.le_trans hm h2))

theorem targetsAboveExec_of {st : State P1 P2} (k0 : RClientsAPI.Key)
    (hc : ExecKey.ExpectedCanon value wf size st) (hda : ClientsMarks.DecidedAboveExec st)
    (har : ArrivalsAboveExpected st) :
    TargetsAboveExec value wf size st k0 := by
  intro id n hn h hh
  have hn' := nodeAt_iff.mp hn
  unfold targets at hh
  rcases List.mem_append.1 hh with hh | hh
  · rcases List.mem_append.1 hh with hh | hh
    · unfold PendI at hh
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hh
      obtain ⟨hxa, hxe⟩ := List.mem_filter.1 hx
      have hxarr : x ∈ n.second.arrivals := by
        unfold aheadOf aheadL at hxa
        split at hxa
        · exact (List.takeWhile_sublist _).subset hxa
        · simp at hxa
      exact exec_le_execHeight hc hn' (of_decide_eq_true hxe) (har id n hn' x hxarr)
    · unfold PendII at hh
      split at hh
      · next hcond => rw [List.mem_singleton.1 hh]; exact hcond.2.2
      · simp at hh
  · unfold PendIII at hh
    split at hh
    · next s hs =>
      split at hh
      · rw [List.mem_singleton.1 hh]; exact hda id n hn' _ _ hs
      · simp at hh
    · simp at hh

theorem newDecidedExec_of {st : State P1 P2} (k0 : RClientsAPI.Key)
    (hkey : SrcPick.DecRecKey value st) (hdke : SrcPick.DecidedKeyExec value wf size st)
    (hsz : k0.1 < size)
    {id : NodeID} {n' : Node} (hn' : HonestNode st.nodes id n') (c : AbstractRClients.Node) :
    NewDecidedExec value wf size (Ex st) c n'.second k0 := by
  intro s hs _ hce
  obtain ⟨b, hb, hbk⟩ := hkey id n' hn' k0 s hs
  exact ⟨s, hdke s b k0 hb hbk hsz hce⟩

theorem newDecided_field {st st' : State P1 P2} (k0 : RClientsAPI.Key)
    (hkey : SrcPick.DecRecKey value st') (hdke : SrcPick.DecidedKeyExec value wf size st')
    (hsz : k0.1 < size) :
    ∀ id n n', nodeAt st id = some n → nodeAt st' id = some n' →
      NewDecidedExec value wf size (Ex st') n.second n'.second k0 :=
  fun _ n _ _ hn' => newDecidedExec_of k0 hkey hdke hsz (nodeAt_iff.mp hn') n.second

end Pure

section Steps

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

theorem targetsAboveExec_next (size : NodeID) (k0 : RClientsAPI.Key)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (hsize : (clSt st).extra.params.issuers = size)
    (hc : ExecKey.ExpectedCanon reqValue wf size st)
    (hda : ClientsMarks.DecidedAboveExec st)
    (har' : ArrivalsAboveExpected (nextState wf pcall0 crypto codec st tr qy)) :
    TargetsAboveExec reqValue wf size
      (nextState wf pcall0 crypto codec st tr qy) k0 :=
  targetsAboveExec_of k0 (ExecKey.expectedCanon_next wf size pcall0 crypto codec st tr qy hinv
    hqv.1 hsize hc) (ClientsMarks.decidedAboveExec_next wf pcall0 crypto codec st tr qy hda) har'

end Steps

end AheadFacts

end HotStuffLogServiceRestriction
