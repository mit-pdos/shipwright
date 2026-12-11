import Lib4H.HotStuffLogService.PhaseViewsX
import Lib4H.HotStuffLogService.RunExec

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace SendOrigin

open Measure MeasureV2 MeasureV3 ExecKey

variable {M CS P1 P2 Nonce : Type}

def Origin (value : ViewProof → ProtocolDefinitions.Value) (wf : Runtime.Message → Bool)
    (size : NodeID) (ex : AbstractChain.ExtraState P1) (b : HotStuffBlock.Block)
    (k : RClientsAPI.Key) : Prop :=
  (∃ e, (∀ j, j < e → ∃ blk, DecidedBlock ex j blk) ∧
    canonExpected value wf size ex e k.1 = k.2 ∧
    (e ≤ b.height ∨ ∃ blk, DecidedBlock ex b.height blk ∧ blk ≠ b)) ∧
  ∀ w, HotStuffBlock.valueOf b value = some w →
    k.1 < size ∧ wf (ClientValueCodec.decode w).pay = true

def SendOriginInv (value : ViewProof → ProtocolDefinitions.Value) (wf : Runtime.Message → Bool)
    (size : NodeID) (st : State P1 P2) : Prop :=
  ∀ u val pf b k, (Ex st).send u = some (val, some pf) → AbstractChain.blockOf val = some b →
    blockKey value b = some k → Origin value wf size (Ex st) b k

def NewSendOrigin (value : ViewProof → ProtocolDefinitions.Value) (wf : Runtime.Message → Bool)
    (size : NodeID) (st st' : State P1 P2) : Prop :=
  ∀ u val pf b k, (Ex st).send u = none → (Ex st').send u = some (val, some pf) →
    AbstractChain.blockOf val = some b → blockKey value b = some k →
    (∃ d n', HonestNode st'.nodes d n' ∧ ExecutionLedger.expected n'.second.ledger k.1 = k.2 ∧
      (n'.second.ledger.exec ≤ b.height ∨ ¬ DecidedBlock (Ex st') b.height b)) ∧
    ∀ w, HotStuffBlock.valueOf b value = some w →
      k.1 < size ∧ wf (ClientValueCodec.decode w).pay = true

def NewSendOriginStep (wf : Runtime.Message → Bool) : Prop :=
  ∀ (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query),
    LiveRef.InvarLive wf pcall0 crypto codec st → LiveRef.StepQueryValid pcall0 crypto codec st tr qy →
    NewSendOrigin reqValue wf (clSt st).extra.params.issuers st
      (nextState wf pcall0 crypto codec st tr qy)

theorem origin_mono {value : ViewProof → ProtocolDefinitions.Value} {wf : Runtime.Message → Bool}
    {size : NodeID} {ex ex' : AbstractChain.ExtraState P1}
    (hstab : ∀ m b, DecidedBlock ex m b → DecidedBlock ex' m b) (hu : Uniq ex) (hu' : Uniq ex')
    {b : HotStuffBlock.Block} {k : RClientsAPI.Key} (h : Origin value wf size ex b k) :
    Origin value wf size ex' b k := by
  obtain ⟨⟨e, hdec, hc, hle⟩, hw⟩ := h
  refine ⟨⟨e, fun j hj => ?_, ?_, ?_⟩, hw⟩
  · obtain ⟨blk, hb⟩ := hdec j hj
    exact ⟨blk, hstab _ _ hb⟩
  · rw [← hc]
    unfold canonExpected
    refine congrFun (canonRun_congr wf size _ fun j hj => ?_) k.1
    obtain ⟨blk, hb⟩ := hdec j hj
    exact (decLog_stable value hstab hu hu' hb).symm
  · rcases hle with hle | ⟨blk, hblk, hne⟩
    · exact Or.inl hle
    · exact Or.inr ⟨blk, hstab _ _ hblk, hne⟩

theorem sendOriginInv_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (value : ViewProof → ProtocolDefinitions.Value) (wf : Runtime.Message → Bool) (size : NodeID)
    (hi : ChildInit pcall0 st) : SendOriginInv value wf size st := by
  obtain ⟨⟨_, _, hsend, _⟩, _, _⟩ := hi
  intro u val pf b k hs
  have h1 : ((Ex st).send u).isNone = true := hsend u
  rw [hs] at h1
  cases h1

theorem sendOriginInv_next (wf : Runtime.Message → Bool) (size : NodeID)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (hsize : (clSt st).extra.params.issuers = size)
    (hc : ExpectedCanon reqValue wf size st)
    (hnew : NewSendOrigin reqValue wf size st
      (nextState wf pcall0 crypto codec st tr qy))
    (h : SendOriginInv reqValue wf size st) :
    SendOriginInv reqValue wf size (nextState wf pcall0 crypto codec st tr qy) := by
  have hstab := LiveClosedLS.decided_stab wf pcall0 crypto codec st tr qy
  have hu : Uniq (Ex st) := LogFacts.decided_unique hinv.1
  have hu' := (InvarAuthStep.decidedUnique_next wf pcall0 crypto codec st tr qy hinv).2
  have hc' := expectedCanon_next wf size pcall0 crypto codec st tr qy hinv hqv hsize hc
  intro u val pf b k hs hb hk
  cases h0 : (Ex st).send u with
  | some x =>
    have hx : x = (val, some pf) :=
      Option.some.inj ((sendsKept_next wf pcall0 crypto codec st tr qy u x h0).symm.trans hs)
    subst hx
    exact origin_mono hstab hu hu' (h u val pf b k h0 hb hk)
  | none =>
    obtain ⟨⟨d, n', hn', hexp, hle⟩, hw⟩ := hnew u val pf b k h0 hs hb hk
    obtain ⟨hcan, hbelow⟩ := hc' d n' hn'
    have hdec : ∀ j, j < n'.second.ledger.exec → ∃ blk,
        DecidedBlock (Ex (nextState wf pcall0 crypto codec st tr qy)) j blk := by
      intro j hj
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hbelow j hj)
      obtain ⟨blk, hblk, -⟩ := decLog_decided _ (logOf_decLog _
        (LedgerStep.ledgerLogged_next wf pcall0 crypto codec st tr qy hinv hqv hn' j v hv))
      exact ⟨blk, hblk⟩
    refine ⟨⟨n'.second.ledger.exec, hdec, ?_, ?_⟩, hw⟩
    · rw [← hcan k.1]
      exact hexp
    · by_cases hl : n'.second.ledger.exec ≤ b.height
      · exact Or.inl hl
      · right
        obtain ⟨blk, hblk⟩ := hdec b.height (Nat.lt_of_not_le hl)
        refine ⟨blk, hblk, fun he => ?_⟩
        subst he
        rcases hle with hle | hnd
        · exact hl hle
        · exact hnd hblk

theorem honestSendOrigin_of {value : ViewProof → ProtocolDefinitions.Value}
    {wf : Runtime.Message → Bool} {size : NodeID} {st : State P1 P2} (hu : Uniq (Ex st))
    (h : SendOriginInv value wf size st) : MeasureV4.HonestSendOrigin value wf size st := by
  intro u val pf b k hs hb hk hd
  obtain ⟨⟨e, -, hc, hle⟩, hw⟩ := h u val pf b k hs hb hk
  rcases hle with hle | ⟨blk, hblk, hne⟩
  · exact ⟨⟨e, hle, hc⟩, hw⟩
  · exact absurd (hu _ _ _ hblk hd) hne

end SendOrigin

end HotStuffLogServiceRestriction
