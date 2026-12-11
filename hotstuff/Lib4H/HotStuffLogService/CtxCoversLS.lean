import Lib4H.HotStuffLogService.NewCertLearned
import Lib4H.HotStuffLogService.Edge

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveClosedLS

open LiveRef LiveTaskLS PrepareCoversInv

variable {M CS P1 P2 Nonce : Type}

theorem ctxPrepareCovers_of (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL))
    (I : Cryptosystem Nonce → Codec.Bytes (Message M CS CL) → State P1 P2 → Prop)
    (hI : ∀ st, I crypto codec st → PrepareCoversLS st) :
    CtxPrepareCovers wf crypto codec I := by
  intro st hst d N evt q _ hN hcs w hw
  obtain ⟨p, hp, hle⟩ := hI st hst d N hN w hw
  exact ⟨p, hcs.2.2.1.trans hp, hle⟩

theorem ctxEntryReached_of (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL))
    (I : Cryptosystem Nonce → Codec.Bytes (Message M CS CL) → State P1 P2 → Prop)
    (hI : ∀ st, I crypto codec st → TimelyBase.EntryBelowCur st) :
    CtxEntryReached wf crypto codec I := by
  intro st hst d N evt q _ hN hcs x hx
  have h := hI st hst d N x hN hx
  show x ≤ q.first.second.curView ()
  rw [hcs.1]
  exact h

def CtxJ : Assemble.AuxInv M CS P1 P2 :=
  fun _ _ st => PrepareCoversLS st ∧ TimelyBase.EntryBelowCur st

theorem auxKept_ctx (wf : Runtime.Message → Bool) :
    Assemble.AuxKept (Nonce := Nonce) (CtxJ (M := M) (CS := CS) (P1 := P1)
      (P2 := P2)) wf :=
  fun pcall0 crypto codec =>
    ⟨fun _ hi _ => ⟨prepareCoversLS_init hi, TimelyFacts.entryBelowCur_init hi⟩,
     fun st tr qy _ hqv hT h =>
      ⟨NewCertLearnedInv.prepareCoversLS_next' wf pcall0 crypto codec st tr qy ⟨hqv, hT⟩ h.1,
       TimelyFacts.entryBelowCur_next wf pcall0 crypto codec st tr qy ⟨hqv, hT⟩ h.2⟩⟩

def _root_.HotStuffLogServiceRestriction.MeasureP.withCtx {O : Type}
    (LP : MeasureP M CS P1 P2 O) : MeasureP M CS P1 P2 O :=
  { LP with extra := auxAnd CtxJ LP.extra }

theorem withCtx_kept {O : Type} {LP : MeasureP M CS P1 P2 O} {wf : Runtime.Message → Bool}
    (h : Assemble.AuxKept (Nonce := Nonce) LP.extra wf) :
    Assemble.AuxKept (Nonce := Nonce) LP.withCtx.extra wf :=
  auxKept_and (auxKept_ctx wf) h

theorem ctxCoversP_withCtx {O : Type} (LP : MeasureP M CS P1 P2 O)
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) :
    CtxCoversP LP.withCtx wf pcall0 crypto codec :=
  ⟨ctxPrepareCovers_of wf crypto codec _ (fun _ h => h.2.1.1),
   ctxEntryReached_of wf crypto codec _ (fun _ h => h.2.1.2)⟩

end LiveClosedLS

end HotStuffLogServiceRestriction
