import Lib4H.HotStuffLogService.Proof

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace Assemble

variable {M CS P1 P2 Nonce : Type}

abbrev AuxInv (M CS P1 P2 : Type) :=
  PrePrivateCall M CS CL P1 P2 → Codec.Bytes (Message M CS CL) →
    State P1 P2 → Prop

def InvarJ (J : AuxInv M CS P1 P2) (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) : EdgeInv M CS P1 P2 Nonce :=
  fun crypto codec st => InvarL wf pcall0 crypto codec st ∧ J pcall0 codec st

noncomputable def refinementJ (J : AuxInv M CS P1 P2)
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce) :
    Edge M CS CL P1 P2 Nonce :=
  refinementI (InvarJ J wf pcall0) wf pcall0 params crypto

def AuxKept (J : AuxInv M CS P1 P2) (wf : Runtime.Message → Bool) : Prop :=
  ∀ (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)),
    (∀ st, ChildInit pcall0 st → InitLinked (Nonce := Nonce) pcall0 st →
      J pcall0 codec st) ∧
    (∀ st tr qy, InvarL wf pcall0 crypto codec st →
      LogFacts.QV pcall0 crypto codec st tr qy →
      InvarAuthStep.TargetCtx st tr.base →
      J pcall0 codec st →
        J pcall0 codec (nextState wf pcall0 crypto codec st tr qy))

def CtxCoversJ (J : AuxInv M CS P1 P2) (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) : Prop :=
  CtxPrepareCovers wf crypto codec (InvarJ J wf pcall0) ∧
  CtxEntryReached wf crypto codec (InvarJ J wf pcall0)

theorem ledger_okFor_J [DecidableEq (Message M CS CL)] (J : AuxInv M CS P1 P2)
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes (Message M CS CL))
    (params : List (Option ImplParameters))
    (hk : AuxKept (Nonce := Nonce) J wf)
    (hctx : CtxCoversJ J wf pcall0 crypto codec) :
    ImplParamsOk (crypto.directory addr) params →
    (ProofBuilder.Params.Agree
        ReplicatedLogServiceAPI.Parameters.toPublicParameters params →
      ChildParamsOk (ProofBuilder.mapParams
        HotStuffLogServiceImplementation.pp params)) ∧
    ProofBuilder.TransparentSemiReducedConditions crypto codec
      (refinementJ J wf pcall0 params crypto)
      (HotStuffLogServiceImplementation.context wf)
      (HotStuffLogServiceImplementation.interface wf)
      (ProofBuilder.mapParams HotStuffLogServiceImplementation.pp params)
      params
      (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2) (Nonce := Nonce))
      pcall0
      (aVx (M := M) (CS := CS) (P1 := P1) (P2 := P2) (Nonce := Nonce) wf)
      (interpretPrivateCall wf pcall0)
      childContextStep aContextStep := fun hI =>
  ⟨childParamsOk _ params hI,
    conditionsI (InvarJ J wf pcall0) wf pcall0 crypto codec params
      (fun st hi hl => ⟨invarL_init wf pcall0 crypto codec hi,
        (hk pcall0 crypto codec).1 st hi hl⟩)
      (fun _ h => h.1)
      (fun st tr qy h hqv hT =>
        ⟨invarL_next wf pcall0 crypto codec st tr qy h.1 hqv hT,
          (hk pcall0 crypto codec).2 st tr qy h.1 hqv hT h.2⟩)
      hctx.1 hctx.2⟩

end Assemble

end HotStuffLogServiceRestriction
