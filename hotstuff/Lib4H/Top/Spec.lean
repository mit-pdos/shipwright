import Lib4.Top.Spec
import Lib4H.HotStuff.HotStuffMain

open EnumeratedNetwork (LazySignature Buffer)
open Classical

namespace HotStuffTopLevel

def HotStuffTopLevelTheorem : Prop :=
  ∀ (Nonce : Type) [Nonempty Nonce] (A : ReplicationServiceAPI.App)
    (init0 : A.Machine),
  Codec.Invertible A.opcodec →
  Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec →
  ∃ (P M : Type) (t : ProofBuilderImplementation.TopLevel _
    Nonce (RSMMain.Config A.Machine RSMMain.Priv)
    (AbstractReplicationService.sig (PrivParams := RSMImplementation.Private) _
      P A.toServiceType M)),
    t.cond.toDeploymentConditions = RSMMain.conditions ∧
    t.vx = AbstractReplicationService.behavior A.toService ∧
    ProofBuilderImplementation.TopLevelStatement t ∧
    t.cond.checkParams = RSMMain.checkParameters ∧
    t.cond.makeRecord = RSMMain.makeRecord ∧
    t.prog.build = HotStuffMain.build A init0

def HotStuffPaymentsTheorem : Prop :=
  ∀ (Nonce : Type) [Nonempty Nonce] (init0 : PaymentsAPI.Balances)
    (opcodec : Codec.Bytes PaymentsAPI.Transaction)
    (mcodec : Codec.Bytes PaymentsAPI.Balances)
    (rcodec : Codec.Bytes PaymentsAPI.Receipt),
  Codec.Invertible opcodec →
  Codec.Invertible mcodec ∧ Codec.Invertible rcodec →
  ∃ (P M : Type) (l : TopLevel.PaymentsServiceLeaf _ M) (t :
      ProofBuilderImplementation.TopLevel _ Nonce
        (PaymentsMain.Config RSMMain.Priv)
        (AbstractSimplePayments.sig _ P _)),
    t.cond.toDeploymentConditions = PaymentsMain.conditions ∧
    t.vx = AbstractSimplePayments.behavior ∧
    ProofBuilderImplementation.TopLevelStatement t ∧
    t.cond.checkParams = PaymentsMain.checkParameters ∧
    t.cond.makeRecord = PaymentsMain.makeRecord ∧
    t.prog = (TopLevel.simplePaymentsProgram l).toRunnable ∧
    HotStuffMain.build (PaymentsAPI.app opcodec mcodec rcodec) init0 =
      ProgramBuilder.build l

end HotStuffTopLevel
