import Framework.Link.TopLevel
import Framework.Linkaux.Spec2
import Lib4.Broadcast.Spec
import Lib4.OptionalBroadcast.Spec
import Lib4.ReplicationService.Spec
import Lib4.SimplePayments.Spec
import Lib4.Pbft3.BroadcastMain
import Lib4.Pbft3.OptionalBroadcastMain
import Lib4.Pbft3.PaymentLatchImplementation
import Lib4.Pbft3.PaymentsMain
import Lib4.Pbft3.PaymentsBuild
import Lib4.Pbft3.PaymentsImplementation
import Lib4.Pbft3.RSMMain
import Lib4.Pbft3.RSMBuild
import Lib4.Pbft3.SimplePaymentsImplementation

open EnumeratedNetwork (LazySignature Buffer)
open Classical

namespace TopLevel

def TopLevelTheorem : Prop :=
  ∀ (Nonce : Type) [Nonempty Nonce],
  ∃ (P M : Type) (t : ProofBuilderImplementation.TopLevel _ Nonce
    (OptionalBroadcastMain.Config OptionalBroadcastMain.Priv)
    (AbstractOptionalBroadcast.sig
      (PrivParams := OptionalBroadcastImplementation.Private) _ P M)),
    t.cond.toDeploymentConditions = OptionalBroadcastMain.conditions ∧
    t.vx = AbstractOptionalBroadcast.behavior ∧
    ProofBuilderImplementation.TopLevelStatement t ∧
    t.cond.checkParams = OptionalBroadcastMain.checkParameters ∧
    t.cond.makeRecord = OptionalBroadcastMain.makeRecord ∧
    t.prog.build = OptionalBroadcastMain.build

def BroadcastTopLevelTheorem : Prop :=
  ∀ (Nonce : Type) [Nonempty Nonce],
  ∃ (P M : Type) (t : ProofBuilderImplementation.TopLevel _ Nonce
    (BroadcastMain.Config BroadcastMain.Priv)
    (AbstractBroadcast.sig (PrivParams := BroadcastImplementation.Private) _ P M)),
    t.cond.toDeploymentConditions = BroadcastMain.conditions ∧
    t.vx = AbstractBroadcast.behavior ∧
    ProofBuilderImplementation.TopLevelStatement t ∧
    t.cond.checkParams = BroadcastMain.checkParameters ∧
    t.cond.makeRecord = BroadcastMain.makeRecord ∧
    t.prog.build = BroadcastMain.build

def RSMTopLevelTheorem : Prop :=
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
    t.cond.makeRecord = RSMMain.makeRecord ∧ t.prog.build = RSMMain.build A init0

def RSMPaymentsTheorem : Prop :=
  ∀ (Nonce : Type) [Nonempty Nonce] (init0 : PaymentsAPI.Balances)
    (opcodec : Codec.Bytes PaymentsAPI.Transaction)
    (mcodec : Codec.Bytes PaymentsAPI.Balances)
    (rcodec : Codec.Bytes PaymentsAPI.Receipt),
  Codec.Invertible opcodec →
  Codec.Invertible mcodec ∧ Codec.Invertible rcodec →
  ∃ (P M : Type) (l : PaymentsServiceLeaf _ M) (t :
      ProofBuilderImplementation.TopLevel _ Nonce (PaymentsMain.Config RSMMain.Priv)
        (AbstractSimplePayments.sig _ P _)),
    t.cond.toDeploymentConditions = PaymentsMain.conditions ∧
    t.vx = AbstractSimplePayments.behavior ∧
    ProofBuilderImplementation.TopLevelStatement t ∧
    t.cond.checkParams = PaymentsMain.checkParameters ∧
    t.cond.makeRecord = PaymentsMain.makeRecord ∧
    t.prog.build = PaymentsMain.build opcodec mcodec rcodec init0 ∧
    t.prog = (simplePaymentsProgram l).toRunnable ∧
    RSMMain.build (PaymentsAPI.app opcodec mcodec rcodec) init0 =
      ProgramBuilder.build l

def SimplePaymentsTopLevelTheorem : Prop :=
  ∀ (Nonce : Type) [Nonempty Nonce] (init0 : PaymentsAPI.Balances)
    (opcodec : Codec.Bytes PaymentsAPI.Transaction)
    (mcodec : Codec.Bytes PaymentsAPI.Balances)
    (rcodec : Codec.Bytes PaymentsAPI.Receipt),
  Codec.Invertible opcodec →
  Codec.Invertible mcodec ∧ Codec.Invertible rcodec →
  ∃ (P M : Type) (t : ProofBuilderImplementation.TopLevel _ Nonce
      (PaymentsMain.Config RSMMain.Priv)
      (AbstractSimplePayments.sig (PrivParams := RSMImplementation.Private) _ P M)),
    t.cond.toDeploymentConditions = PaymentsMain.conditions ∧
    t.vx = AbstractSimplePayments.behavior ∧
    ProofBuilderImplementation.TopLevelStatement t ∧
    t.cond.checkParams = PaymentsMain.checkParameters ∧
    t.cond.makeRecord = PaymentsMain.makeRecord ∧
    t.prog.build = PaymentsMain.build opcodec mcodec rcodec init0

end TopLevel
