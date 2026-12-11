import Lib4.Pbft3.RSMMain
import Lib4.Pbft3.SimplePaymentsDirectImplementation

open Runtime (PublicKey)

namespace PaymentsMain

structure Config (Priv : Type) where
  service : RSMMain.Config PaymentsAPI.Balances Priv
  user : PublicKey

def makeRecord (d : Config RSMMain.Priv) :
    PublicKey → Option (SimplePaymentsAPI.Parameters RSMImplementation.Private) :=
  fun k => (RSMMain.makeRecord d.service k).map fun p =>
        ({ pay := p, user := d.user } :
        SimplePaymentsDirectImplementation.ImplParameters)

def checkParameters (d : Config RSMMain.Priv) : Bool :=
  RSMMain.checkParameters d.service &&
    (d.service.directory.idOfKey? d.user).isSome

def Environment {Priv} (d : Config Priv) (honest : PublicKey → Bool) : Prop :=
  RSMMain.Environment d.service honest

def conditions {Priv : Type} :
    ProofBuilderImplementation.DeploymentConditions (Config Priv)
      (PublicKey × PaymentsAPI.Balances) :=
  { NodeAssumptions := Environment,
    directoryOf := fun d => d.service.directory.dir,
    publicOf := fun d => (d.user, d.service.init) }

def testConfig (directory : Runtime.Directory.Indexed)
    (init : PaymentsAPI.Balances) : Config RSMMain.PrivConfig :=
  { service := RSMMain.testConfig directory init,
    user := directory.key! 0 }

end PaymentsMain
