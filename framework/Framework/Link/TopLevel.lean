import Framework.Link.Spec

open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Runtime (PublicKey)
open Classical

namespace ProofBuilderImplementation

def KeyedRefinementPreservesNetworkModel {N C AS AT AN NN : Type}
    (crypto : Network.Cryptosystem NN)
    (ref : SpecAbstraction.T (Network.State N)
      (Network.Transition C NN)
      (KeyedAbstractNetwork.State N (ProofBuilder.AbstractState AS AN))
      (KeyedAbstractNetwork.Transition C NN AT)) : Prop :=
  ∀ st tr, (ref st tr).1.base = st ∧
    (ref st tr).2.base =
      KeyedNetworkAbstraction.filterTransition crypto.directory st tr

def KeyedRefinementInitializesInterface {N M C AS AT AN NN : Type}
    (codec : Codec.Bytes M)
    (ref : SpecAbstraction.T (Network.State N)
      (Network.Transition C NN)
      (KeyedAbstractNetwork.State N (ProofBuilder.AbstractState AS AN))
      (KeyedAbstractNetwork.Transition C NN AT))
    (init : Network.State N → Network.Transition C NN → Prop)
    (txinvar : Codec.Bytes M → Network.State N →
        ProofBuilder.AbstractState AS AN → Prop)
    (pinvar : Network.State N → Prop) : Prop :=
  ∀ st tr, init st tr → pinvar st ∧ txinvar codec st (ref st tr).1.abs

def KeyedRefinementPreservesInterface {N M C AS AT AN NN : Type}
    (codec : Codec.Bytes M)
    (ref : SpecAbstraction.T (Network.State N)
      (Network.Transition C NN)
      (KeyedAbstractNetwork.State N (ProofBuilder.AbstractState AS AN))
      (KeyedAbstractNetwork.Transition C NN AT))
    (next : Network.State N → Network.Transition C NN →
        Network.State N)
    (txinvar : Codec.Bytes M → Network.State N →
        ProofBuilder.AbstractState AS AN → Prop)
    (pinvar : Network.State N → Prop) : Prop :=
  ∀ st tr tr',
    let st' := next st tr
    pinvar st → pinvar st' ∧ txinvar codec st' (ref st' tr').1.abs

def Refines
    {ConcreteState ConcreteTransition ConcreteTask AbstractState
      AbstractTransition AbstractTask : Type}
    (interp : SpecAbstraction.T ConcreteState ConcreteTransition AbstractState
        AbstractTransition)
    (cspec : Spec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : Spec.T AbstractState AbstractTransition AbstractTask) : Prop :=
  SpecAbstraction.Refines interp cspec aspec

structure DeploymentConditions (Config Public : Type) where
  NodeAssumptions : Config → (PublicKey → Bool) → Prop
  directoryOf : Config → Runtime.Directory
  publicOf : Config → Public

structure TopLevelConditions (Config Public PP : Type)
    extends DeploymentConditions Config Public where
  checkParams : Config → Bool
  makeRecord : Config → PublicKey → Option PP
  ImplParamsOk : Runtime.Directory → (PublicKey → Option PP) → Prop

structure TopLevel (N NN Config : Type) {PP PC M : Type}
    (S : ProofBuilder.Sig PP PC M) where
  prog : ProgramBuilder.Runnable PP N Buffer M S.Context LazySignature S.Query
  vx : ProofBuilder.Behavior S NN
  priv : Cryptosystem NN → PC
  cond : TopLevelConditions Config S.Pub PP

def DeploymentConditionsOk {PP N M PC NN Config : Type}
    {S : ProofBuilder.Sig PP PC M} (t : TopLevel N NN Config S) : Prop :=
  ∀ cfg (honest : PublicKey → Bool), t.cond.NodeAssumptions cfg honest →
    t.cond.checkParams cfg = true →
    ProofBuilder.Params.KeyedPublicAt S.toPublic (t.cond.publicOf cfg)
      (Network.Params.mask honest (t.cond.makeRecord cfg)) ∧
    t.cond.ImplParamsOk (t.cond.directoryOf cfg)
      (Network.Params.mask honest (t.cond.makeRecord cfg))

def treeToTopLevel {PP N M PC NN O Config : Type}
    {S : ProofBuilder.Sig PP PC M}
    (t : ProofBuilder.Tree N NN O S)
    (NodeAssumptions : Config → (PublicKey → Bool) → Prop)
    (checkParams : Config → Bool)
    (makeRecord : Config → PublicKey → Option PP)
    (directoryOf : Config → Runtime.Directory)
    (publicOf : Config → S.Pub) : TopLevel N NN Config S :=
  { prog := t.prog.toRunnable, vx := t.spec.vx.toBehavior, priv := t.priv,
    cond := { NodeAssumptions := NodeAssumptions, checkParams := checkParams,
              makeRecord := makeRecord, directoryOf := directoryOf,
              publicOf := publicOf,
              ImplParamsOk := fun dir kparams =>
                t.ImplParamsOk dir (Network.Params.ranked dir kparams) } }

def TopLevelStatementForRefinement {PP N M PC NN Config : Type}
    {S : ProofBuilder.Sig PP PC M}
    (t : TopLevel N NN Config S) (crypto : Network.Cryptosystem NN)
    (params : PublicKey → Option PP)
    (ref : SpecAbstraction.T (Network.State N)
      (Network.Transition S.Context NN)
      (KeyedAbstractNetwork.State N (S.State))
      (KeyedAbstractNetwork.Transition S.Context NN S.ExtraTransition))
    (pinvar : Network.State N → Prop) : Prop :=
  let codec := t.prog.codec
  let vx := t.vx
  let rc := crypto.ranked
  let rparams := Network.Params.ranked crypto.directory params
  let tspec := ProofBuilder.abstractSpec vx.Tickp
      (ProofBuilder.InitAt rparams (vx.Init (t.priv rc) rparams))
    (vx.extra' rc codec (t.priv rc))
      (vx.node' rc codec (t.priv rc))
      (vx.Fair rc codec (t.priv rc))
  let txinvar := ProofBuilder.KeyedCrossInvar crypto vx.Tickp
    (vx.Qyp rc codec (t.priv rc)) t.prog.iface

  let eprog := t.prog.build.1

  let cspec0 := Network.spec eprog crypto params
  let sspec := TerminalSpec.embed cspec0

  let saspec := KeyedAbstractNetwork.spec crypto tspec txinvar
    ({ Binit := cspec0.Init, handle := t.prog.handle } :
        KeyedAbstractNetwork.Internal N M S.Context NN)
    t.prog.codec

  let spec := SimpleSpec.embed sspec
  let aspec := SimpleSpec.embed saspec

  Refines ref spec aspec ∧
  KeyedRefinementPreservesNetworkModel crypto ref ∧
  KeyedRefinementInitializesInterface codec ref spec.Init txinvar pinvar ∧
  KeyedRefinementPreservesInterface codec ref spec.next txinvar pinvar

def TopLevelStatementFor {PP N M PC NN Config : Type}
    {S : ProofBuilder.Sig PP PC M}
    (t : TopLevel N NN Config S) (crypto : Network.Cryptosystem NN)
    (params : PublicKey → Option PP) : Prop :=
  ∃ tref pinvar, TopLevelStatementForRefinement t crypto params tref pinvar

def TopLevelStatement {PP N M PC NN Config : Type}
    {S : ProofBuilder.Sig PP PC M} (t : TopLevel N NN Config S) : Prop :=
  DeploymentConditionsOk t ∧
  ∀ (crypto : Network.Cryptosystem NN) pub params,
    ProofBuilder.Params.KeyedPublicAt S.toPublic pub params →
    t.cond.ImplParamsOk crypto.directory params →
      TopLevelStatementFor t crypto params

end ProofBuilderImplementation
