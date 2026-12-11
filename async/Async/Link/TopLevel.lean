import Async.Link.Spec
import Async.Netaux.SimpleNetwork
import Framework.Link.TopLevel

open Async.Network (Cryptosystem LazySignature Buffer)
open Classical

namespace Async.ProofBuilderImplementation

export _root_.ProofBuilderImplementation (Refines)

def RefinementPreservesNetworkModel {N C AS AT AN NN : Type}
    (ref : SpecAbstraction.T (Network.State N) (Network.Transition C NN)
      (AbstractNetwork.State N (ProofBuilder.AbstractState AS AN))
      (AbstractNetwork.Transition C NN AT)) : Prop :=
  ∀ st tr, (ref st tr).1.base = st ∧ (ref st tr).2.base = tr

def RefinementInitializesInterface {N M C AS AT AN NN : Type}
    (codec : Codec.Bytes M)
    (ref : SpecAbstraction.T (Network.State N) (Network.Transition C NN)
      (AbstractNetwork.State N (ProofBuilder.AbstractState AS AN))
      (AbstractNetwork.Transition C NN AT))
    (init : Network.State N → Network.Transition C NN → Prop)
    (txinvar : Codec.Bytes M → Network.State N → ProofBuilder.AbstractState
        AS AN → Prop) (pinvar : Network.State N → Prop) : Prop :=
  ∀ st tr, init st tr → pinvar st ∧ txinvar codec st (ref st tr).1.abs

def RefinementPreservesInterface {N M C AS AT AN NN : Type}
    (codec : Codec.Bytes M)
    (ref : SpecAbstraction.T (Network.State N) (Network.Transition C NN)
      (AbstractNetwork.State N (ProofBuilder.AbstractState AS AN))
      (AbstractNetwork.Transition C NN AT))
    (next : Network.State N → Network.Transition C NN → Network.State N)
    (txinvar : Codec.Bytes M → Network.State N →
        ProofBuilder.AbstractState AS AN → Prop)
    (pinvar : Network.State N → Prop) : Prop :=
  ∀ st tr tr',
    let st' := next st tr
    pinvar st → pinvar st' ∧ txinvar codec st' (ref st' tr').1.abs

structure DeploymentConditions (Deployment Public PP : Type) where
  NodeAssumptions : Deployment → Prop
  checkParams : Deployment → Bool
  makeParams : Deployment → List (Option PP)
  directoryOf : Deployment → Runtime.Directory
  publicOf : Deployment → Public

structure TopLevelConditions (Deployment Public PP : Type)
    extends DeploymentConditions Deployment Public PP where
  ImplParamsOk : Runtime.Directory → List (Option PP) → Prop

structure TopLevel (N NN Deployment : Type) {PP PC M : Type}
    (S : ProofBuilder.Sig PP PC M) where
  prog : ProgramBuilder.Leaf PP N Buffer M S.Context LazySignature S.Query
  spec : ProofBuilder.Spec S NN
  priv : Cryptosystem NN → PC
  cond : TopLevelConditions Deployment S.Pub PP

def DeploymentConditionsOk {PP N M PC NN Deployment : Type}
    {S : ProofBuilder.Sig PP PC M} (t : TopLevel N NN Deployment S) : Prop :=
  ∀ d, t.cond.NodeAssumptions d → t.cond.checkParams d = true →
    _root_.ProofBuilder.Params.PublicAt S.toPublic (t.cond.publicOf d)
      (t.cond.makeParams d) ∧
    t.cond.ImplParamsOk (t.cond.directoryOf d) (t.cond.makeParams d)

def treeToTopLevel {PP N M PC NN O Deployment : Type}
    {S : ProofBuilder.Sig PP PC M}
    (t : ProofBuilder.Tree N NN O S) (NodeAssumptions : Deployment → Prop)
    (checkParams : Deployment → Bool)
    (makeParams : Deployment → List (Option PP))
    (directoryOf : Deployment → Runtime.Directory)
    (publicOf : Deployment → S.Pub) : TopLevel N NN Deployment S :=
  { prog := t.prog, spec := t.spec, priv := t.priv,
    cond := { NodeAssumptions := NodeAssumptions, checkParams := checkParams,
              makeParams := makeParams, directoryOf := directoryOf,
              publicOf := publicOf, ImplParamsOk := t.ImplParamsOk } }

def TopLevelStatementForRefinement {PP N M PC NN Deployment : Type}
    {S : ProofBuilder.Sig PP PC M}
    (t : TopLevel N NN Deployment S) (crypto : Cryptosystem NN)
    (addr : Network.Addresses crypto.members) (params : List (Option PP))
    (ref : SpecAbstraction.T (Network.State N) (Network.Transition S.Context NN)
      (AbstractNetwork.State N (S.State)) (S.Transition NN))
    (pinvar : Network.State N → Prop) : Prop :=
  let codec := t.prog.codec
  let vx := t.spec.vx
  let tspec := ProofBuilder.abstractSpec
      (ProofBuilder.InitAt params (vx.Init (t.priv crypto) params))
    (vx.extra' crypto codec (t.priv crypto))
      (vx.node' crypto codec (t.priv crypto))
      (vx.Fair crypto codec (t.priv crypto))
  let tprog : ProgramCodec.ProgramT PP N Buffer M S.Context LazySignature :=
    { init := t.prog.init, empty := t.prog.empty, handle := t.prog.handle }
  let txinvar := ProofBuilder.CrossInvar crypto
    (vx.Qyp crypto codec (t.priv crypto)) t.prog.iface

  let eprog := (ProgramBuilder.build t.prog).1

  let cspec := SimpleNetwork.spec eprog crypto addr params
  let inner : AbstractNetwork.Internal N M S.Context NN :=
      { Binit := cspec.Init, handle := tprog.handle }
  let _aspec := AbstractNetwork.spec crypto addr tspec txinvar inner codec

  let cspec0 := Network.spec eprog crypto addr params

  let sspec := TerminalSpec.embed cspec0

  let saspec := AbstractNetwork.spec crypto addr tspec txinvar
    ({ Binit := cspec.Init, handle := tprog.handle } :
        AbstractNetwork.Internal N M S.Context NN)
    t.prog.codec

  let spec := SimpleSpec.embed sspec
  let aspec := SimpleSpec.embed saspec

  Refines ref spec aspec ∧
  RefinementPreservesNetworkModel ref ∧
  RefinementInitializesInterface codec ref spec.Init txinvar pinvar ∧
  RefinementPreservesInterface codec ref spec.next txinvar pinvar

def TopLevelStatementFor {PP N M PC NN Deployment : Type}
    {S : ProofBuilder.Sig PP PC M}
    (t : TopLevel N NN Deployment S) (crypto : Cryptosystem NN)
    (addr : Network.Addresses crypto.members)
    (params : List (Option PP)) : Prop :=
  ∃ tref pinvar, TopLevelStatementForRefinement t crypto addr params tref pinvar

def TopLevelStatement {PP N M PC NN Deployment : Type}
    {S : ProofBuilder.Sig PP PC M} (t : TopLevel N NN Deployment S) : Prop :=
  DeploymentConditionsOk t ∧
  ∀ (crypto : Cryptosystem NN) (addr : Network.Addresses crypto.members) pub
    params,
    _root_.ProofBuilder.Params.PublicAt S.toPublic pub params →
    t.cond.ImplParamsOk (crypto.directory addr) params →
      TopLevelStatementFor t crypto addr params

end Async.ProofBuilderImplementation
