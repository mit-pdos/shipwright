import Framework.Link.Spec
import Framework.Link.AbstractProof
import Framework.Linkaux.OkFrom
import Lib4.CoreReq.HandleValid
import Lib4.CoreReq.Deadlines
import Lib4.CoreReq.Suspect
import Lib4.CoreReq.HandleValidD
import Lib4.CoreReq.Simulation

open EnumeratedNetwork (Cryptosystem Buffer LazySignature)
open Classical

namespace CoreReqRemoveNetwork

theorem reachable {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (h1 : ParamsFull cparams)
    (hD : ProofBuilder.Params.DirectoryAt CoreAPI.Parameters.dir
      (crypto.directory addr) cparams) (h2 : Codec.Invertible codec) :
    ProofBuilder.ReducedConditions crypto addr codec cparams (refinement crypto addr)
      CoreReqImplementation.program CoreReqImplementation.interface
      AbstractCoreReq.spec (privateCall crypto) none := by
  refine ⟨Orders.natNat_spec, ProofBuilder.relation_eq,
    ProofBuilder.queryValidCompatible_eq _, programHandleValid crypto codec,
    fun st => state_ok crypto (addr := addr) codec cparams st h1 hD,
    fun st id evt => query_init crypto (addr := addr) codec cparams st id evt h1 hD h2,
    fun st tr ⟨hinv, _⟩ => ⟨(invar_next crypto (addr := addr) codec cparams st tr hinv).1,
      extra_next crypto (addr := addr) codec cparams st tr h2 hinv, nodes_next crypto (addr := addr) codec
        cparams st tr hinv⟩,
    fun st tr id evt => query_next crypto (addr := addr) codec cparams st tr id evt h2,
    fun atask st tr => task_ok crypto (addr := addr) codec cparams atask st tr h2⟩

theorem reachableD {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (h1 : ParamsFull cparams)
    (hD : ProofBuilder.Params.DirectoryAt CoreAPI.Parameters.dir
      (crypto.directory addr) cparams) (h2 : Codec.Invertible codec) :
    ProofBuilder.ReducedConditions crypto addr codec cparams
      (ProofBuilderSim.pull CoreReqImplementation.settle (refinement crypto addr))
      (ProofBuilder.networkProgram
        (CoreReqImplementation.leaf (Env := Buffer) (LazySig := LazySignature)))
      CoreReqImplementation.interfaceD
      AbstractCoreReq.spec (privateCall crypto) none :=
  ProofBuilderSim.reduced_pull crypto addr codec cparams CoreReqImplementation.settle
    (refinement crypto addr)
    (CoreReqImplementation.program (Env := Buffer) (LazySig := LazySignature))
    (ProofBuilder.networkProgram
      (CoreReqImplementation.leaf (Env := Buffer) (LazySig := LazySignature)))
    CoreReqImplementation.interface CoreReqImplementation.interfaceD
    AbstractCoreReq.spec (privateCall crypto) none (fun _ => rfl)
    (fun n input => by
      have := CoreReqSettle.handleD_settle codec n input
      exact this)
    (fun n input => CoreReqSettle.interfaceD_settle codec n input)
    (programHandleValidD crypto codec)
    (reachable crypto codec cparams h1 hD h2)

noncomputable def proof {Nonce : Type} :
    ProofBuilder.Leaf CoreReqImplementation.NodeD Nonce (Nat × Nat)
      (AbstractCoreReq.sig (Codec.Bytes Message → AbstractCoreReq.PrivateCall)
        Message) :=
  { prog := CoreReqImplementation.leaf,
    spec := AbstractCoreReq.proofSpec,
    priv := privateCall,
    rte := fun crypto addr =>
      ProofBuilderSim.pull CoreReqImplementation.settle (refinement crypto addr),
    ImplParamsOk := CoreImplementation.implParamsOkAt }

theorem proof_ok {Nonce : Type} :
    ProofBuilder.LeafOk (proof (Nonce := Nonce)) :=
  ⟨CoreReqProgram.codec_invertible, CoreReqProgram.inertUnderTimeout,
    CoreReqProgram.emptyIsInit, fun crypto addr codec params hI ⟨hok, hc⟩ =>
      reachableD crypto (addr := addr) codec params (ParamsFull.of_agree hok hI.1) hI.2 hc⟩

theorem proof_from {Nonce : Type} :
    ProofBuilderImplementation.LeafFrom ProofBuilder.Params.UI
      (proof (Nonce := Nonce)) :=
  ⟨proof_ok, fun _ _ h => CoreImplementation.implParamsOk_of_ui h⟩

end CoreReqRemoveNetwork
