import Framework.Link.Spec
import Framework.Link.AbstractProof
import Framework.Linkaux.OkFrom
import Lib4.LogManager.Sync
import Lib4.LogManager.Query
import Lib4.LogManager.Program

open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogManagerRemoveNetwork

noncomputable def proof {Nonce : Type} :
    ProofBuilder.Leaf LogManagerImplementation.Node Nonce (Nat × Nat)
      (AbstractLogManager.sig
        (Codec.Bytes LogManagerImplementation.Message →
          AbstractLogManager.PrivateCall Private) Private
        LogManagerImplementation.Message) :=
  { prog := LogManagerImplementation.leaf,
    spec := AbstractLogManager.proofSpec,
    priv := privateCall,
    rte := refinement,
    ImplParamsOk := CoreImplementation.implParamsOkAt }

def ReachableObligation : Prop :=
  ∀ {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (params : List (Option CoreAPI.Parameters)),
    ProofBuilder.LeafOkFor (proof (Nonce := Nonce)) crypto addr codec params

theorem proof_ok_of (h : ReachableObligation) {Nonce : Type} :
    ProofBuilder.LeafOk (proof (Nonce := Nonce)) :=
  ⟨LogManagerProgram.codec_invertible, LogManagerProgram.inertUnderTimeout,
    LogManagerProgram.emptyIsInit, fun crypto addr codec params => h crypto addr codec params⟩

theorem proof_from_of (h : ReachableObligation) {Nonce : Type} :
    ProofBuilderImplementation.LeafFrom ProofBuilder.Params.UI
      (proof (Nonce := Nonce)) :=
  ⟨proof_ok_of h, fun _ _ h => CoreImplementation.implParamsOk_of_ui h⟩

theorem reachable {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (h1 : ParamsFull cparams)
    (hD : ProofBuilder.Params.DirectoryAt CoreAPI.Parameters.dir
      (crypto.directory addr) cparams) (h2 : Codec.Invertible codec) :
    ProofBuilder.ReducedConditions crypto addr codec cparams (refinement crypto addr)
      LogManagerImplementation.program LogManagerImplementation.interface
      AbstractLogManager.spec (privateCall crypto)
      none := by
  refine ⟨Orders.natNat_spec, ProofBuilder.relation_eq,
    ProofBuilder.queryValidCompatible_eq _, programHandleValid crypto codec,
    fun st => state_ok crypto (addr := addr) codec cparams st h1 hD,
    fun st id evt => query_init crypto (addr := addr) codec cparams st id evt h1 hD h2,
    fun st tr ⟨hinv, _⟩ => ⟨(invar_next crypto (addr := addr) codec cparams st tr hinv).1,
      extra_next crypto (addr := addr) codec cparams st tr h2 hinv,
      nodes_next crypto (addr := addr) codec cparams st tr hinv⟩,
    fun st tr id evt => query_next_of crypto (addr := addr) codec cparams st tr id evt _ h2
      (fun hinv _ => let r := invar_next crypto (addr := addr) codec cparams st tr hinv
        ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.2.1⟩),
    fun atask st tr => task_ok crypto (addr := addr) codec cparams h1 hD atask st tr h2⟩

theorem reachableObligation : ReachableObligation :=
  fun crypto addr codec params hI ⟨hok, hc⟩ =>
    reachable crypto (addr := addr) codec params (ParamsFull.of_agree hok hI.1) hI.2 hc

theorem proof_from {Nonce : Type} :
    ProofBuilderImplementation.LeafFrom ProofBuilder.Params.UI
      (proof (Nonce := Nonce)) :=
  proof_from_of reachableObligation

end LogManagerRemoveNetwork
