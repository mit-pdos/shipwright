import Framework.Link.Spec
import Framework.Link.AbstractProof
import Lib4.Frontend.Measures
import Framework.Linkaux.OkFrom

open EnumeratedNetwork (Cryptosystem)
open Classical

namespace FrontendRemoveNetwork

theorem reachable {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (hAg : ProofBuilder.Params.Agree
      (fun p : FrontendAPI.Parameters => p.toPublicParameters) cparams)
    (hI : FrontendImplementation.implParamsOk cparams)
    (hD : ProofBuilder.Params.DirectoryAt FrontendAPI.Parameters.dir
      (crypto.directory addr) cparams) (h2 : Codec.Invertible codec) :
    ProofBuilder.ReducedConditions crypto addr codec cparams (refinement crypto addr)
      FrontendImplementation.program FrontendImplementation.interface
      AbstractFrontend.spec (privateCall crypto) none := by
  refine ⟨Orders.natNat_spec, ProofBuilder.relation_eq,
    ProofBuilder.queryValidCompatible_eq _, programHandleValid crypto codec,
    fun st => state_ok crypto (addr := addr) codec cparams st hAg hI hD,
    fun st id evt => query_init crypto (addr := addr) codec cparams st id evt hAg hI hD h2,
    fun st tr ⟨hinv, _⟩ => ⟨(invar_next crypto (addr := addr) codec cparams st tr hinv).1,
      extra_next crypto (addr := addr) codec cparams st tr h2 hinv, nodes_next crypto (addr := addr) codec
        cparams st tr hinv⟩,
    fun st tr id evt => query_next crypto (addr := addr) codec cparams st tr id evt h2,
    fun atask st tr => task_ok crypto (addr := addr) codec cparams atask st tr h2⟩

noncomputable def proof {Nonce : Type} :
    ProofBuilder.Leaf FrontendImplementation.Node Nonce (Nat × Nat)
          (AbstractFrontend.sig
          (Codec.Bytes FrontendAPI.Message →
          AbstractFrontend.PrivateCall Private) Private
            FrontendAPI.Message) :=
  { prog := FrontendImplementation.leaf,
    spec := AbstractFrontend.proofSpec,
    priv := privateCall,
    rte := refinement,
    ImplParamsOk := FrontendImplementation.implParamsOkAt }

theorem proof_ok {Nonce : Type} :
    ProofBuilder.LeafOk (proof (Nonce := Nonce)) := by
  refine ⟨codec_invertible, ?_, ?_, fun crypto addr codec params hI ⟨hok, hc⟩ =>
    reachable crypto (addr := addr) codec params hok hI.1 hI.2 hc⟩
  · intro codec params input he
    rcases input with ⟨sys, env, ctx, evt⟩
    cases evt with
    | timeout t =>
      have hc : FrontendImplementation.idle
          (FrontendImplementation.init params) = true := by
        simp [FrontendImplementation.idle, FrontendImplementation.init]
      show FrontendImplementation.handleHelper codec
        (FrontendImplementation.init params)
          (Runtime.Input.atNodes params.dir ⟨sys, env, ctx, .timeout t⟩) =
          (FrontendImplementation.init params, env)
      unfold FrontendImplementation.handleHelper FrontendImplementation.ownStep
        FrontendImplementation.replyNodeCol
        FrontendImplementation.replyEnv FrontendImplementation.skipsReplies
      simp only [Runtime.Input.atNodes]
      simp only [hc, ↓reduceIte]
    | _ => exact he.elim
  · intro params node h
    simp [ProofBuilder.networkProgram, proof, FrontendImplementation.leaf,
      FrontendImplementation.empty] at h

theorem proof_from {Nonce : Type} :
    ProofBuilderImplementation.LeafFrom ProofBuilder.Params.UI
      (proof (Nonce := Nonce)) :=
  ⟨proof_ok, fun _ _ h => FrontendImplementation.implParamsOk_of_ui h⟩

end FrontendRemoveNetwork
