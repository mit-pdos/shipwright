import Lib4H.RClients.Invar
import Lib4H.RClients.Codec
import Framework.Linkaux.OkFrom
import Framework.Measures

open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace RClientsRemoveNetwork

noncomputable def refinement {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members) :
    AbstractRClients.Route RClientsAPI.Parameters
      RClientsImplementation.Node RClientsImplementation.Message Nonce
      (Nat × Nat) :=
  refinementOf crypto addr NodeInv (0, 0) Orders.NatNat

theorem reachable {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RClientsImplementation.Message)
    (cparams : List (Option RClientsAPI.Parameters)) :
    ProofBuilder.Params.Agree
        (fun p : RClientsAPI.Parameters => p.toPublicParameters) cparams ∧
      Codec.Invertible codec →
    RClientsImplementation.implParamsOkAt (crypto.directory addr) cparams →
      AbstractRClients.Reachable privateCall crypto addr codec cparams
        (refinement crypto addr) program RClientsImplementation.interface := by
  rintro ⟨hag, -⟩ hI
  exact reachableOf crypto addr codec cparams NodeInv (0, 0) Orders.NatNat
    hag hI.1 Orders.natNat_spec nodeInv_init
    (fun n rt h => nodeInv_step codec n rt h) nodeInv_safe

noncomputable def proof {Nonce : Type} :
    ProofBuilder.Leaf RClientsImplementation.Node Nonce (Nat × Nat)
      (AbstractRClients.sig
        (Codec.Bytes RClientsImplementation.Message →
          AbstractRClients.PrivateCall)
        RClientsImplementation.Message) :=
  { prog := RClientsImplementation.leaf,
    spec := AbstractRClients.proofSpec,
    priv := fun _ => privateCall,
    rte := refinement,
    ImplParamsOk := RClientsImplementation.implParamsOkAt }

theorem proof_ok {Nonce : Type} :
    ProofBuilder.LeafOk (proof (Nonce := Nonce)) :=
  ⟨codec_invertible, inertUnderTimeout, emptyIsInit,
    fun crypto addr codec params hI hok =>
      reachable crypto addr codec params hok hI⟩

theorem proof_from {Nonce : Type} :
    ProofBuilderImplementation.LeafFrom ProofBuilder.Params.UI
      (proof (Nonce := Nonce)) :=
  ⟨proof_ok, fun _ _ h => RClientsImplementation.implParamsOk_of_ui h⟩

end RClientsRemoveNetwork
