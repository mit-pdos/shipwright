import ABC.Dissem.Leaf.Liveness
import Async.Link.Spec
import Async.Link.Reduction
import Async.Link.AbstractProof
import Framework.HonestNodeProof

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature)

namespace Async.DissemRemoveNetwork

abbrev Route (Nonce : Type) :=
  ProofBuilder.Route DissemAPI.Parameters Node AbstractDissem.ExtraState
    AbstractDissem.ExtraTransition AbstractDissem.Node Message DissemAPI.Context
    Nonce AbstractDissem.Task (Nat × Nat)

noncomputable def refinement {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members) : Route Nonce :=
  { pfx0 := (0, 0),
    Less := Orders.NatNat,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := interpretTransition,
    measure := measure_,
    Invar := fun codec params st => Invar crypto addr codec params st }

def privateCall {Nonce : Type} (_crypto : Cryptosystem Nonce) :
    AbstractDissem.PrivateCall :=
  {}

noncomputable def proof {Nonce : Type} :
    ProofBuilder.Leaf Node Nonce (Nat × Nat)
      (AbstractDissem.sig AbstractDissem.PrivateCall Message) :=
  { prog := DissemImplementation.leaf,
    spec := AbstractDissem.proofSpec,
    priv := privateCall,
    rte := refinement,
    ImplParamsOk := DissemAPI.implParamsOkAt }

theorem handler_eq' (codec : Codec.Bytes Message) :
    (ProofBuilder.networkProgram DissemImplementation.leaf).handle codec =
      handler codec :=
  rfl

theorem reachable {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes Message) (params : List (Option DissemAPI.Parameters))
    (hP : DissemAPI.implParamsOkAt (crypto.directory addr) params)
    (hA : _root_.ProofBuilder.Params.Agree DissemAPI.Parameters.leader params)
    (hinv : Codec.Invertible codec) :
    ProofBuilder.ReducedConditions crypto addr codec params
      (refinement crypto addr)
      (ProofBuilder.networkProgram DissemImplementation.leaf)
      DissemImplementation.interface
      (AbstractDissem.spec (PC := AbstractDissem.PrivateCall)
        (Message := Message))
      (privateCall crypto) none := by
  refine ⟨Orders.natNat_spec, ProofBuilder.relation_eq,
      ProofBuilder.queryValidCompatible_eq _,
      programHandleValid crypto codec hinv, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro st hinit
    exact init_ok crypto addr codec params hP hA st hinit
  ·
    intro st id evt hc
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hc.2.2
    simp only [hn, Option.get_some]
    exact queryValid codec params st id evt n hn _
  ·
    rintro st tr ⟨hinvar, -⟩
    exact ⟨invar_next crypto hinv params st tr hinvar,
      nextExtra_eq crypto codec params st tr hinvar,
      nextNodes crypto hinv params st tr hinvar⟩
  ·
    intro st tr id evt hc _
    have hm :=
      ProofBuilder.nextState_map_isSome crypto addr (handler codec) st tr
    have hl' : id < (Network.nextState crypto addr (handler codec) st
        tr).nodes.length := by
      rw [← List.length_map (f := Option.isSome), hm, List.length_map]
      exact hc.2.1
    have hs' : (Network.nextState crypto addr (handler codec) st
        tr).nodes[id]!.isSome = true := by
      have := congrArg (fun l => l[id]!) hm
      rw [getElem!_pos _ id (by simpa using hl'), getElem!_pos _ id
        (by simpa using hc.2.1), List.getElem_map, List.getElem_map] at this
      rw [getElem!_pos _ id hl', this, ← getElem!_pos st.nodes id hc.2.1]
      exact hc.2.2.1
    obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hs'
    simp only [handler_eq', hn']
    exact queryValid codec params _ id evt n' hn' _
  ·
    exact task crypto (addr := addr) codec params hinv

theorem proof_ok {Nonce : Type} :
    ProofBuilder.LeafOk (proof (Nonce := Nonce)) := by
  refine ⟨DissemMessage.codec_invertible, ?_, ?_⟩
  ·
    intro params node hemp
    simpa [proof, ProofBuilder.networkProgram, DissemImplementation.leaf,
      DissemImplementation.empty] using hemp
  · intro crypto addr codec params hP hok
    exact reachable crypto addr codec params hP hok.1 hok.2

end Async.DissemRemoveNetwork
