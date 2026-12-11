import ABC.AC.Leaf.Liveness
import ABC.AC.Leaf.HandleValid
import ABC.AC.Main
import Async.Link.Spec
import Async.Link.Reduction
import Async.Link.AbstractProof
import Framework.HonestNodeProof

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature)

namespace Async.ACRemoveNetwork

abbrev Route (Nonce : Type) :=
  ProofBuilder.Route ACAPI.Parameters Node AbstractAC.ExtraState
    AbstractAC.ExtraTransition AbstractAC.Node Message ACAPI.Context Nonce
    AbstractAC.Task (Nat × Nat)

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
    AbstractAC.PrivateCall :=
  {}

noncomputable def proof {Nonce : Type} :
    ProofBuilder.Leaf Node Nonce (Nat × Nat)
      (AbstractAC.sig AbstractAC.PrivateCall Message) :=
  { prog := ACImplementation.leaf,
    spec := AbstractAC.proofSpec,
    priv := privateCall,
    rte := refinement,
    ImplParamsOk := ACAPI.implParamsOkAt }

theorem handler_eq (codec : Codec.Bytes Message) :
    (ProofBuilder.networkProgram ACImplementation.leaf).handle codec =
      handler codec :=
  rfl

theorem reachable {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes Message) (params : List (Option ACAPI.Parameters))
    (hP : ACAPI.implParamsOkAt (crypto.directory addr) params)
    (hinv : Codec.Invertible codec) :
    ProofBuilder.ReducedConditions crypto addr codec params
      (refinement crypto addr)
      (ProofBuilder.networkProgram ACImplementation.leaf)
      ACImplementation.interface
      (AbstractAC.spec (PC := AbstractAC.PrivateCall) (Message := Message))
      (privateCall crypto) none := by
  refine ⟨Orders.natNat_spec, ProofBuilder.relation_eq,
      ProofBuilder.queryValidCompatible_eq _,
      programHandleValid crypto codec hinv, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro st hinit
    exact init_ok crypto (addr := addr) codec params hP st hinit
  ·
    intro st id evt hc
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hc.2.2
    simp only [hn, Option.get_some]
    exact queryValid crypto hinv params st
      (invar_init crypto (addr := addr) codec params hP st hc.1) id evt n hn _
      rfl
  ·
    rintro st tr ⟨hinvar, -⟩
    refine ⟨invar_next crypto hinv params st tr hinvar, ?_, ?_⟩
    · rfl
    · rw [AbstractAC.next_nodes]
      exact nextNodes crypto hinv params st tr hinvar
  ·
    intro st tr id evt hc _
    have hI' := invar_next crypto (addr := addr) hinv params st tr hc.1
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
    simp only [handler_eq, hn']
    refine queryValid crypto hinv params _ hI' id evt n' hn' _ ?_
    show Network.verifyKey crypto (Network.honestNodes st.nodes) _ =
      Network.verifyKey crypto (Network.honestNodes _) _
    rw [Network.honestNodes, Network.honestNodes, hm]
  ·
    exact task crypto (addr := addr) codec params hinv

theorem proof_ok {Nonce : Type} :
    ProofBuilder.LeafOk (proof (Nonce := Nonce)) := by
  refine ⟨ACMessage.codec_invertible, ?_, ?_⟩
  ·
    intro params node hemp
    simpa [proof, ProofBuilder.networkProgram, ACImplementation.leaf,
      ACImplementation.empty] using hemp
  · intro crypto addr codec params hP hok
    exact reachable crypto addr codec params hP hok.2

end Async.ACRemoveNetwork
