import FrameworkTest.LatchRemoveNetwork
import AsyncTest.LatchSpec
import Async.Link.Spec
import Async.Link.Reduction
import Async.Link.AbstractProof
import Async.Netop.JoinNetworkImplementation
import FrameworkTest.LatchImplementation
import Async.Embed

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature Buffer)
open Classical

namespace Async.LatchRemoveNetwork

export _root_.LatchRemoveNetwork (UsersAgree absNode codec_invertible
  interpretUser interpretUser_agrees interpretUser_cons interpretUser_ok)

def interpretExtra (codec : Codec.Bytes LatchImplementation.Message)
    (params : List (Option LatchAPI.Parameters))
    (st : Network.State LatchImplementation.Node) : AbstractLatch.ExtraState :=
  { user := interpretUser params }

def interpretNode (codec : Codec.Bytes LatchImplementation.Message)
    (params : List (Option LatchAPI.Parameters))
    (st : Network.State LatchImplementation.Node) (id : NodeID)
    (node : LatchImplementation.Node) : AbstractLatch.Node :=
  { owner := node.owner, busy := node.busy }

def interpretTransition {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LatchImplementation.Message)
    (params : List (Option LatchAPI.Parameters))
    (st : Network.State LatchImplementation.Node)
    (tr : Network.Transition LatchAPI.Context Nonce) :
    AbstractLatch.ExtraTransition :=
  {}

def measure_ {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LatchImplementation.Message)
    (params : List (Option LatchAPI.Parameters)) (task : AbstractLatch.Task)
    (st : Network.State LatchImplementation.Node) : Nat × Network.Task :=
  (0, default)

def Invar (codec : Codec.Bytes LatchImplementation.Message)
    (params : List (Option LatchAPI.Parameters))
    (st : Network.State LatchImplementation.Node) : Prop :=
  True

abbrev Route (Nonce : Type) :=
  ProofBuilder.Route LatchAPI.Parameters LatchImplementation.Node
    AbstractLatch.ExtraState AbstractLatch.ExtraTransition AbstractLatch.Node
    LatchImplementation.Message LatchAPI.Context Nonce AbstractLatch.Task Nat

def refinement {Nonce : Type} (crypto : Cryptosystem Nonce) : Route Nonce :=
  { pfx0 := 0,
    Less := Orders.Nat_,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := interpretTransition,
    measure := measure_,
    Invar := Invar }

def privateCall {Nonce : Type} (crypto : Cryptosystem Nonce) :
    AbstractLatch.PrivateCall :=
  {}

theorem programHandleValid {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LatchImplementation.Message) :
    ProofBuilder.ProgramHandleValid
      (Embed.programT (LatchImplementation.program (Env := Buffer)
        (LazySig := LazySignature)))
      (Embed.interface LatchImplementation.interface) crypto codec Eq Eq := by
  refine ProofBuilder.programHandleValid_eq _ _ crypto codec _ ?_
  intro node inputb ctx honest signed shared
  simp only [ProofBuilder.ProgramHandleValidAt, ProgramCodec.program,
    LatchImplementation.program, LatchImplementation.handle,
    LatchImplementation.handleHelper, LatchImplementation.interface,
    Embed.programT, Embed.handler, Embed.input, Embed.interface]
  refine ⟨?_, ?_, ?_, nofun, ?_⟩
  · split <;> (try split) <;> simp
  · split <;> (try split) <;>
        simp [ProofBuilder.TransmissionEncodingValidBuffer]
  · trivial
  · simp

theorem interpretNodes_eq (codec : Codec.Bytes LatchImplementation.Message)
    (params : List (Option LatchAPI.Parameters))
    (st : Network.State LatchImplementation.Node) :
    ProofBuilder.interpretNodes interpretNode codec params st =
      st.nodes.map (Option.map absNode) := by
  apply List.ext_getElem
  · simp [ProofBuilder.interpretNodes]
  · intro i h1 h2
    simp only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen,
        List.getElem_map]
    split <;> simp_all [interpretNode, absNode]

theorem nextNodes {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes LatchImplementation.Message)
    (params : List (Option LatchAPI.Parameters))
    (st : Network.State LatchImplementation.Node)
    (tr : Network.Transition LatchAPI.Context Nonce) :
    let rte := refinement crypto
    let vx := AbstractLatch.spec (Message := LatchImplementation.Message)
      (Nonce := Nonce)
    let ast :=
      ProofBuilder.interpretStateExtra codec params rte.refst rte.refn st
    let atr : AbstractNetwork.Transition LatchAPI.Context Nonce
        AbstractLatch.ExtraTransition :=
      { base := tr,
        abs := rte.reftr crypto codec params st tr }
    let st' := Network.nextState crypto addr
      (Embed.handler ((LatchImplementation.program (Env := Buffer)
        (LazySig := LazySignature)).handle codec)) st tr
    let ast' :=
      ProofBuilder.interpretStateExtra codec params rte.refst rte.refn st'
    ast'.extra =
      (ProofBuilder.next (vx.extra' crypto codec (privateCall crypto))
      (vx.node' crypto codec (privateCall crypto)) ast atr).extra ∧ ast'.nodes =
        (ProofBuilder.next (vx.extra' crypto codec (privateCall crypto))
            (vx.node' crypto codec (privateCall crypto)) ast atr).nodes := by
  simp only [refinement, ProofBuilder.interpretStateExtra, interpretNodes_eq]
  rcases tr with ⟨g⟩ | ⟨dest, ctx, l⟩
  · have hn : (Network.nextState crypto addr
        (Embed.handler ((LatchImplementation.program (Env := Buffer)
          (LazySig := LazySignature)).handle codec)) st
            (.global g)).nodes = st.nodes := by
      cases g
      unfold Network.nextState
      split <;> simp_all
    rw [hn]
    cases g
    simp [ProofBuilder.next, interpretExtra]
  · simp only [ProofBuilder.next]
    refine ⟨by simp [interpretExtra, AbstractLatch.spec], ?_⟩
    by_cases hok : Network.TransitionOk st (.local_ dest ctx l)
    · obtain ⟨hd, hs⟩ := hok
      unfold Network.nextState
      simp only [not_not.mpr
        (show Network.TransitionOk st (.local_ dest ctx l) from ⟨hd, hs⟩),
        ↓reduceDIte]
      apply List.ext_getElem
      · simp [ProofBuilder.nextNodes]
      · intro i h1 h2
        simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen,
          List.getElem_map, Fin.getElem_fin, List.getElem_set]
        by_cases hdi : dest = i
        · subst hdi
          obtain ⟨n, hn⟩ : ∃ n, st.nodes[dest] = some n := by
            rw [getElem!_pos st.nodes dest hd] at hs
            exact Option.isSome_iff_exists.mp hs
          simp only [getElem!_pos st.nodes dest hd, hn,
            Option.get_some, ite_true, Option.map_some]
          simp only [LatchImplementation.program, LatchImplementation.handle,
            LatchImplementation.handleHelper, AbstractLatch.spec,
            AbstractLatch.nextNode, absNode, Embed.handler, Embed.input]
          cases l <;> simp only [Network.transitionEvent, Embed.event] <;>
            split <;> simp_all
        · have hi : i < st.nodes.length := by simpa using h1
          simp only [hdi, ite_false]
          rcases st.nodes[i] with _ | n
          · rfl
          · simp only [Option.map_some, AbstractLatch.spec,
                AbstractLatch.nextNode]
            split_ifs with hc
            · exact absurd hc.1 hdi
            · rfl
    · have hn : (Network.nextState crypto addr
          (Embed.handler ((LatchImplementation.program (Env := Buffer)
            (LazySig := LazySignature)).handle codec)) st
              (.local_ dest ctx l)).nodes =
            st.nodes := by
        unfold Network.nextState
        simp only [hok, not_false_eq_true, ↓reduceDIte]
        split <;> rfl
      rw [hn]
      apply List.ext_getElem
      · simp [ProofBuilder.nextNodes]
      · intro i h1 h2
        simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen,
          List.getElem_map, Fin.getElem_fin]
        have hi : i < st.nodes.length := by simpa using h1
        rcases hx : st.nodes[i] with _ | n
        · simp
        · simp only [Option.map_some, AbstractLatch.spec,
              AbstractLatch.nextNode]
          split_ifs with hc
          · exfalso
            obtain ⟨rfl, -⟩ := hc
            exact hok ⟨hi, by simp [getElem!_pos st.nodes dest hi, hx]⟩
          · rfl

theorem queryValid_interface {Message Nonce : Type}
    (pcall : AbstractLatch.PrivateCall)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (codec' : Codec.Bytes LatchImplementation.Message)
    (params : List (Option LatchAPI.Parameters))
    (st : Network.State LatchImplementation.Node) (id : NodeID)
    (evt : Event) (input : ProgramQuery.Input LazySignature)
    (n : LatchImplementation.Node) (hn : st.nodes[id]! = some n) :
    AbstractLatch.QueryValid pcall
      (ProofBuilder.interpretStateExtra codec' params interpretExtra
          interpretNode st) id evt
      (Embed.interface LatchImplementation.interface codec' n input) := by
  simp only [AbstractLatch.QueryValid, ProofBuilder.interpretStateExtra,
    interpretNodes_eq]
  rw [ifHonest_of_honestNode
      (honestNode_map.2 ⟨n, honestNode_iff_getElem!.2 hn, rfl⟩)]
  simp [Embed.interface, LatchImplementation.interface,
      LatchImplementation.interfaceHelper, absNode]

theorem reachable {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes LatchImplementation.Message)
    (params : List (Option LatchAPI.Parameters))
    (h : _root_.ProofBuilder.Params.Agree
        (fun p : LatchAPI.Parameters => p.user) params)
    (hI : LatchAPI.implParamsOk params) :
    ProofBuilder.ReducedConditions crypto addr codec params (refinement crypto)
      (ProofBuilder.networkProgram (Embed.leaf LatchImplementation.leaf))
      (Embed.interface LatchImplementation.interface)
      AbstractLatch.spec (privateCall crypto) none := by
  refine ⟨Orders.nat_spec, ?_, ?_, programHandleValid crypto codec, ?_,
      ?_, ?_, ?_, ?_⟩
  ·
    exact ProofBuilder.relation_eq
  ·
    exact ProofBuilder.queryValidCompatible_eq _
  ·
    intro st hinit
    refine ⟨trivial, ?_⟩
    obtain ⟨-, hnodes⟩ := hinit
    simp only [ProofBuilder.PublicInit, AbstractLatch.spec, AbstractLatch.Init,
      ProofBuilder.interpretStateExtra, refinement, interpretNodes_eq,
        interpretExtra]
    refine ⟨?_, ?_⟩
    · intro id p hp
      have hpx : params[id]! = some p := honestNode_iff_getElem!.1 hp
      have hu := interpretUser_ok params id h hI ⟨hp.lt, by simp [hpx]⟩
      simp only [hpx, Option.get_some] at hu
      exact hu.1
    intro id node hnode
    obtain ⟨n0, hn0, rfl⟩ := honestNode_map.1 hnode
    have hl : id < st.nodes.length := hn0.lt
    have hpl : id < params.length := by
      rw [hnodes] at hl; simpa [Network.initNodes] using hl
    rcases hp : params[id] with _ | p
    · exfalso
      have h0 := honestNode_iff_getElem!.1 hn0
      rw [getElem!_pos st.nodes id hl] at h0
      simp [hnodes, Network.initNodes, hp] at h0
    · have h0 : n0 = LatchImplementation.init p := by
        have h0 := honestNode_iff_getElem!.1 hn0
        rw [getElem!_pos st.nodes id hl] at h0
        simp [hnodes, Network.initNodes, hp, ProofBuilder.networkProgram,
          LatchImplementation.leaf] at h0
        exact h0.symm
      subst h0
      have hpx : params[id]! = some p := by rw [getElem!_pos params id hpl, hp]
      have hu := interpretUser_ok params id h hI ⟨hpl, by simp [hpx]⟩
      simp only [hpx, Option.get_some] at hu
      simp only [absNode, LatchImplementation.init, hu.1, hu.2]
      by_cases hc : id = interpretUser params <;> simp [hc]
  ·
    intro st id evt h
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h.2.2
    simp only [hn, Option.get_some]
    exact queryValid_interface (privateCall crypto) crypto codec codec params
        st id evt _ n hn
  ·
    intro st tr _
    exact ⟨trivial, nextNodes crypto codec params st tr⟩
  ·
    intro st tr id evt h _
    have hm := ProofBuilder.nextState_map_isSome crypto addr
      ((ProofBuilder.networkProgram
        (Embed.leaf LatchImplementation.leaf)).handle codec) st tr
    have hl' : id < (Network.nextState crypto addr
        ((ProofBuilder.networkProgram
          (Embed.leaf LatchImplementation.leaf)).handle codec)
          st tr).nodes.length := by
      rw [← List.length_map (f := Option.isSome), hm, List.length_map]
      exact h.2.1
    have hs' : (Network.nextState crypto addr
        ((ProofBuilder.networkProgram
          (Embed.leaf LatchImplementation.leaf)).handle codec)
          st tr).nodes[id]!.isSome = true := by
      have := congrArg (fun l => l[id]!) hm
      rw [getElem!_pos _ id (by simpa using hl'), getElem!_pos _ id
        (by simpa using h.2.1), List.getElem_map, List.getElem_map] at this
      rw [getElem!_pos _ id hl', this, ← getElem!_pos st.nodes id h.2.1]
      exact h.2.2.1
    obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hs'
    simp only [hn']
    exact queryValid_interface (privateCall crypto) crypto codec codec params _
        id evt _ n' hn'
  ·
    intro atask st tr _
    left
    trivial

noncomputable def proof {Nonce : Type} :
    ProofBuilder.Leaf LatchImplementation.Node Nonce Nat
      (AbstractLatch.sig AbstractLatch.PrivateCall
        LatchImplementation.Message) :=
  { prog := Embed.leaf LatchImplementation.leaf,
    spec := AbstractLatch.proofSpec,
    priv := privateCall,
    rte := fun crypto _ => refinement crypto,
    ImplParamsOk := fun _ => LatchAPI.implParamsOk }

theorem proof_ok {Nonce : Type} :
    ProofBuilder.LeafOk (proof (Nonce := Nonce)) := by
  refine ⟨codec_invertible, ?_, ?_⟩
  ·
    intro params node hemp
    simpa [proof, ProofBuilder.networkProgram, Embed.leaf,
      LatchImplementation.leaf, LatchImplementation.empty] using hemp
  · intro crypto addr codec params hI hok
    exact reachable crypto codec params hok.1 hI

end Async.LatchRemoveNetwork
