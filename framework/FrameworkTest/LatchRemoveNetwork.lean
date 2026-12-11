import FrameworkTest.LatchSpec
import Framework.Link.Spec
import Framework.Link.Reduction
import Framework.Link.AbstractProof
import FrameworkTest.LatchImplementation

open Runtime (NodeID Event)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace LatchRemoveNetwork

def interpretUser (params : List (Option LatchAPI.Parameters)) : NodeID :=
  if h : params.length = 0 then
    0
  else
    match params[0]'(by omega) with
    | some v => v.user
    | none => interpretUser (params.drop 1)
termination_by params.length
decreasing_by simp only [List.length_drop]; omega

def UsersAgree (params : List (Option LatchAPI.Parameters)) : Prop :=
  ∀ i : Nat, ∀ j : Nat,
    ∀ h : i < params.length ∧ j < params.length ∧ params[i]!.isSome = true ∧
      params[j]!.isSome = true,
    (params[i]!.get h.2.2.1).user = (params[j]!.get h.2.2.2).user

theorem interpretUser_cons (a : Option LatchAPI.Parameters)
    (l : List (Option LatchAPI.Parameters)) : interpretUser (a :: l) =
      match a with | some v => v.user | none => interpretUser l := by
  rw [interpretUser]
  cases a <;> simp

theorem interpretUser_agrees (params : List (Option LatchAPI.Parameters))
    (id : Nat) (h1 : UsersAgree params)
    (h2 : id < params.length ∧ params[id]!.isSome = true) :
    (params[id]!.get h2.2).user = interpretUser params := by
  induction params generalizing id with
  | nil => simp at h2
  | cons a l ih =>
    rw [interpretUser_cons]
    cases a with
    | some v =>
      have := h1 id 0 ⟨h2.1, by simp, h2.2, by simp⟩
      rw [this]
      simp
    | none =>
      obtain ⟨hl, hs⟩ := h2
      cases id with
      | zero => simp at hs
      | succ k =>
        have hagree : UsersAgree l := by
          intro i j h
          have := h1 (i + 1) (j + 1) ⟨by simp; omega, by simp; omega, by simpa
                                                                          using
                                                                          h.2.2.1,
            by simpa using h.2.2.2⟩
          simpa using this
        have := ih k hagree ⟨by simpa using hl, by simpa using hs⟩
        simpa using this

theorem interpretUser_ok (params : List (Option LatchAPI.Parameters)) (id : Nat)
    (h1 : ProofBuilder.Params.Agree (fun p : LatchAPI.Parameters => p.user)
        params) (hI : LatchAPI.implParamsOk params)
    (h2 : id < params.length ∧ params[id]!.isSome = true) :
    (params[id]!.get h2.2).user = interpretUser params ∧
    (params[id]!.get h2.2).id = id := by
  obtain ⟨u, hu⟩ := h1
  have hagree : UsersAgree params := fun i j h =>
    (hu i _ (honestNode_of_guard ⟨h.1, h.2.2.1⟩)).trans
      (hu j _ (honestNode_of_guard ⟨h.2.1, h.2.2.2⟩)).symm
  exact ⟨interpretUser_agrees params id hagree h2,
      hI id _ (honestNode_of_guard h2)⟩

def interpretExtra (codec : Codec.Bytes LatchImplementation.Message)
    (params : List (Option LatchAPI.Parameters))
    (st : EnumeratedNetwork.State LatchImplementation.Node) : AbstractLatch.ExtraState :=
  { user := interpretUser params }

def interpretNode (codec : Codec.Bytes LatchImplementation.Message)
    (params : List (Option LatchAPI.Parameters))
    (st : EnumeratedNetwork.State LatchImplementation.Node) (id : NodeID)
    (node : LatchImplementation.Node) : AbstractLatch.Node :=
  { owner := node.owner, busy := node.busy }

def interpretTransition {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LatchImplementation.Message)
    (params : List (Option LatchAPI.Parameters))
    (st : EnumeratedNetwork.State LatchImplementation.Node)
    (tr : EnumeratedNetwork.Transition LatchAPI.Context Nonce) :
    AbstractLatch.ExtraTransition :=
  {}

def measure_ {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LatchImplementation.Message)
    (params : List (Option LatchAPI.Parameters)) (task : AbstractLatch.Task)
    (st : EnumeratedNetwork.State LatchImplementation.Node) : Nat × EnumeratedNetwork.Task :=
  (0, EnumeratedNetwork.Task.stabilizeF)

def Invar (codec : Codec.Bytes LatchImplementation.Message)
    (params : List (Option LatchAPI.Parameters))
    (st : EnumeratedNetwork.State LatchImplementation.Node) : Prop :=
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
    ProofBuilder.ProgramHandleValid (LatchImplementation.program (Env := Buffer)
        (LazySig := LazySignature))
      LatchImplementation.interface crypto codec Eq Eq := by
  refine ProofBuilder.programHandleValid_eq _ _ crypto codec _ ?_
  intro node inputb ctx honest signed time
  simp only [ProofBuilder.ProgramHandleValidAt, ProgramCodec.program,
    LatchImplementation.program, LatchImplementation.handle,
    LatchImplementation.handleHelper, LatchImplementation.interface]
  refine ⟨?_, ?_, ?_, nofun, ?_⟩
  · split <;> (try split) <;> simp
  · split <;> (try split) <;>
        simp [ProofBuilder.TransmissionEncodingValidBuffer]
  · trivial
  · simp

theorem codec_invertible :
    Codec.Invertible LatchImplementation.messageCodec := by
  intro msg
  cases msg
  decide

def absNode (n : LatchImplementation.Node) : AbstractLatch.Node :=
  { owner := n.owner, busy := n.busy }

theorem interpretNodes_eq (codec : Codec.Bytes LatchImplementation.Message)
    (params : List (Option LatchAPI.Parameters))
    (st : EnumeratedNetwork.State LatchImplementation.Node) :
    ProofBuilder.interpretNodes interpretNode codec params st =
      st.nodes.map (Option.map absNode) := by
  apply List.ext_getElem
  · simp [ProofBuilder.interpretNodes]
  · intro i h1 h2
    simp only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen,
        List.getElem_map]
    split <;> simp_all [interpretNode, absNode]

theorem nextNodes {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LatchImplementation.Message)
    (params : List (Option LatchAPI.Parameters))
    (st : EnumeratedNetwork.State LatchImplementation.Node)
    (tr : EnumeratedNetwork.Transition LatchAPI.Context Nonce) :
    let rte := refinement crypto
    let vx := AbstractLatch.spec (Message := LatchImplementation.Message)
      (Nonce := Nonce)
    let ast :=
      ProofBuilder.interpretStateExtra codec params rte.refst rte.refn st
    let atr : AbstractNetwork.Transition LatchAPI.Context Nonce
        AbstractLatch.ExtraTransition :=
      { base := NetworkAbstraction.filterTransition st tr,
        abs := rte.reftr crypto codec params st tr }
    let st' := EnumeratedNetwork.nextState crypto
      addr ((LatchImplementation.program (Env := Buffer)
        (LazySig := LazySignature)).handle codec) st tr
    let ast' :=
      ProofBuilder.interpretStateExtra codec params rte.refst rte.refn st'
    ast'.extra =
      (ProofBuilder.next vx.Tickp (vx.extra' crypto codec (privateCall crypto))
      (vx.node' crypto codec (privateCall crypto)) ast atr).extra ∧ ast'.nodes =
        (ProofBuilder.next vx.Tickp
            (vx.extra' crypto codec (privateCall crypto))
            (vx.node' crypto codec (privateCall crypto)) ast atr).nodes := by
  simp only [refinement, ProofBuilder.interpretStateExtra, interpretNodes_eq]
  rcases tr with ⟨g⟩ | ⟨dest, ctx, l⟩
  · have hn : (EnumeratedNetwork.nextState crypto
        addr ((LatchImplementation.program (Env := Buffer)
          (LazySig := LazySignature)).handle codec) st
            (.global g)).nodes = st.nodes := by
      cases g <;> unfold EnumeratedNetwork.nextState <;> split <;> simp_all
    rw [hn]
    by_cases hT : EnumeratedNetwork.TickOk st.sched st.nodes.length <;> cases g <;>
      simp [ProofBuilder.next, NetworkAbstraction.filterTransition, hT,
        interpretExtra, AbstractLatch.spec]
  · have hf : NetworkAbstraction.filterTransition st (.local_ dest ctx l) =
        (.local_ dest ctx l : EnumeratedNetwork.Transition LatchAPI.Context Nonce) := by
      simp [NetworkAbstraction.filterTransition]
    simp only [hf, ProofBuilder.next]
    refine ⟨by simp [interpretExtra, AbstractLatch.spec], ?_⟩
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    by_cases hok : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l)
    · obtain ⟨hd, hs, ht⟩ := hok
      unfold EnumeratedNetwork.nextState
      simp only [not_not.mpr
        (show EnumeratedNetwork.TransitionOk st (.local_ dest ctx l) from ⟨hd, hs, ht⟩),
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
            AbstractLatch.nextNode, absNode]
          cases l <;> simp only [EnumeratedNetwork.transitionEvent] <;> split <;> simp_all
        · have hi : i < st.nodes.length := by simpa using h1
          simp only [hdi, ite_false]
          rcases st.nodes[i] with _ | n
          · rfl
          · simp only [Option.map_some, AbstractLatch.spec,
                AbstractLatch.nextNode]
            split_ifs with hc
            · exact absurd hc.1 hdi
            · rfl
    · have hn : (EnumeratedNetwork.nextState crypto
          addr ((LatchImplementation.program (Env := Buffer)
            (LazySig := LazySignature)).handle codec) st
              (.local_ dest ctx l)).nodes =
            st.nodes := by
        unfold EnumeratedNetwork.nextState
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
            obtain ⟨rfl, hnt, -⟩ := hc
            apply hok
            refine ⟨hi, by simp [getElem!_pos st.nodes dest hi, hx], ?_⟩
            cases l <;> simp_all
          · rfl

theorem queryValid_interface {Message Nonce : Type}
    (pcall : AbstractLatch.PrivateCall)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (codec' : Codec.Bytes LatchImplementation.Message)
    (params : List (Option LatchAPI.Parameters))
    (st : EnumeratedNetwork.State LatchImplementation.Node) (id : NodeID)
    (evt : Event) (input : ProgramQuery.Input LazySignature)
    (n : LatchImplementation.Node) (hn : st.nodes[id]! = some n) :
    AbstractLatch.QueryValid pcall
      (ProofBuilder.interpretStateExtra codec' params interpretExtra
          interpretNode st) id evt
      (LatchImplementation.interface codec' n input) := by
  simp only [AbstractLatch.QueryValid, ProofBuilder.interpretStateExtra,
    interpretNodes_eq]
  rw [ifHonest_of_honestNode
      (honestNode_map.2 ⟨n, honestNode_iff_getElem!.2 hn, rfl⟩)]
  simp [LatchImplementation.interface, LatchImplementation.interfaceHelper,
      absNode]

theorem reachable {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LatchImplementation.Message)
    (params : List (Option LatchAPI.Parameters))
    (h : ProofBuilder.Params.Agree (fun p : LatchAPI.Parameters => p.user)
        params) (hI : LatchAPI.implParamsOk params) :
    ProofBuilder.ReducedConditions crypto addr codec params (refinement crypto)
      (ProofBuilder.networkProgram LatchImplementation.leaf)
      LatchImplementation.interface
      AbstractLatch.spec (privateCall crypto) none := by
  refine ⟨Orders.nat_spec, ?_, ?_, programHandleValid crypto codec, ?_,
      ?_, ?_, ?_, ?_⟩
  ·
    exact ProofBuilder.relation_eq
  ·
    exact ProofBuilder.queryValidCompatible_eq _
  ·
    intro st
    refine ⟨fun _ => trivial, fun hinit => ⟨trivial, ?_⟩⟩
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
      rw [hnodes] at hl; simpa [EnumeratedNetwork.initNodes] using hl
    rcases hp : params[id] with _ | p
    · exfalso
      have h0 := honestNode_iff_getElem!.1 hn0
      rw [getElem!_pos st.nodes id hl] at h0
      simp [hnodes, EnumeratedNetwork.initNodes, hp] at h0
    · have h0 : n0 = LatchImplementation.init p := by
        have h0 := honestNode_iff_getElem!.1 hn0
        rw [getElem!_pos st.nodes id hl] at h0
        simp [hnodes, EnumeratedNetwork.initNodes, hp, ProofBuilder.networkProgram,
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
    have hm := ProofBuilder.nextState_map_isSome crypto
      addr ((ProofBuilder.networkProgram LatchImplementation.leaf).handle codec) st
        tr
    have hl' : id < (EnumeratedNetwork.nextState crypto
        addr ((ProofBuilder.networkProgram LatchImplementation.leaf).handle codec)
          st tr).nodes.length := by
      rw [← List.length_map (f := Option.isSome), hm, List.length_map]
      exact h.2.1
    have hs' : (EnumeratedNetwork.nextState crypto
        addr ((ProofBuilder.networkProgram LatchImplementation.leaf).handle codec)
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
  { prog := LatchImplementation.leaf,
    spec := AbstractLatch.proofSpec,
    priv := privateCall,
    rte := fun crypto _ => refinement crypto,
    ImplParamsOk := fun _ => LatchAPI.implParamsOk }

theorem proof_ok {Nonce : Type} :
    ProofBuilder.LeafOk (proof (Nonce := Nonce)) := by
  refine ⟨codec_invertible, ?_, ?_, ?_⟩
  ·
    intro codec params input hto
    simp only [proof, ProofBuilder.networkProgram, LatchImplementation.leaf,
      LatchImplementation.handle, LatchImplementation.handleHelper]
    split
    · rfl
    next hne =>
      rcases hev : input.evt with _ | t | _ <;> simp_all
  ·
    intro params node hemp
    simpa [proof, ProofBuilder.networkProgram, LatchImplementation.leaf,
      LatchImplementation.empty] using hemp
  · intro crypto addr codec params hI hok
    exact reachable crypto codec params hok.1 hI

end LatchRemoveNetwork
