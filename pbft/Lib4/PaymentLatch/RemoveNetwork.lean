import Framework.Link.AbstractProof
import Framework.Link.Reduction
import Lib4.PaymentLatch.Spec
import Framework.Link.Spec
import Lib4.Pbft3.PaymentLatchImplementation

open Runtime (NodeID Event)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace PaymentLatchRemoveNetwork

def interpretUser (params : List (Option PaymentLatchAPI.Parameters)) :
    NodeID :=
  if h : params.length = 0 then
    0
  else
    match params[0]'(by omega) with
    | some v => v.user
    | none => interpretUser (params.drop 1)
termination_by params.length
decreasing_by simp only [List.length_drop]; omega

def UsersAgree (params : List (Option PaymentLatchAPI.Parameters)) : Prop :=
  ∀ i : Nat, ∀ j : Nat,
    ∀ h : i < params.length ∧ j < params.length ∧ params[i]!.isSome = true ∧
      params[j]!.isSome = true,
    (params[i]!.get h.2.2.1).user = (params[j]!.get h.2.2.2).user

theorem interpretUser_cons (a : Option PaymentLatchAPI.Parameters)
    (l : List (Option PaymentLatchAPI.Parameters)) : interpretUser (a :: l) =
      match a with | some v => v.user | none => interpretUser l := by
  rw [interpretUser]
  cases a <;> simp

theorem interpretUser_agrees (params : List (Option PaymentLatchAPI.Parameters))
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

theorem interpretUser_ok (params : List (Option PaymentLatchAPI.Parameters))
    (id : Nat)
    (h1 : ProofBuilder.Params.Agree PaymentLatchAPI.Parameters.user params)
    (hI : PaymentLatchImplementation.implParamsOk params)
    (h2 : id < params.length ∧ params[id]!.isSome = true) :
    (params[id]!.get h2.2).user = interpretUser params ∧
    (params[id]!.get h2.2).id = id := by
  obtain ⟨u, hu⟩ := h1
  have hagree : UsersAgree params := fun i j h =>
    (hu i _ (honestNode_of_guard ⟨h.1, h.2.2.1⟩)).trans
      (hu j _ (honestNode_of_guard ⟨h.2.1, h.2.2.2⟩)).symm
  exact ⟨interpretUser_agrees params id hagree h2,
      hI id _ (honestNode_of_guard h2)⟩

def interpretExtra (codec : Codec.Bytes PaymentLatchImplementation.Message)
    (params : List (Option PaymentLatchAPI.Parameters))
    (st : EnumeratedNetwork.State PaymentLatchImplementation.Node) :
      AbstractPaymentLatch.ExtraState :=
  { user := interpretUser params }

def interpretNode (codec : Codec.Bytes PaymentLatchImplementation.Message)
    (params : List (Option PaymentLatchAPI.Parameters))
    (st : EnumeratedNetwork.State PaymentLatchImplementation.Node) (id : NodeID)
    (node : PaymentLatchImplementation.Node) : AbstractPaymentLatch.Node :=
  { owner := node.owner, busy := node.busy }

def interpretTransition {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes PaymentLatchImplementation.Message)
    (params : List (Option PaymentLatchAPI.Parameters))
    (st : EnumeratedNetwork.State PaymentLatchImplementation.Node)
    (tr : EnumeratedNetwork.Transition PaymentLatchAPI.Context Nonce) :
    AbstractPaymentLatch.ExtraTransition :=
  {}

def measure_ {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes PaymentLatchImplementation.Message)
    (params : List (Option PaymentLatchAPI.Parameters))
    (task : AbstractPaymentLatch.Task)
    (st : EnumeratedNetwork.State PaymentLatchImplementation.Node) : Nat × EnumeratedNetwork.Task :=
  (0, EnumeratedNetwork.Task.stabilizeF)

def Invar (codec : Codec.Bytes PaymentLatchImplementation.Message)
    (params : List (Option PaymentLatchAPI.Parameters))
    (st : EnumeratedNetwork.State PaymentLatchImplementation.Node) : Prop :=
  True

abbrev Route (Nonce : Type) :=
  ProofBuilder.Route PaymentLatchAPI.Parameters PaymentLatchImplementation.Node
    AbstractPaymentLatch.ExtraState AbstractPaymentLatch.ExtraTransition
      AbstractPaymentLatch.Node
    PaymentLatchImplementation.Message PaymentLatchAPI.Context Nonce
      AbstractPaymentLatch.Task Nat

def refinement {Nonce : Type} (crypto : Cryptosystem Nonce) : Route Nonce :=
  { pfx0 := 0,
    Less := Orders.Nat_,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := interpretTransition,
    measure := measure_,
    Invar := Invar }

def privateCall {Nonce : Type} (crypto : Cryptosystem Nonce) :
    AbstractPaymentLatch.PrivateCall :=
  {}

theorem programHandleValid {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes PaymentLatchImplementation.Message) :
    ProofBuilder.ProgramHandleValid
      (PaymentLatchImplementation.program (Env := Buffer)
        (LazySig := LazySignature))
      PaymentLatchImplementation.interface crypto codec Eq Eq := by
  refine ProofBuilder.programHandleValid_eq _ _ crypto codec _ ?_
  intro node inputb ctx honest signed time
  simp only [ProofBuilder.ProgramHandleValidAt, ProgramCodec.program,
    PaymentLatchImplementation.program, PaymentLatchImplementation.handle,
    PaymentLatchImplementation.handleHelper,
      PaymentLatchImplementation.interface]
  refine ⟨?_, ?_, ?_, nofun, ?_⟩
  · split <;> (try split) <;> simp
  · split <;> (try split) <;>
        simp [ProofBuilder.TransmissionEncodingValidBuffer]
  · trivial
  · simp

theorem codec_invertible :
    Codec.Invertible PaymentLatchImplementation.messageCodec := by
  intro msg
  cases msg
  decide

def absNode (n : PaymentLatchImplementation.Node) : AbstractPaymentLatch.Node :=
  { owner := n.owner, busy := n.busy }

theorem interpretNodes_eq
    (codec : Codec.Bytes PaymentLatchImplementation.Message)
    (params : List (Option PaymentLatchAPI.Parameters))
    (st : EnumeratedNetwork.State PaymentLatchImplementation.Node) :
    ProofBuilder.interpretNodes interpretNode codec params st =
      st.nodes.map (Option.map absNode) := by
  apply List.ext_getElem
  · simp [ProofBuilder.interpretNodes]
  · intro i h1 h2
    simp only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen,
        List.getElem_map]
    split <;> simp_all [interpretNode, absNode]

theorem nextNodes {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PaymentLatchImplementation.Message)
    (params : List (Option PaymentLatchAPI.Parameters))
    (st : EnumeratedNetwork.State PaymentLatchImplementation.Node)
    (tr : EnumeratedNetwork.Transition PaymentLatchAPI.Context Nonce) :
    let rte := refinement crypto
    let vx :=
      AbstractPaymentLatch.spec (Message := PaymentLatchImplementation.Message)
      (Nonce := Nonce)
    let ast :=
      ProofBuilder.interpretStateExtra codec params rte.refst rte.refn st
    let atr : AbstractNetwork.Transition PaymentLatchAPI.Context Nonce
        AbstractPaymentLatch.ExtraTransition :=
      { base := NetworkAbstraction.filterTransition st tr,
        abs := rte.reftr crypto codec params st tr }
    let st' := EnumeratedNetwork.nextState crypto
      addr ((PaymentLatchImplementation.program (Env := Buffer)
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
        addr ((PaymentLatchImplementation.program (Env := Buffer)
          (LazySig := LazySignature)).handle codec) st
            (.global g)).nodes = st.nodes := by
      cases g <;> unfold EnumeratedNetwork.nextState <;> split <;> simp_all
    rw [hn]
    by_cases hT : EnumeratedNetwork.TickOk st.sched st.nodes.length <;> cases g <;>
      simp [ProofBuilder.next, NetworkAbstraction.filterTransition, hT,
        interpretExtra, AbstractPaymentLatch.spec]
  · have hf : NetworkAbstraction.filterTransition st (.local_ dest ctx l) =
        (.local_ dest ctx l : EnumeratedNetwork.Transition
            PaymentLatchAPI.Context Nonce) := by
      simp [NetworkAbstraction.filterTransition]
    simp only [hf, ProofBuilder.next]
    refine ⟨by simp [interpretExtra, AbstractPaymentLatch.spec], ?_⟩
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
          simp only [PaymentLatchImplementation.program,
            PaymentLatchImplementation.handle,
            PaymentLatchImplementation.handleHelper, AbstractPaymentLatch.spec,
            AbstractPaymentLatch.nextNode, absNode]
          cases l <;> simp only [EnumeratedNetwork.transitionEvent] <;> split <;> simp_all
        · have hi : i < st.nodes.length := by simpa using h1
          simp only [hdi, ite_false]
          rcases st.nodes[i] with _ | n
          · rfl
          · simp only [Option.map_some, AbstractPaymentLatch.spec,
                AbstractPaymentLatch.nextNode]
            split_ifs with hc
            · exact absurd hc.1 hdi
            · rfl
    · have hn : (EnumeratedNetwork.nextState crypto
          addr ((PaymentLatchImplementation.program (Env := Buffer)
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
        · simp only [Option.map_some, AbstractPaymentLatch.spec,
              AbstractPaymentLatch.nextNode]
          split_ifs with hc
          · exfalso
            obtain ⟨rfl, hnt, -⟩ := hc
            apply hok
            refine ⟨hi, by simp [getElem!_pos st.nodes dest hi, hx], ?_⟩
            cases l <;> simp_all
          · rfl

theorem queryValid_interface {Message Nonce : Type}
    (pcall : AbstractPaymentLatch.PrivateCall)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (codec' : Codec.Bytes PaymentLatchImplementation.Message)
    (params : List (Option PaymentLatchAPI.Parameters))
    (st : EnumeratedNetwork.State PaymentLatchImplementation.Node) (id : NodeID)
    (evt : Event) (input : ProgramQuery.Input LazySignature)
    (n : PaymentLatchImplementation.Node) (hn : st.nodes[id]! = some n) :
    AbstractPaymentLatch.QueryValid pcall
      (ProofBuilder.interpretStateExtra codec' params interpretExtra
          interpretNode st) id evt
      (PaymentLatchImplementation.interface codec' n input) := by
  simp only [AbstractPaymentLatch.QueryValid, ProofBuilder.interpretStateExtra,
    interpretNodes_eq]
  have hl : id < st.nodes.length := (honestNode_iff_getElem!.2 hn).lt
  have hx : (List.map (Option.map absNode) st.nodes)[id]! =
      some (absNode n) := by
    rw [getElem!_pos (List.map (Option.map absNode) st.nodes) id
      (by simpa using hl), List.getElem_map, ← getElem!_pos st.nodes id hl, hn]
    rfl
  rw [ifHonest_of_honestNode (honestNode_iff_getElem!.2 hx)]
  simp [PaymentLatchImplementation.interface,
    PaymentLatchImplementation.interfaceHelper, absNode]

theorem reachable {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PaymentLatchImplementation.Message)
    (params : List (Option PaymentLatchAPI.Parameters))
    (h : ProofBuilder.Params.Agree PaymentLatchAPI.Parameters.user params)
    (hI : PaymentLatchImplementation.implParamsOk params) :
    ProofBuilder.ReducedConditions crypto addr codec params (refinement crypto)
      (ProofBuilder.networkProgram PaymentLatchImplementation.leaf)
      PaymentLatchImplementation.interface
      AbstractPaymentLatch.spec (privateCall crypto) none := by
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
    simp only [ProofBuilder.PublicInit, AbstractPaymentLatch.spec,
      AbstractPaymentLatch.Init,
      ProofBuilder.interpretStateExtra, refinement, interpretNodes_eq,
        interpretExtra]
    refine ⟨?_, ?_⟩
    · intro id p hp
      have hpx : params[id]! = some p := honestNode_iff_getElem!.1 hp
      have hu := interpretUser_ok params id h hI ⟨hp.lt, by simp [hpx]⟩
      simp only [hpx, Option.get_some] at hu
      exact hu.1
    · intro id node hid
      have hid' := honestNode_iff_getElem!.1 hid
      have hl : id < st.nodes.length := by simpa using hid.lt
      have hpl : id < params.length := by
        rw [hnodes] at hl; simpa [EnumeratedNetwork.initNodes] using hl
      rcases hp : params[id] with _ | p
      · exfalso
        rw [getElem!_pos (List.map (Option.map absNode) st.nodes) id hid.lt]
            at hid'
        simp [hnodes, EnumeratedNetwork.initNodes, hp] at hid'
      · have hx : (List.map (Option.map absNode) st.nodes)[id]! =
            some (absNode (PaymentLatchImplementation.init p)) := by
          rw [getElem!_pos (List.map (Option.map absNode) st.nodes) id hid.lt]
          simp [hnodes, EnumeratedNetwork.initNodes, hp, ProofBuilder.networkProgram,
            PaymentLatchImplementation.leaf]
        have hpx :
            params[id]! = some p := by rw [getElem!_pos params id hpl, hp]
        have hu := interpretUser_ok params id h hI ⟨hpl, by simp [hpx]⟩
        simp only [hpx, Option.get_some] at hu
        rw [hx] at hid'
        cases hid'
        simp only [absNode, PaymentLatchImplementation.init, hu.1, hu.2]
        by_cases hc : id = interpretUser params <;> simp [hc]
  ·
    intro st id evt h
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h.2.2
    simp only [hn, Option.get_some]
    exact queryValid_interface (privateCall crypto) crypto codec codec params
        st id evt _ n hn
  ·
    intro st tr _
    exact ⟨trivial, nextNodes crypto (addr := addr) codec params st tr⟩
  ·
    intro st tr id evt h _
    have hm := ProofBuilder.nextState_map_isSome crypto
      addr ((ProofBuilder.networkProgram PaymentLatchImplementation.leaf).handle
          codec) st tr
    have hl' : id < (EnumeratedNetwork.nextState crypto
        addr ((ProofBuilder.networkProgram PaymentLatchImplementation.leaf).handle
          codec) st tr).nodes.length := by
      rw [← List.length_map (f := Option.isSome), hm, List.length_map]
      exact h.2.1
    have hs' : (EnumeratedNetwork.nextState crypto
        addr ((ProofBuilder.networkProgram PaymentLatchImplementation.leaf).handle
          codec) st tr).nodes[id]!.isSome = true := by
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
    ProofBuilder.Leaf PaymentLatchImplementation.Node Nonce Nat
      (AbstractPaymentLatch.sig AbstractPaymentLatch.PrivateCall
        PaymentLatchImplementation.Message) :=
  { prog := PaymentLatchImplementation.leaf,
    spec := AbstractPaymentLatch.proofSpec,
    priv := privateCall,
    rte := fun crypto _ => refinement crypto,
    ImplParamsOk := fun _ => PaymentLatchImplementation.implParamsOk }

theorem proof_ok {Nonce : Type} :
    ProofBuilder.LeafOk (proof (Nonce := Nonce)) := by
  refine ⟨codec_invertible, ?_, ?_, ?_⟩
  ·
    intro codec params input hto
    simp only [proof, ProofBuilder.networkProgram,
      PaymentLatchImplementation.leaf, PaymentLatchImplementation.handle,
        PaymentLatchImplementation.handleHelper]
    split
    · rfl
    next hne =>
      rcases hev : input.evt with _ | t | _ <;> simp_all
  ·
    intro params node hemp
    simpa [proof, ProofBuilder.networkProgram, PaymentLatchImplementation.leaf,
      PaymentLatchImplementation.empty] using hemp
  · intro crypto addr codec params hI hok
    exact reachable crypto (addr := addr) codec params hok.1 hI

end PaymentLatchRemoveNetwork
