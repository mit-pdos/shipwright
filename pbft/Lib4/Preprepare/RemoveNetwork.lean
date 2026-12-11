import Framework.Link.Reduction
import Framework.Link.AbstractProof
import Framework.Link.Spec
import Lib4.Pbft3.PreprepareImplementation
import Framework.Pbftaux.Spec.LibraryFacts
import Lib4.Preprepare.Spec
import Framework.Std.Lemmas
import Framework.Linkaux.OkFrom

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace PreprepareNetwork

abbrev State := EnumeratedNetwork.State PreprepareImplementation.Node

abbrev Transition (Nonce : Type) :=
    EnumeratedNetwork.Transition PreprepareAPI.Context Nonce

abbrev Task := EnumeratedNetwork.Task

noncomputable def spec {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (params : List (Option PreprepareAPI.Parameters)) :
    SimpleSpec.T State (Transition Nonce) Task :=
  let prog := ProgramCodec.program
    (PreprepareImplementation.program (Env := Buffer)
      (LazySig := LazySignature)) codec
  SimpleNetwork.spec prog crypto addr params

end PreprepareNetwork

namespace PreprepareRemoveNetwork

noncomputable def systemEnv {C NN : Type} (crypto : Cryptosystem NN)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (input : Runtime.Input Buffer C LazySignature) :
    Runtime.Input Buffer C LazySignature :=
  { input with sys := EnumeratedNetwork.procedures crypto honest signed time }

theorem ppData_dec {codec : Codec.Bytes PreprepareImplementation.Message}
    (hc : Codec.Invertible codec) (hash : Runtime.Hasher) (pay : ViewProof) :
    codec.dec (PreprepareImplementation.ppData hash codec pay) =
      some (.rawDigest (hash pay)) := by
  have h := hc (.rawDigest (hash pay))
  simpa [Codec.invertibleFor, PreprepareImplementation.ppData] using h

theorem ppData_isSome {codec : Codec.Bytes PreprepareImplementation.Message}
    (hc : Codec.Invertible codec) (hash : Runtime.Hasher) (pay : ViewProof) :
    (codec.dec (PreprepareImplementation.ppData hash codec pay)).isSome = true := by
  rw [ppData_dec hc]; rfl

theorem ppData_inj {Nonce : Type} (crypto : Cryptosystem Nonce)
    {codec : Codec.Bytes PreprepareImplementation.Message}
    (hc : Codec.Invertible codec) {pay pay' : ViewProof}
    (h : PreprepareImplementation.ppData crypto.hash codec pay =
      PreprepareImplementation.ppData crypto.hash codec pay') : pay = pay' := by
  have h' := congrArg codec.dec h
  rw [ppData_dec hc, ppData_dec hc] at h'
  simp only [Option.some.injEq, PreprepareImplementation.Message.rawDigest.injEq] at h'
  exact crypto.hash_injective h'

theorem decodePay_isSome {codec : Codec.Bytes PreprepareImplementation.Message}
    {msg : Runtime.Message}
    (h : (PreprepareImplementation.decodePay codec msg).isSome = true) :
    (codec.dec msg).isSome = true := by
  unfold PreprepareImplementation.decodePay at h
  split at h <;> simp_all

theorem decodePay_enc {codec : Codec.Bytes PreprepareImplementation.Message}
    (hc : Codec.Invertible codec) (pay : ViewProof) :
    PreprepareImplementation.decodePay codec (codec.enc (.proposal pay)) =
      some pay := by
  have h := hc (.proposal pay)
  simp only [Codec.invertibleFor, beq_iff_eq] at h
  simp [PreprepareImplementation.decodePay, h]

theorem programHandleValid {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (hcodec : Codec.Invertible codec) :
    ProofBuilder.ProgramHandleValid
      (PreprepareImplementation.program (Env := Buffer)
        (LazySig := LazySignature))
      (PreprepareImplementation.interface (LazySig := LazySignature))
      crypto codec Eq AbstractPreprepare.QueryEquivalence := by
  refine ProofBuilder.programHandleValid_eq _ _ crypto codec _ ?_
  intro node inputb ctx honest signed time
  rcases inputb with ⟨sys, env, ictx, evt⟩
  have hver : ∀ (src : NodeID) (m : Runtime.Message) (sig : EnumeratedNetwork.Signature),
      (codec.dec m).isSome = true →
      EnumeratedNetwork.verify crypto honest signed src m sig () =
        EnumeratedNetwork.verify crypto honest (ProofBuilder.signedFilter codec signed)
          src m sig () := by
    intro src m sig hm
    simp only [EnumeratedNetwork.verify, ProofBuilder.signedFilter, Finset.mem_image,
        Finset.mem_filter]
    congr 1
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => ⟨_, ⟨h2 h, hm⟩, rfl⟩⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h => ?_⟩
      obtain ⟨⟨s, mm⟩, ⟨he, -⟩, heq⟩ := h2 h
      simp only [EnumeratedNetwork.Envelope.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact he
  have hverk : ∀ (i : NodeID) (p : ViewProof) (sig : EnumeratedNetwork.Signature),
      node.params.dir.verifier (EnumeratedNetwork.verifyKey crypto honest signed) i
          (PreprepareImplementation.ppData crypto.hash codec p) sig () =
        node.params.dir.verifier (EnumeratedNetwork.verifyKey crypto honest
          (ProofBuilder.signedFilter codec signed)) i
          (PreprepareImplementation.ppData crypto.hash codec p) sig () :=
    fun i p sig => EnumeratedNetwork.atNodes_verify_congr _ _ _ _ _ _ _ _
      (fun src => hver src _ sig (ppData_isSome hcodec _ p))
  refine ⟨?_, ?_, ?_, nofun, ?_⟩
  · by_cases hr : ictx.retire () = true
    · simp [ProgramCodec.program, PreprepareImplementation.program,
        PreprepareImplementation.handle, PreprepareImplementation.handleHelper,
        Runtime.Input.atNodes,
      EnumeratedNetwork.procedures, hr]
    rcases evt with _ | _ | ⟨emsg, esigs⟩
    all_goals simp only [ProgramCodec.program,
      PreprepareImplementation.program, PreprepareImplementation.handle,
      Runtime.Input.atNodes, Runtime.Procedures.atNodes_verify,
      Runtime.Procedures.atNodes_transmit, Runtime.Procedures.atNodes_sign,
      Runtime.Procedures.atNodes_hash, EnumeratedNetwork.procedures,
      PreprepareImplementation.handleHelper,
        PreprepareImplementation.handleActive, hr,
      Bool.false_eq_true, ↓reduceIte]
    · split
      · split
        · simp
        · split
          · rw [LibraryFacts.transmitAll_transmitter_union _ env]
          · simp
      · simp
    · simp
    · split
      · simp
      · split
        · simp
        · by_cases hc : ((PreprepareImplementation.decodePay codec emsg).isSome &&
                node.params.dir.verifier (EnumeratedNetwork.verifyKey crypto honest signed)
                  (PreprepareImplementation.leader node)
                  (PreprepareImplementation.ppData crypto.hash codec
                    (PreprepareImplementation.decodePay codec emsg).get!)
                  esigs[0]! ()) = true
          · simp only [hc, ↓reduceIte]
            split <;> simp
          · simp only [hc, ↓reduceIte, Bool.false_eq_true]
            simp
  · by_cases hr : ictx.retire () = true
    · simp [ProgramCodec.program, PreprepareImplementation.program,
        PreprepareImplementation.handle, PreprepareImplementation.handleHelper,
        Runtime.Input.atNodes,
      EnumeratedNetwork.procedures, hr, ProofBuilder.TransmissionEncodingValidBuffer]
    rcases evt with _ | _ | ⟨emsg, esigs⟩
    all_goals simp only [ProgramCodec.program,
      PreprepareImplementation.program, PreprepareImplementation.handle,
      Runtime.Input.atNodes, Runtime.Procedures.atNodes_verify,
      Runtime.Procedures.atNodes_transmit, Runtime.Procedures.atNodes_sign,
      Runtime.Procedures.atNodes_hash, EnumeratedNetwork.procedures,
      PreprepareImplementation.handleHelper,
        PreprepareImplementation.handleActive, hr,
      Bool.false_eq_true, ↓reduceIte]
    · split
      · split
        · simp [ProofBuilder.TransmissionEncodingValidBuffer]
        · split
          · intro tx htx
            obtain ⟨hm, hs⟩ := LibraryFacts.transmitAll_transmitter_mem _
              _ _ _ tx htx
            refine ⟨⟨_, hm.symm⟩, ?_⟩
            intro j hj
            simp only [hs, List.length_singleton] at hj
            simp only [hs, List.getElem_singleton, EnumeratedNetwork.sign]
            exact ⟨_, rfl⟩
          · simp [ProofBuilder.TransmissionEncodingValidBuffer]
      · simp [ProofBuilder.TransmissionEncodingValidBuffer]
    · simp [ProofBuilder.TransmissionEncodingValidBuffer]
    · split
      · simp [ProofBuilder.TransmissionEncodingValidBuffer]
      · split
        · simp [ProofBuilder.TransmissionEncodingValidBuffer]
        · by_cases hc : ((PreprepareImplementation.decodePay codec emsg).isSome &&
                node.params.dir.verifier (EnumeratedNetwork.verifyKey crypto honest signed)
                  (PreprepareImplementation.leader node)
                  (PreprepareImplementation.ppData crypto.hash codec
                    (PreprepareImplementation.decodePay codec emsg).get!)
                  esigs[0]! ()) = true
          · simp only [hc, ↓reduceIte]
            split <;> simp [ProofBuilder.TransmissionEncodingValidBuffer]
          · simp only [hc, ↓reduceIte, Bool.false_eq_true]
            simp [ProofBuilder.TransmissionEncodingValidBuffer]
  · by_cases hr : ictx.retire () = true
    · simp [ProgramCodec.program, PreprepareImplementation.program,
        PreprepareImplementation.handle, PreprepareImplementation.handleHelper,
        Runtime.Input.atNodes,
      EnumeratedNetwork.procedures, hr]
    rcases evt with _ | _ | ⟨emsg, esigs⟩
    all_goals simp only [ProgramCodec.program,
      PreprepareImplementation.program, PreprepareImplementation.handle,
      Runtime.Input.atNodes, Runtime.Procedures.atNodes_verify,
      Runtime.Procedures.atNodes_transmit, Runtime.Procedures.atNodes_sign,
      Runtime.Procedures.atNodes_hash, EnumeratedNetwork.procedures,
      PreprepareImplementation.handleHelper,
        PreprepareImplementation.handleActive, hr,
      Bool.false_eq_true, ↓reduceIte]
    by_cases hd : (PreprepareImplementation.decodePay codec emsg).isSome = true
    · simp only [hd, Bool.true_and, hverk]
    · simp [hd]
  · refine ⟨?_, rfl⟩
    intro u u' hu
    rcases evt with _ | _ | ⟨emsg, esigs⟩
    all_goals simp
      [PreprepareImplementation.interface, ProgramQuery.Input.atNodes,
      PreprepareImplementation.interfaceHelper,
      PreprepareImplementation.checkSendableMessage,
      PreprepareImplementation.checkSendableMessageHelper,
      PreprepareImplementation.doCheckSendableMessage, EnumeratedNetwork.procedures,
        RuntimeLibrary.futureNone]
    by_cases hc : (node.recv = none ∧ esigs.length = 1) ∧
        (PreprepareImplementation.decodePay codec emsg).isSome = true
    · simp only [hc, ProgramQuery.Cryptography.atNodes, hverk, hu _]
      rfl
    · simp only [hc, ite_false]

def honestNodes (nodes : List (Option PreprepareImplementation.Node)) :
    List Bool :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length => nodes[i].isSome)

theorem honestNodes_spec (nodes : List (Option PreprepareImplementation.Node)) :
    nodes.length = (honestNodes nodes).length := by
  simp [honestNodes, Dafny.Seq.length_gen]

def interpretParams (nodes : List (Option PreprepareImplementation.Node)) :
    AbstractPreprepare.Parameters :=
  let honest := honestNodes nodes
  let id := SeqUtil.find honest

  if id < nodes.length ∧ nodes[id]!.isSome = true then
    let node := nodes[id]!.get!
    { leader0 := node.params.leader0, view := node.params.view }
  else
    { leader0 := 0, view := 0 }

def leaderOf (nodes : List (Option PreprepareImplementation.Node)) : NodeID :=
  let params := interpretParams nodes
  ProtocolDefinitions.leader (leader0 := params.leader0) (size := nodes.length)
    (view := params.view)

def LeaderHonest (nodes : List (Option PreprepareImplementation.Node)) : Prop :=
  leaderOf nodes < nodes.length ∧ nodes[leaderOf nodes]!.isSome = true

def LeaderSends (nodes : List (Option PreprepareImplementation.Node)) : Prop :=
  LeaderHonest nodes ∧ nodes[leaderOf nodes]!.get!.send.isSome = true

def dropCertificate (pay : Option (ViewValue × Option
      ValueCertificate × ViewProof)) : Option (ViewValue × ViewProof) :=
  if pay.isSome then some (pay.get!.1, pay.get!.2.2) else none

noncomputable def interpretSend
    (nodes : List (Option PreprepareImplementation.Node)) :
    Option (ViewValue × ViewProof) :=
  if LeaderHonest nodes then
    dropCertificate nodes[leaderOf nodes]!.get!.send
  else
    none

def eventsCreatedFrom (nodes : List (Option PreprepareImplementation.Node))
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (id : Nat) : Finset Time :=
  (pendingm.filter (fun evt =>
    evt.src = id ∧ evt.dest < nodes.length ∧
        nodes[evt.dest]!.isSome = true)).image
    (fun evt => evt.created)

def times (st : PreprepareNetwork.State) : Finset Time :=
  eventsCreatedFrom st.nodes st.sched.pendingm (leaderOf st.nodes)

def leaderMsg (codec : Codec.Bytes PreprepareImplementation.Message)
    (nodes : List (Option PreprepareImplementation.Node)) : Runtime.Message :=
  codec.enc (.proposal nodes[leaderOf nodes]!.get!.send.get!.2.2)

def leaderSig (nodes : List (Option PreprepareImplementation.Node)) :
    Runtime.Message :=
  nodes[leaderOf nodes]!.get!.sdig

noncomputable def liveEvent
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (st : PreprepareNetwork.State) (id : NodeID) : EnumeratedNetwork.MessageEvent :=
  let msg := leaderMsg codec st.nodes
  { created := Set_.max_ (times st), dest := id, src :=
      leaderOf st.nodes, msg := msg,
    sigs := [leaderSig st.nodes] }

def NodeTransmissionLive (codec : Codec.Bytes PreprepareImplementation.Message)
    (st : PreprepareNetwork.State) (id : NodeID) : Prop :=
  LeaderSends st.nodes ∧
  id < st.nodes.length ∧
  st.nodes[id]!.isSome = true
  →
  liveEvent codec st id ∈ st.sched.pendingm ∨
  st.nodes[id]!.get!.recv.isSome = true

def AllTransmissionsLive (codec : Codec.Bytes PreprepareImplementation.Message)
    (st : PreprepareNetwork.State) : Prop :=
  ∀ id : NodeID, NodeTransmissionLive codec st id

def RetiredOf (codec : Codec.Bytes PreprepareImplementation.Message)
    (st : PreprepareNetwork.State) (id : NodeID)
    (node : PreprepareImplementation.Node) : Prop :=
  ∃ msg : Runtime.Message, EnumeratedNetwork.Envelope.mk id msg ∈ st.sched.signed ∧
    (codec.dec msg).isSome = true ∧
    (node.send.isNone = true ∨ msg ≠ node.sdig)

noncomputable def interpretNode
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (params : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (id : NodeID)
    (node : PreprepareImplementation.Node) : AbstractPreprepare.Node :=
  { recv := dropCertificate node.recv, retired :=
      decide (RetiredOf codec st id node) }

noncomputable def interpretDeadline
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) : Option Time :=
  let anodes := ProofBuilder.interpretNodes interpretNode codec cparams st
  if st.sched.stable = false ∨ AbstractPreprepare.AllDelivered anodes ∨
      ¬ LeaderSends st.nodes ∨ ¬ AllTransmissionsLive codec st ∨
        times st = ∅ then
    none
  else
    some (Set_.max_ (times st) + st.sched.delay)

structure Private where
  nodes : List (Option PreprepareImplementation.Node)
  signed : Finset EnumeratedNetwork.Envelope
  deriving DecidableEq, Inhabited

def interpretPrivate (st : PreprepareNetwork.State) : Private :=
  { nodes := st.nodes, signed := st.sched.signed }

noncomputable def interpretExtra
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (params : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) : AbstractPreprepare.ExtraState Private :=
  { params := interpretParams st.nodes,
    priv := interpretPrivate st,
    send := interpretSend st.nodes,
    deadline := interpretDeadline codec params st }

noncomputable def cNext {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce) :
    PreprepareNetwork.State :=
  EnumeratedNetwork.nextState crypto addr ((PreprepareImplementation.program (Env := Buffer)
      (LazySig := LazySignature)).handle codec) st tr

noncomputable def interpretTransitionHelper {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce) :
    AbstractPreprepare.ExtraTransition Private :=
  let st' := cNext crypto addr codec st tr
  { deadline := interpretDeadline codec cparams st', priv :=
      interpretPrivate st' }

noncomputable def interpretTransition {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce) :
    AbstractPreprepare.ExtraTransition Private :=
  interpretTransitionHelper crypto addr codec cparams st tr

noncomputable def measure_ {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (params : List (Option PreprepareAPI.Parameters))
    (atask : AbstractPreprepare.Task) (st : PreprepareNetwork.State) :
    Nat × PreprepareNetwork.Task :=
  if LeaderSends st.nodes then
    (0, .messageF (liveEvent codec st atask.dest))
  else
    (0, .tickF)

def NodeInvar (codec : Codec.Bytes PreprepareImplementation.Message)
    (st : PreprepareNetwork.State) (node : PreprepareImplementation.Node)
    (id : Nat) : Prop :=
  let params := interpretParams st.nodes
  node.params.leader0 = params.leader0 ∧
  node.params.view = params.view ∧
  node.params.size = st.nodes.length ∧
  node.params.id = id ∧
  (id ≠ leaderOf st.nodes → node.send.isNone = true)

def NodesInvar (codec : Codec.Bytes PreprepareImplementation.Message)
    (st : PreprepareNetwork.State) : Prop :=
  ∀ id : Nat, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
    NodeInvar codec st st.nodes[id]!.get! id

def PendingMessageInvar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (st : PreprepareNetwork.State) : Prop :=
  ∀ mevt, mevt ∈ st.sched.pendingm ∧ mevt.src < st.nodes.length ∧
      st.nodes[mevt.src]!.isSome = true →
    mevt.sigs.length = 1 ∧
    EnumeratedNetwork.Envelope.mk mevt.src (PreprepareImplementation.ppData
      crypto.hash codec (PreprepareImplementation.decodePay codec mevt.msg).get!)
      ∈ st.sched.signed ∧
    (PreprepareImplementation.decodePay codec mevt.msg).isSome = true ∧
    (mevt.created ≤ st.sched.time) ∧
    (mevt.dest < st.nodes.length → st.sched.time ≤ mevt.created +
        st.sched.delay + 1)

def ExistsHonest (st : PreprepareNetwork.State) : Prop :=
  ∃ id : Nat, id < st.nodes.length ∧ st.nodes[id]!.isSome = true

def Invar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (params : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) : Prop :=
  (LeaderSends st.nodes →
    EnumeratedNetwork.Envelope.mk (leaderOf st.nodes) (leaderSig st.nodes) ∈
      st.sched.signed ∧
    leaderSig st.nodes = PreprepareImplementation.ppData crypto.hash codec
      st.nodes[leaderOf st.nodes]!.get!.send.get!.2.2) ∧
  (st.sched.pendingm ≠ ∅ → st.sched.stable = true) ∧
  NodesInvar codec st ∧
  PendingMessageInvar crypto codec st ∧
  ExistsHonest st

abbrev Route (Nonce : Type) :=
  AbstractPreprepare.Route Private PreprepareAPI.Parameters
    PreprepareImplementation.Node PreprepareImplementation.Message Nonce Nat

noncomputable def refinement {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members) : Route Nonce :=
  { pfx0 := 0,
    Less := Orders.Nat_,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := fun _ => interpretTransition crypto addr,
    measure := measure_,
    Invar := Invar crypto }

noncomputable def absState
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) : AbstractPreprepare.State Private :=
  ProofBuilder.interpretStateExtra codec cparams interpretExtra interpretNode st

noncomputable def absTransition {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce) :
    AbstractPreprepare.Transition Private Nonce :=
  { base := NetworkAbstraction.filterTransition st tr,
    abs := interpretTransition crypto addr codec cparams st tr }

def PrivateAcceptHelper {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (unseal_ : PreprepareAPI.UnsealQ) (priv : Private) (id : NodeID)
    (evt : Event) : Prop :=
  let honest := EnumeratedNetwork.honestNodes priv.nodes
  let input : NodeRuntime.QueryInput LazySignature :=
    { sys :=
        { sign := EnumeratedNetwork.sign, verify := EnumeratedNetwork.nodeVerify crypto
           honest priv.signed, hash := crypto.hash },
      evt := evt }
  (match evt with | .message .. => True | _ => False) ∧
  id < priv.nodes.length ∧
  priv.nodes[id]!.isSome = true ∧
  (PreprepareImplementation.checkSendableMessage codec
    priv.nodes[id]!.get! input unseal_ ()).isSome = true

def PrivateAccept {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (unseal_ : PreprepareAPI.UnsealQ) (priv : Private) (id : NodeID)
    (evt : Event) : Prop :=
  PrivateAcceptHelper crypto codec unseal_ priv id evt

def privateDecode {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (msg : Runtime.Message) : Option ViewProof :=
  PreprepareImplementation.decodePay codec msg

def privateCall {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes PreprepareImplementation.Message) :
    AbstractPreprepare.PrivateCall Private :=
  { Accept := PrivateAccept crypto codec,
    decode := privateDecode crypto codec }

noncomputable def aNext {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce) :
    AbstractPreprepare.State Private :=
  let vx := AbstractPreprepare.spec (Private := Private)
    (Message := PreprepareImplementation.Message) (Nonce := Nonce)
  ProofBuilder.next vx.Tickp (vx.extra' crypto codec (privateCall crypto))
    (vx.node' crypto codec (privateCall crypto)) (absState codec cparams st)
    (absTransition crypto addr codec cparams st tr)

noncomputable def stepInput {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce) :
    PreprepareImplementation.Input Buffer LazySignature :=
  match tr with
  | .local_ dest ctx _ =>
    let time := if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0
    Runtime.Input.atNodes st.nodes[dest]!.get!.params.dir
      { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed time,
        env := ∅, ctx := ctx, evt := EnumeratedNetwork.transitionEvent crypto tr }
  | .global _ =>
    { sys := EnumeratedNetwork.nodeProcedures crypto default
        (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed 0,
      env := ∅, ctx := ProofBuilder.Sig.ctx0 (AbstractPreprepare.sig
        (Codec.Bytes PreprepareImplementation.Message →
          AbstractPreprepare.PrivateCall Private) Private
        PreprepareImplementation.Message),
        evt := EnumeratedNetwork.transitionEvent crypto tr }

def HonestStep {Nonce : Type} (st : PreprepareNetwork.State)
    (tr : PreprepareNetwork.Transition Nonce) : Prop :=
  match tr with
  | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
  | .global _ => False

def Proposing {Nonce : Type} (st : PreprepareNetwork.State)
    (tr : PreprepareNetwork.Transition Nonce) : Prop :=
  HonestStep st tr ∧
  match tr with
  | .local_ dest ctx l =>
    ¬ ctx.retire () = true ∧
    (match l with | .interrupt => True | _ => False) ∧
    dest = leaderOf st.nodes ∧
    st.nodes[dest]!.get!.send.isNone = true ∧
    (match ctx.interrupt () with | .send .. => True | _ => False)
  | .global _ => False

def RetireStep {Nonce : Type} (st : PreprepareNetwork.State)
    (tr : PreprepareNetwork.Transition Nonce) : Prop :=
  HonestStep st tr ∧
  EnumeratedNetwork.TransitionOk st tr ∧
  match tr with
  | .local_ _ ctx _ => ctx.retire () = true
  | .global _ => False

theorem privateAccept_equivalence {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes PreprepareImplementation.Message) :
    AbstractPreprepare.AcceptEquivalence (PrivateAccept crypto codec) := by
  intro unseal_ unseal' priv id evt heq
  simp only [PrivateAccept, PrivateAcceptHelper,
    PreprepareImplementation.checkSendableMessage,
    PreprepareImplementation.checkSendableMessageHelper,
    PreprepareImplementation.doCheckSendableMessage]
  rcases evt with _ | _ | ⟨emsg, esigs⟩ <;> simp only
  split <;> simp [heq _]

theorem max_mem_le (xs : Finset Nat) (h : xs ≠ ∅) :
    Set_.max_ xs ∈ xs ∧ ∀ y, y ∈ xs → y ≤ Set_.max_ xs := by
  have hc : xs.card ≠ 0 := by intro hc; exact h (Finset.card_eq_zero.mp hc)
  have hM := Set_.max_spec xs
  simp only [hc, ↓reduceIte, Set_.boundedMore, decide_eq_true_eq] at hM
  exact ⟨hM.1, fun y hy => hM.2 y hy⟩

theorem max_subset (xs ys : Finset Nat) (h : ys ⊆ xs ∧ ys ≠ ∅) :
    Set_.max_ ys ≤ Set_.max_ xs := by
  have hy := max_mem_le ys h.2
  have hx := max_mem_le xs (fun he => h.2 (Finset.subset_empty.mp (he ▸ h.1)))
  exact hx.2 _ (h.1 hy.1)

theorem max_kept (xs ys : Finset Nat) (h : ys ⊆ xs ∧ Set_.max_ xs ∈ ys) :
    Set_.max_ ys = Set_.max_ xs := by
  have hne : ys ≠ ∅ := fun he => by rw [he] at h; simp at h
  have hy := max_mem_le ys hne
  have hx := max_mem_le xs (fun he => hne (Finset.subset_empty.mp (he ▸ h.1)))
  have := hx.2 _ (h.1 hy.1)
  have := hy.2 _ h.2
  omega

theorem max_add_ (xs : Finset Nat) (t : Nat) (h : ∀ x, x ∈ xs → x ≤ t) :
    Set_.max_ (xs ∪ {t}) = t := by
  have hne : xs ∪ {t} ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨t, by simp⟩
  have hm := max_mem_le (xs ∪ {t}) hne
  have h1 := hm.2 t (by simp)
  rcases Finset.mem_union.mp hm.1 with h2 | h2
  · have := h _ h2; omega
  · simpa using h2

def consumed {Context Nonce : Type} (tr : EnumeratedNetwork.Transition Context Nonce) :
    EnumeratedNetwork.MessageEvent :=
  match tr with
  | .local_ dest _ (.message created src msg presigs) =>
    { created := created,
      dest := dest,
      src := src,
      msg := msg,
      sigs := EnumeratedNetwork.presigsMessages presigs }
  | _ => default

theorem schedTransmit_empty {Nonce : Type}
    (crypto : EnumeratedNetwork.Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members} (sched : EnumeratedNetwork.Schedule) (src : Nat) :
    EnumeratedNetwork.schedTransmit crypto addr sched ∅ src = sched := by
  unfold EnumeratedNetwork.schedTransmit EnumeratedNetwork.sealMessages EnumeratedNetwork.transmitMessages
  split <;> simp

theorem schedHandle_facts {Context Nonce : Type} (sched : EnumeratedNetwork.Schedule)
    (tr : EnumeratedNetwork.Transition Context Nonce) :
    let sched' := EnumeratedNetwork.schedHandle sched tr
    sched'.signed = sched.signed ∧
    sched'.stable = sched.stable ∧
    sched'.time = sched.time ∧
    sched'.delay = sched.delay ∧
    sched'.pendingm ⊆ sched.pendingm ∧
    ((match tr with | .local_ _ _ (.message ..) => True | _ => False) →
      sched'.pendingm = sched.pendingm \ {consumed tr}) ∧
    (¬ (match tr with | .local_ _ _ (.message ..) => True | _ => False) →
      sched'.pendingm = sched.pendingm) := by
  rcases tr with g | ⟨dest, ctx, _ | time | ⟨created, src, msg, presigs⟩⟩
  · simp [EnumeratedNetwork.schedHandle]
  · simp [EnumeratedNetwork.schedHandle]
  · simp only [EnumeratedNetwork.schedHandle]
    split
    · split <;> simp
    · simp
  · simp [EnumeratedNetwork.schedHandle, consumed]

abbrev PNode := PreprepareImplementation.Node

theorem lt_of_getElem!_some {α : Type} {l : List (Option α)} {i : Nat} {a : α}
    (h : l[i]! = some a) : i < l.length := by
  by_contra hc; rw [getElem!_neg _ i hc] at h; cases h

theorem dec_enc {codec : Codec.Bytes PreprepareImplementation.Message}
    (h : Codec.Invertible codec) (x : PreprepareImplementation.Message) :
    codec.dec (codec.enc x) = some x := by
  have := h x
  simpa [Codec.invertibleFor] using this

theorem cNext_local {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (st : PreprepareNetwork.State) (dest : Nat) (ctx : PreprepareAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    cNext crypto addr codec st (.local_ dest ctx l) =
      if EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : PreprepareNetwork.Transition Nonce) then
        { sched := EnumeratedNetwork.schedTransmit crypto
            addr (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l))
            (PreprepareImplementation.handleHelper codec st.nodes[dest]!.get!
              (stepInput crypto st (.local_ dest ctx l))).2 dest,
          nodes :=
            st.nodes.set dest (some (PreprepareImplementation.handleHelper codec
            st.nodes[dest]!.get!
              (stepInput crypto st (.local_ dest ctx l))).1) }
      else
        { st with sched := EnumeratedNetwork.schedHandle st.sched
                   (.local_ dest ctx l) } := by
  unfold cNext EnumeratedNetwork.nextState
  by_cases hok : EnumeratedNetwork.TransitionOk st
      (EnumeratedNetwork.Transition.local_ dest ctx l :
          PreprepareNetwork.Transition Nonce)
  · rw [dite_eq_right (not_not.mpr hok), ite_eq_left hok]
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hok.2.1
    simp only [hn, Option.get_some, Option.get!_some, stepInput,
        Runtime.Input.atNodes]
    rfl
  · rw [dite_eq_left hok, ite_eq_right hok]
    rcases l with _ | _ | _
    · simp [EnumeratedNetwork.schedHandle]
    · rfl
    · rfl

theorem cNext_global {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (st : PreprepareNetwork.State) (g : EnumeratedNetwork.GlobalTransition) :
    cNext (Nonce := Nonce) crypto addr codec st (.global g) =
      match g with
      | .stabilize => { st with sched := { st.sched with stable := true } }
      | .tick =>
        if EnumeratedNetwork.TickOk st.sched st.nodes.length then
          { st with sched := { st.sched with time := st.sched.time + 1 } }
        else st
      | .noop => st := by
  unfold cNext
  rcases g with _ | _ | _
  · simp [EnumeratedNetwork.nextState, EnumeratedNetwork.TransitionOk]
  · by_cases h : EnumeratedNetwork.TickOk st.sched st.nodes.length
    · simp [EnumeratedNetwork.nextState, EnumeratedNetwork.TransitionOk, h]
    · simp [EnumeratedNetwork.nextState, EnumeratedNetwork.TransitionOk, h]
  · simp [EnumeratedNetwork.nextState, EnumeratedNetwork.TransitionOk]

theorem handle_params {Env LazySig : Type}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (n : PNode) (rt : PreprepareImplementation.Input Env LazySig) :
    (PreprepareImplementation.handleHelper codec n rt).1.params = n.params := by
  simp only [PreprepareImplementation.handleHelper,
      PreprepareImplementation.handleActive]
  split
  · rfl
  · split
    · split
      · split
        · rfl
        · split <;> rfl
      · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · split <;> rfl
          · rfl
    · rfl

theorem schedTransmit_signed {Nonce : Type}
    (crypto : EnumeratedNetwork.Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members} (sched : EnumeratedNetwork.Schedule)
    (B : Finset EnumeratedNetwork.Transmission) (src : Nat) :
    (EnumeratedNetwork.schedTransmit crypto addr sched B src).signed =
      sched.signed ∪ EnumeratedNetwork.sealMessages B src := by
  unfold EnumeratedNetwork.schedTransmit; split <;> rfl

theorem schedTransmit_pendingm {Nonce : Type}
    (crypto : EnumeratedNetwork.Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members} (sched : EnumeratedNetwork.Schedule)
    (B : Finset EnumeratedNetwork.Transmission)
    (src : Nat) : (EnumeratedNetwork.schedTransmit crypto addr sched B src).pendingm =
      sched.pendingm ∪
        (if sched.stable then EnumeratedNetwork.transmitMessages crypto addr B src
                               sched.time else ∅) := by
  unfold EnumeratedNetwork.schedTransmit; split <;> simp_all

theorem mem_sealMessages_src {B : Finset EnumeratedNetwork.Transmission} {src : Nat}
    {e : EnumeratedNetwork.Envelope} (h : e ∈ EnumeratedNetwork.sealMessages B src) :
      e.src = src := by
  simp only [EnumeratedNetwork.sealMessages, Finset.mem_biUnion, Dafny.Set.mem_ofFn] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  rfl

theorem honestNodes_getElem! {T : Type} (nodes : List (Option T)) (i : Nat) :
    (EnumeratedNetwork.honestNodes nodes)[i]! = (nodes[i]!).isSome := by
  rw [ProofBuilder.network_honestNodes_eq_map]
  by_cases hi : i < nodes.length
  · rw [getElem!_pos _ i (by simpa using hi), getElem!_pos _ i hi]; simp
  · rw [getElem!_neg _ i (by simpa using hi), getElem!_neg _ i hi]; rfl

theorem honestNodes_eq_map (nodes : List (Option PNode)) :
    honestNodes nodes = nodes.map Option.isSome := by
  apply List.ext_getElem <;> simp [honestNodes]

def SameShape (a b : List (Option PNode)) : Prop :=
  b.length = a.length ∧
  (∀ i, i < a.length → b[i]!.isSome = a[i]!.isSome) ∧
  (∀ i, i < a.length ∧ a[i]!.isSome = true → b[i]!.get!.params =
      a[i]!.get!.params)

theorem sameShape_map_isSome {a b : List (Option PNode)} (h : SameShape a b) :
    b.map Option.isSome = a.map Option.isSome := by
  apply List.ext_getElem
  · simp [h.1]
  · intro i h1 h2
    simp only [List.length_map] at h1 h2
    have := h.2.1 i h2
    rw [getElem!_pos a i h2, getElem!_pos b i h1] at this
    simpa using this

theorem sameShape_facts {a b : List (Option PNode)} (h : SameShape a b) :
    honestNodes b = honestNodes a ∧
    EnumeratedNetwork.honestNodes b = EnumeratedNetwork.honestNodes a ∧
    interpretParams b = interpretParams a ∧ leaderOf b = leaderOf a := by
  have hm := sameShape_map_isSome h
  have hh : honestNodes b = honestNodes a := by
    rw [honestNodes_eq_map, honestNodes_eq_map, hm]
  have hp : interpretParams b = interpretParams a := by
    simp only [interpretParams, hh, h.1]
    by_cases hc : SeqUtil.find (honestNodes a) < a.length ∧
        a[SeqUtil.find (honestNodes a)]!.isSome = true
    · have hc' : SeqUtil.find (honestNodes a) < a.length ∧
          b[SeqUtil.find (honestNodes a)]!.isSome = true :=
            ⟨hc.1, by rw [h.2.1 _ hc.1]; exact hc.2⟩
      rw [ite_eq_left hc, ite_eq_left hc', h.2.2 _ hc]
    · have hc' : ¬ (SeqUtil.find (honestNodes a) < a.length ∧
          b[SeqUtil.find (honestNodes a)]!.isSome = true) := by
        rintro ⟨h1, h2⟩; exact hc ⟨h1, by rw [← h.2.1 _ h1]; exact h2⟩
      rw [ite_eq_right hc, ite_eq_right hc']
  refine ⟨hh, ?_, hp, ?_⟩
  · rw [ProofBuilder.network_honestNodes_eq_map,
      ProofBuilder.network_honestNodes_eq_map, hm]
  · simp only [leaderOf, hp, h.1]

theorem sameShape_refl (a : List (Option PNode)) : SameShape a a :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem step_frame_base {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce) :
    let st' := cNext crypto addr codec st tr
    SameShape st.nodes st'.nodes ∧
    (∀ i, i < st.nodes.length ∧
        ¬ (match tr with | .local_ dest _ _ => dest = i | .global _ => False) →
      st'.nodes[i]! = st.nodes[i]!) ∧
    st'.sched.delay = st.sched.delay ∧
    (match tr with
      | .local_ .. => st'.sched.stable = st.sched.stable ∧
          st'.sched.time = st.sched.time
      | .global _ => True) ∧
    st.sched.signed ⊆ st'.sched.signed ∧
    (∀ e, e ∈ st'.sched.signed ∧ e ∉ st.sched.signed → HonestStep st tr ∧
        (match tr with | .local_ dest _ _ => e.src =
                        dest | .global _ => False)) := by
  dsimp only
  rcases tr with g | ⟨dest, ctx, l⟩
  · rw [cNext_global]
    rcases g with _ | _ | _
    · simp [sameShape_refl]
    · by_cases ht : EnumeratedNetwork.TickOk st.sched st.nodes.length
      · simp [ht, sameShape_refl]
      · simp [ht, sameShape_refl]
    · simp [sameShape_refl]
  · rw [cNext_local]
    have hH := schedHandle_facts st.sched
      (EnumeratedNetwork.Transition.local_ dest ctx l :
          PreprepareNetwork.Transition Nonce)
    simp only at hH
    obtain ⟨hH1, hH2, hH3, hH4, -⟩ := hH
    by_cases hok : EnumeratedNetwork.TransitionOk st
        (EnumeratedNetwork.Transition.local_ dest ctx l :
            PreprepareNetwork.Transition Nonce)
    · rw [ite_eq_left hok]
      obtain ⟨hd, hs, -⟩ := hok
      have hT := ProofBuilder.schedTransmit_fields crypto
        addr (EnumeratedNetwork.schedHandle st.sched
          (EnumeratedNetwork.Transition.local_ dest ctx l :
              PreprepareNetwork.Transition Nonce))
        (PreprepareImplementation.handleHelper codec st.nodes[dest]!.get!
          (stepInput crypto st (.local_ dest ctx l))).2 dest
      simp only [schedTransmit_signed, hH1] at hT ⊢
      refine ⟨⟨by simp, fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_, by rw
                                                                             [hT.2.1, hH4],
        ⟨by rw [hT.1, hH2], by rw [hT.2.2, hH3]⟩, Finset.subset_union_left, fun
                                                                             e
                                                                             he
                                                                             =>
                                                                             ?_⟩
      · rw [List.getElem!_set_option]
        split
        · rename_i h; obtain ⟨rfl, -⟩ := h; simpa using hs.symm
        · rfl
      · rw [List.getElem!_set_option]
        split
        · rename_i h; obtain ⟨rfl, -⟩ := h; simp [handle_params]
        · rfl
      · rw [List.getElem!_set_option]
        rw [ite_eq_right (fun h => hi.2 h.1)]
      · obtain ⟨he1, he2⟩ := he
        rcases Finset.mem_union.mp he1 with h | h
        · exact absurd h he2
        · exact ⟨⟨hd, hs⟩, mem_sealMessages_src h⟩
    · rw [ite_eq_right hok]
      refine ⟨sameShape_refl _, fun _ _ => rfl, hH4,
          ⟨hH2, hH3⟩, by simp [hH1], fun e he => ?_⟩
      simp only [hH1] at he
      exact absurd he.1 he.2

theorem step_frame {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce) :
    let st' := cNext crypto addr codec st tr
    st'.nodes.length = st.nodes.length ∧
    (∀ i, i < st.nodes.length → st'.nodes[i]!.isSome = st.nodes[i]!.isSome) ∧
    (∀ i, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      st'.nodes[i]!.get!.params = st.nodes[i]!.get!.params) ∧
    (∀ i, i < st.nodes.length ∧
        ¬ (match tr with | .local_ dest _ _ => dest = i | .global _ => False) →
      st'.nodes[i]! = st.nodes[i]!) ∧
    honestNodes st'.nodes = honestNodes st.nodes ∧
    EnumeratedNetwork.honestNodes st'.nodes = EnumeratedNetwork.honestNodes st.nodes ∧
    interpretParams st'.nodes = interpretParams st.nodes ∧
    leaderOf st'.nodes = leaderOf st.nodes ∧
    st'.sched.delay = st.sched.delay ∧
    (match tr with
      | .local_ .. => st'.sched.stable = st.sched.stable ∧
          st'.sched.time = st.sched.time
      | .global _ => True) ∧
    st.sched.signed ⊆ st'.sched.signed ∧
    (∀ e, e ∈ st'.sched.signed ∧ e ∉ st.sched.signed → HonestStep st tr ∧
        (match tr with | .local_ dest _ _ => e.src =
                        dest | .global _ => False)) := by
  obtain ⟨hs, ho, hd, hl, hsub, hnew⟩ := step_frame_base crypto (addr := addr) codec st tr
  obtain ⟨f1, f2, f3, f4⟩ := sameShape_facts hs
  exact ⟨hs.1, hs.2.1, fun i hi => hs.2.2 i hi, ho, f1, f2, f3, f4, hd,
      hl, hsub, hnew⟩

theorem retiredOf_frame {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce)
    (id : NodeID) (node : PreprepareImplementation.Node)
    (h : ¬ (match tr with | .local_ dest _ _ => dest = id | .global _ => False))
      :
    RetiredOf codec (cNext crypto addr codec st tr) id node ↔
      RetiredOf codec st id node := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hsub, hnew⟩ :=
      step_frame crypto (addr := addr) codec st tr
  constructor
  · rintro ⟨msg, hm, hrest⟩
    refine ⟨msg, ?_, hrest⟩
    by_contra hc
    have := (hnew _ ⟨hm, hc⟩).2
    rcases tr with g | ⟨dest, ctx, l⟩
    · exact this
    · exact h this.symm
  · rintro ⟨msg, hm, hrest⟩
    exact ⟨msg, hsub hm, hrest⟩

def Accepts {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (st : PreprepareNetwork.State)
    (tr : PreprepareNetwork.Transition Nonce) : Prop :=
  match tr with
  | .local_ dest ctx l =>
    let node := st.nodes[dest]!.get!
    let evt := EnumeratedNetwork.transitionEvent crypto tr
    (match l with | .message .. => True | _ => False) ∧
    node.recv.isNone = true ∧
    (match evt with
      | .message emsg esigs =>
        esigs.length = 1 ∧
        (PreprepareImplementation.decodePay codec emsg).isSome = true ∧
        EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
          (leaderOf st.nodes) (PreprepareImplementation.ppData crypto.hash codec
            (PreprepareImplementation.decodePay codec emsg).get!) esigs[0]! () = true ∧
        (ctx.unseal_ (PreprepareImplementation.decodePay codec emsg).get! ()).isSome = true
      | _ => False)
  | .global _ => False

noncomputable def accepted {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce) :
    ViewValue × Option ValueCertificate × ViewProof :=
  match tr with
  | .local_ _ ctx _ =>
    match EnumeratedNetwork.transitionEvent crypto tr with
    | .message emsg _ =>
      let pay := (PreprepareImplementation.decodePay codec emsg).get!
      let res := (ctx.unseal_ pay ()).get!
      (res.1, res.2, pay)
    | _ => default
  | .global _ => default

open PreprepareImplementation in
theorem handle_retire {Env LazySig : Type}
    (codec : Codec.Bytes Message) (n : Node)
    (rt : Input Env LazySig) (h : rt.ctx.retire () = true) :
    handleHelper codec n rt = (init n.params, rt.env) := by
  simp [handleHelper, h]

open PreprepareImplementation in
theorem handle_active {Env LazySig : Type}
    (codec : Codec.Bytes Message) (n : Node)
    (rt : Input Env LazySig) (h : ¬ rt.ctx.retire () = true) :
    handleHelper codec n rt = handleActive codec n rt := by
  simp [handleHelper, h]

open PreprepareImplementation in
theorem handle_interrupt {Env LazySig : Type}
    (codec : Codec.Bytes Message) (n : Node)
    (rt : Input Env LazySig) (he : rt.evt = .interrupt) :
    handleActive codec n rt =
      if leader n = n.params.id ∧ n.send = none then
        match rt.ctx.interrupt () with
        | .send val pay ocert =>
          ({ n with send := some (val, ocert, pay), sdig := ppData rt.sys.hash codec pay },
            RuntimeLibrary.transmitAll rt.sys.transmit rt.env
              (codec.enc (.proposal pay))
              [rt.sys.sign (ppData rt.sys.hash codec pay)] n.params.size)
        | .noop => (n, rt.env)
      else (n, rt.env) := by
  simp only [handleActive, he]
  by_cases h1 : leader n = n.params.id
  · cases hs : n.send
    · simp only [h1, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte, and_self]
      cases rt.ctx.interrupt () <;> simp only
    · simp [h1]
  · simp [h1]

open PreprepareImplementation in
theorem handle_message {Env LazySig : Type}
    (codec : Codec.Bytes Message) (n : Node)
    (rt : Input Env LazySig) (emsg : Runtime.Message) (esigs : List Signature)
    (he : rt.evt = .message emsg esigs) : handleActive codec n rt =
      if n.recv = none ∧ esigs.length = 1 ∧ (decodePay codec emsg).isSome = true ∧
          rt.sys.verify (leader n) (ppData rt.sys.hash codec (decodePay codec emsg).get!)
            esigs[0]! () = true ∧
          (rt.ctx.unseal_ (decodePay codec emsg).get! ()).isSome = true then
        ({ n with recv :=
                   some ((rt.ctx.unseal_ (decodePay codec emsg).get! ()).get!.1,
            (rt.ctx.unseal_ (decodePay codec emsg).get! ()).get!.2,
                   (decodePay codec emsg).get!) },
          rt.env)
      else (n, rt.env) := by
  simp only [handleActive, he]
  cases hr : n.recv
  · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hl : esigs.length = 1
    · simp only [hl, ne_eq, not_true_eq_false, ↓reduceIte, true_and]
      by_cases hc : ((decodePay codec emsg).isSome && rt.sys.verify (leader n)
          (ppData rt.sys.hash codec (decodePay codec emsg).get!)
          esigs[0]! ()) = true
      · rw [ite_eq_left hc]
        simp only [Bool.and_eq_true] at hc
        cases hu : rt.ctx.unseal_ (decodePay codec emsg).get! ()
        · rw [ite_eq_right (by simp)]
        · rw [ite_eq_left ⟨hc.1, hc.2, by simp⟩]
          simp
      · rw [ite_eq_right hc]
        simp only [Bool.and_eq_true] at hc
        rw [ite_eq_right (by tauto)]
    · simp [hl]
  · simp

open PreprepareImplementation in
theorem handle_timeout {Env LazySig : Type}
    (codec : Codec.Bytes Message) (n : Node)
    (rt : Input Env LazySig) (time : Time)
    (he : rt.evt = .timeout time) : handleActive codec n rt = (n, rt.env) := by
  simp only [handleActive, he]

open PreprepareImplementation in
theorem handle_quiet {Env LazySig : Type}
    (codec : Codec.Bytes Message) (n : Node) (rt : Input Env LazySig)
    (h : ¬ (¬ rt.ctx.retire () = true ∧ rt.evt = .interrupt ∧
      leader n = n.params.id ∧ n.send = none ∧
        (match rt.ctx.interrupt () with | .send .. => True | _ => False))) :
    (handleHelper codec n rt).2 = rt.env ∧
    (¬ rt.ctx.retire () = true →
        (handleHelper codec n rt).1.send = n.send) := by
  by_cases hr : rt.ctx.retire () = true
  · rw [handle_retire codec n rt hr]
    exact ⟨rfl, fun h' => absurd hr h'⟩
  · rw [handle_active codec n rt hr]
    cases he : rt.evt with
    | interrupt =>
      rw [handle_interrupt codec n rt he]
      split
      next hc =>
        cases hi : rt.ctx.interrupt () with
        | send val pay ocert =>
          exact absurd ⟨hr, he, hc.1, hc.2, by rw [hi]; trivial⟩ h
        | noop => simp
      · simp
    | timeout time => rw [handle_timeout codec n rt time he]; simp
    | message emsg esigs =>
      rw [handle_message codec n rt emsg esigs he]
      split <;> simp

theorem nodeInvar_of {Nonce : Type} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes PreprepareImplementation.Message}
    {cparams : List (Option PreprepareAPI.Parameters)}
    {st : PreprepareNetwork.State}
    (h : Invar crypto codec cparams st) {i : Nat} (hi : i < st.nodes.length)
    (hs : st.nodes[i]!.isSome = true) :
    NodeInvar codec st st.nodes[i]!.get! i :=
  h.2.2.1 i ⟨hi, hs⟩

theorem leader_of_nodeInvar
    {codec : Codec.Bytes PreprepareImplementation.Message}
    {st : PreprepareNetwork.State} {n : PNode} {i : Nat}
    (h : NodeInvar codec st n i) :
    PreprepareImplementation.leader n = leaderOf st.nodes := by
  obtain ⟨h1, h2, h3, -⟩ := h
  simp [PreprepareImplementation.leader, leaderOf, h1, h2, h3]

abbrev NodesAtDir {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (st : PreprepareNetwork.State) : Prop :=
  EnumeratedNetwork.NodesAtDirectory (fun n : PNode => n.params.dir) crypto addr st

theorem stepInput_local {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (st : PreprepareNetwork.State) (dest : Nat) (ctx : PreprepareAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hD : NodesAtDir crypto addr st)
    (hd : dest < st.nodes.length) (hs : st.nodes[dest]!.isSome = true) :
    stepInput crypto st (.local_ dest ctx l) =
      { sys := EnumeratedNetwork.nodeProcedures crypto st.nodes[dest]!.get!.params.dir
          (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
          (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
        env := ∅, ctx := ctx,
        evt := EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) } := by
  simp only [stepInput, Runtime.Input.atNodes]
  rw [hD.procedures_get! hd hs]

theorem stepInput_ctx {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : PreprepareNetwork.State) (dest : Nat) (ctx : PreprepareAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    (stepInput crypto st (.local_ dest ctx l)).ctx = ctx ∧
    (stepInput crypto st (.local_ dest ctx l)).env = ∅ ∧
    (stepInput crypto st (.local_ dest ctx l)).evt =
      EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) := ⟨rfl, rfl, rfl⟩

theorem propose_cond_iff {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (dest : Nat) (ctx : PreprepareAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h1 : Invar crypto codec cparams st) (hd : dest < st.nodes.length)
    (hs : st.nodes[dest]!.isSome = true) :
    (¬ (stepInput crypto st (.local_ dest ctx l)).ctx.retire () = true ∧
      (stepInput crypto st (.local_ dest ctx l)).evt = .interrupt ∧
      PreprepareImplementation.leader st.nodes[dest]!.get! =
        st.nodes[dest]!.get!.params.id ∧ st.nodes[dest]!.get!.send = none ∧
      (match (stepInput crypto st (.local_ dest ctx l)).ctx.interrupt () with
        | .send .. => True | _ => False)) ↔
    Proposing st (.local_ dest ctx l) := by
  have hni := nodeInvar_of h1 hd hs
  have hL := leader_of_nodeInvar hni
  obtain ⟨-, -, -, hid, -⟩ := hni
  simp only [stepInput_ctx, Proposing, HonestStep, hL, hid]
  have he :
      EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ dest ctx l) =
      Runtime.Event.interrupt ↔
        (match l with | .interrupt => True | _ => False) := by
    rcases l with _ | _ | _ <;> simp [EnumeratedNetwork.transitionEvent]
  rw [he]
  constructor
  · rintro ⟨a, b, c, d, e⟩
    exact ⟨⟨hd, hs⟩, a, b, c.symm, Option.isNone_iff_eq_none.mpr d, e⟩
  · rintro ⟨-, a, b, c, d, e⟩
    exact ⟨a, b, c.symm, Option.isNone_iff_eq_none.mp d, e⟩

theorem local_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce)
    (h1 : Invar crypto codec cparams st) (hD : NodesAtDir crypto addr st)
    (h2 : HonestStep st tr) :
    let st' := cNext crypto addr codec st tr
    match tr with
    | .local_ dest ctx _ =>
      let node := st.nodes[dest]!.get!
      let node' := st'.nodes[dest]!.get!
      NodeInvar codec st node dest ∧
      PreprepareImplementation.leader node = leaderOf st.nodes ∧
      (¬ EnumeratedNetwork.TransitionOk st tr → st' = st) ∧
      (EnumeratedNetwork.TransitionOk st tr ∧ ¬ Proposing st tr →
        st'.sched = EnumeratedNetwork.schedHandle st.sched tr ∧
        st'.nodes = st.nodes.set dest (some node')) ∧
      (RetireStep st tr → node' = PreprepareImplementation.init node.params) ∧
      (EnumeratedNetwork.TransitionOk st tr ∧ ¬ ctx.retire () = true ∧ ¬ Proposing st tr →
        node' = if Accepts crypto codec st tr then
          { node with recv := some (accepted crypto codec st tr) } else node)
    | .global _ => True := by
  dsimp only
  rcases tr with g | ⟨dest, ctx, l⟩
  · trivial
  obtain ⟨hd, hs⟩ := h2
  have hni := nodeInvar_of h1 hd hs
  have hL := leader_of_nodeInvar hni
  have hdest : ∀ x : Option PNode, (st.nodes.set dest x)[dest]! = x := by
    intro x; rw [List.getElem!_set_option, ite_eq_left ⟨rfl, hd⟩]
  refine ⟨hni, hL, ?_, ?_, ?_, ?_⟩
  · intro hok
    rw [cNext_local, ite_eq_right hok]
    rcases l with _ | time | _
    · exact absurd ⟨hd, hs, trivial⟩ hok
    · have ht : ¬ time ≤ st.sched.time := fun ht => hok ⟨hd, hs, ht⟩
      simp [EnumeratedNetwork.schedHandle, ht]
    · exact absurd ⟨hd, hs, trivial⟩ hok
  · rintro ⟨hok, hnp⟩
    rw [cNext_local, ite_eq_left hok]
    have hq := handle_quiet codec st.nodes[dest]!.get!
      (stepInput crypto st (.local_ dest ctx l))
      (fun hc => hnp
          ((propose_cond_iff crypto codec cparams st dest ctx l h1 hd hs).mp
          hc))
    simp only [hq.1, (stepInput_ctx crypto st dest ctx l).2.1,
      schedTransmit_empty, hdest, Option.get!_some]
    exact ⟨trivial, trivial⟩
  · rintro ⟨-, hok, hr⟩
    rw [cNext_local, ite_eq_left hok]
    simp only [hdest, Option.get!_some]
    rw [handle_retire _ _ _ hr]
  · rintro ⟨hok, hr, hnp⟩
    rw [cNext_local, ite_eq_left hok]
    simp only [hdest, Option.get!_some]
    rw [handle_active _ _ _ hr]
    have hpc := fun hc =>
        hnp
        ((propose_cond_iff crypto codec cparams st dest ctx l h1 hd hs).mp hc)
    rcases l with _ | time | ⟨created, src, msg, presigs⟩
    · have hA : ¬ Accepts crypto codec st
          (.local_ dest ctx .interrupt) := by simp [Accepts]
      rw [ite_eq_right hA, handle_interrupt _ _ _ rfl]
      split
      next hc =>
        cases hi : ctx.interrupt () with
        | send val pay ocert =>
          exact absurd ⟨hr, rfl, hc.1,
              hc.2, by simp only [stepInput, Runtime.Input.atNodes, hi]⟩ hpc
        | noop => simp only [stepInput, Runtime.Input.atNodes, hi]
      · rfl
    · have hA :
          ¬ Accepts crypto codec st (.local_ dest ctx (.timeout time)) := by
        simp [Accepts]
      rw [ite_eq_right hA, handle_timeout _ _ _ time rfl]
    · rw [handle_message _ _ _ msg (EnumeratedNetwork.signMessages crypto presigs src)
          rfl]
      rw [stepInput_local crypto (addr := addr) st dest ctx _ hD hd hs]
      simp only [Accepts, accepted, EnumeratedNetwork.transitionEvent,
        EnumeratedNetwork.nodeProcedures, hL, true_and, Option.isNone_iff_eq_none]
      split <;> rfl

theorem propose_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce)
    (h1 : Invar crypto codec cparams st) (hD : NodesAtDir crypto addr st)
    (h2 : Proposing st tr) :
    let st' := cNext crypto addr codec st tr
    match tr with
    | .local_ dest ctx _ =>
      let node := st.nodes[dest]!.get!
      match ctx.interrupt () with
      | .send val pay ocert =>
        let emsg := codec.enc (.proposal pay)
        let sdig := PreprepareImplementation.ppData crypto.hash codec pay
        st'.nodes = st.nodes.set dest
            (some { node with send := some (val, ocert, pay), sdig := sdig }) ∧
        st'.sched.signed = st.sched.signed ∪ {EnumeratedNetwork.Envelope.mk dest sdig} ∧
        st'.sched.pendingm = st.sched.pendingm ∪
          (if st.sched.stable then
            Dafny.Set.ofFn st.nodes.length (fun id =>
              ({ created := st.sched.time, dest := id, src := dest, msg := emsg,
                 sigs := [sdig] } : EnumeratedNetwork.MessageEvent))
          else ∅) ∧
        st'.sched.stable = st.sched.stable ∧
        st'.sched.time = st.sched.time ∧
        st'.sched.delay = st.sched.delay
      | .noop => True
    | .global _ => True := by
  dsimp only
  rcases tr with g | ⟨dest, ctx, l⟩
  · trivial
  obtain ⟨⟨hd, hs⟩, hr, hl, hdl, hsn, hi⟩ := h2
  rcases l with _ | _ | _
  · dsimp only
    cases hint : ctx.interrupt () with
    | noop => trivial
    | send val pay ocert =>
      have hni := nodeInvar_of h1 hd hs
      have hL := leader_of_nodeInvar hni
      obtain ⟨-, -, hsize, hid, -⟩ := hni
      have hok : EnumeratedNetwork.TransitionOk st
          (EnumeratedNetwork.Transition.local_ dest ctx .interrupt :
              PreprepareNetwork.Transition Nonce) :=
        ⟨hd, hs, trivial⟩
      rw [cNext_local, ite_eq_left hok, handle_active _ _ _ hr,
        handle_interrupt _ _ _ rfl,
        ite_eq_left ⟨by rw [hL, hid, hdl], Option.isNone_iff_eq_none.mp hsn⟩]
      rw [stepInput_local crypto (addr := addr) st dest ctx _ hD hd hs]
      have hlen : st.nodes.length ≤ st.nodes[dest]!.get!.params.dir.size :=
        hsize.symm.le
      have hdir : st.nodes[dest]!.get!.params.dir.dir = (crypto.directory addr) :=
        (hD dest _ (honestNode_iff_get!.2 ⟨hd, hs, rfl⟩)).1
      simp only [hint, EnumeratedNetwork.nodeProcedures, EnumeratedNetwork.sign, hsize]
      rw [LibraryFacts.transmitAll_node _ _ _ _ _ hlen, Finset.empty_union]
      have hH := schedHandle_facts st.sched
        (EnumeratedNetwork.Transition.local_ dest ctx .interrupt :
            PreprepareNetwork.Transition Nonce)
      have hH' : EnumeratedNetwork.schedHandle st.sched
          (EnumeratedNetwork.Transition.local_ dest ctx .interrupt :
              PreprepareNetwork.Transition Nonce) =
          st.sched := by simp [EnumeratedNetwork.schedHandle]
      have hT := ProofBuilder.schedTransmit_fields crypto addr st.sched
        (Dafny.Set.ofFn st.nodes.length
          (fun id => (EnumeratedNetwork.Transmission.mk
          (st.nodes[dest]!.get!.params.dir.address! id) (codec.enc (.proposal pay))
          [PreprepareImplementation.ppData crypto.hash codec pay]))) dest
      rw [hH']
      refine ⟨trivial, ?_, ?_, hT.1, hT.2.2, hT.2.1⟩
      · rw [schedTransmit_signed]
        congr 1
        ext e
        simp only [EnumeratedNetwork.sealMessages, Finset.mem_biUnion, Dafny.Set.mem_ofFn,
          Finset.mem_singleton]
        constructor
        · rintro ⟨t, ⟨i, -, rfl⟩, j, hj, rfl⟩
          simp only [List.length_singleton] at hj
          have : j = 0 := by omega
          subst this
          rfl
        · rintro rfl
          exact ⟨_, ⟨0, by omega, rfl⟩, 0, by simp, rfl⟩
      · rw [schedTransmit_pendingm]
        congr 1
        split
        · ext e
          simp only [EnumeratedNetwork.mem_transmitMessages, Dafny.Set.mem_ofFn]
          constructor
          · rintro ⟨t, ⟨i, hi, rfl⟩, j, hj, rfl⟩
            rw [EnumeratedNetwork.resolve_address! crypto _ _ hdir.symm
              (lt_of_lt_of_le hi hlen)] at hj
            cases hj
            exact ⟨i, hi, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            exact ⟨_, ⟨i, hi, rfl⟩, i, EnumeratedNetwork.resolve_address! crypto _ _
              hdir.symm (lt_of_lt_of_le hi hlen), rfl⟩
        · rfl
  · exact absurd hl id
  · exact absurd hl id

theorem interpretNodes_getElem!
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (i : Nat) :
    (ProofBuilder.interpretNodes interpretNode codec cparams st)[i]! =
      (st.nodes[i]!).map (interpretNode codec cparams st i) := by
  by_cases hi : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.interpretNodes] using hi),
      getElem!_pos _ i hi]
    simp only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.interpretNodes] using hi),
      getElem!_neg _ i hi]
    rfl

theorem interpretNodes_length
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) :
    (ProofBuilder.interpretNodes interpretNode codec cparams st).length =
      st.nodes.length := by
  simp [ProofBuilder.interpretNodes]

theorem absState_nodes (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) : (absState codec cparams st).nodes =
      ProofBuilder.interpretNodes interpretNode codec cparams st := rfl

theorem interpretSend_honest {nodes : List (Option PNode)}
    (h : LeaderHonest nodes) :
    interpretSend nodes = dropCertificate nodes[leaderOf nodes]!.get!.send := by
  simp only [interpretSend, h, ↓reduceIte]

theorem interpretSend_not_honest {nodes : List (Option PNode)}
    (h : ¬ LeaderHonest nodes) : interpretSend nodes = none := by
  simp only [interpretSend, h, ↓reduceIte]

theorem dropCertificate_isSome' (p : Option (ViewValue × Option
      ValueCertificate × ViewProof)) :
    (dropCertificate p).isSome = p.isSome := by
  cases p <;> simp [dropCertificate]

theorem dropCertificate_isNone (p : Option (ViewValue × Option
      ValueCertificate × ViewProof)) :
    (dropCertificate p).isNone = p.isNone := by
  cases p <;> simp [dropCertificate]

theorem abs_leader (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) :
    AbstractPreprepare.leader (absState codec cparams st) = leaderOf st.nodes ∧
    (absState codec cparams st).nodes.length = st.nodes.length ∧
    (∀ id, id < st.nodes.length →
      (absState codec cparams st).nodes[id]!.isSome = st.nodes[id]!.isSome) ∧
    (∀ id, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
      (absState codec cparams st).nodes[id]!.get! =
        interpretNode codec cparams st id st.nodes[id]!.get!) ∧
    (AbstractPreprepare.LeaderOk (absState codec cparams st) ↔
      (LeaderHonest st.nodes ∧
        ¬ RetiredOf codec st (leaderOf st.nodes)
          st.nodes[leaderOf st.nodes]!.get!)) := by
  have hlen := interpretNodes_length codec cparams st
  have hL : AbstractPreprepare.leader (absState codec cparams st) =
      leaderOf st.nodes := by
    simp only [AbstractPreprepare.leader, absState_nodes, hlen, leaderOf]
    rfl
  refine ⟨hL, hlen, fun id _ => ?_, fun id hid => ?_, ?_⟩
  · rw [absState_nodes, interpretNodes_getElem!]; simp
  · rw [absState_nodes, interpretNodes_getElem!]
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hid.2
    simp [hn]
  · simp only [AbstractPreprepare.LeaderOk, hL, absState_nodes,
      honestNode_iff_getElem!, interpretNodes_getElem!, LeaderHonest]
    cases hn : st.nodes[leaderOf st.nodes]! with
    | none => simp
    | some n =>
      have hi : leaderOf st.nodes < st.nodes.length := by
        by_contra hc; rw [getElem!_neg st.nodes _ hc] at hn; cases hn
      simp [interpretNode, hi]

theorem allDelivered_iff (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) :
    AbstractPreprepare.AllDelivered (absState codec cparams st).nodes ↔
      (∀ id, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
        st.nodes[id]!.get!.recv.isSome = true) := by
  simp only [AbstractPreprepare.AllDelivered, absState_nodes]
  constructor
  · rintro h i ⟨hi, hs⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    have := h i (interpretNode codec cparams st i n) (by
      rw [honestNode_iff_getElem!, interpretNodes_getElem!, hn]; rfl)
    simpa [interpretNode, dropCertificate_isNone, hn, Option.isSome_iff_ne_none]
        using this
  · rintro h i node hnode
    rw [honestNode_iff_getElem!, interpretNodes_getElem!] at hnode
    cases hn : st.nodes[i]! with
    | none => rw [hn] at hnode; cases hnode
    | some n =>
      rw [hn] at hnode
      cases hnode
      have hi : i < st.nodes.length := by
        by_contra hc; rw [getElem!_neg _ i hc] at hn; cases hn
      have := h i ⟨hi, by rw [hn]; rfl⟩
      rw [hn] at this
      simpa [interpretNode, dropCertificate_isNone, Option.isSome_iff_ne_none]
          using this

theorem signedBy_leader {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (st : PreprepareNetwork.State) (pay : ViewProof)
    (h1 : Codec.Invertible codec)
    (hsig : LeaderSends st.nodes → leaderSig st.nodes =
      PreprepareImplementation.ppData crypto.hash codec
        st.nodes[leaderOf st.nodes]!.get!.send.get!.2.2)
    (h2 : LeaderHonest st.nodes)
    (h3 : ¬ RetiredOf codec st (leaderOf st.nodes)
        st.nodes[leaderOf st.nodes]!.get!)
    (h4 : EnumeratedNetwork.Envelope.mk (leaderOf st.nodes)
      (PreprepareImplementation.ppData crypto.hash codec pay) ∈ st.sched.signed) :
    LeaderSends st.nodes ∧ pay = st.nodes[leaderOf st.nodes]!.get!.send.get!.2.2 := by
  have hc : ¬ (st.nodes[leaderOf st.nodes]!.get!.send.isNone = true ∨
      PreprepareImplementation.ppData crypto.hash codec pay ≠
        st.nodes[leaderOf st.nodes]!.get!.sdig) :=
    fun h => h3 ⟨_, h4, ppData_isSome h1 _ _, h⟩
  simp only [not_or, Option.isNone_iff_eq_none, ne_eq, not_not] at hc
  obtain ⟨hs, hm⟩ := hc
  have hLS : LeaderSends st.nodes := ⟨h2, Option.isSome_iff_ne_none.mpr hs⟩
  refine ⟨hLS, ppData_inj crypto h1 ?_⟩
  rw [hm]
  exact hsig hLS

theorem verify_iff {Nonce : Type} (crypto : Cryptosystem Nonce) {T : Type}
    (nodes : List (Option T)) (signed : Finset EnumeratedNetwork.Envelope) (src : Nat)
    (msg : EnumeratedNetwork.Message) (sig : EnumeratedNetwork.Signature) :
    EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes nodes) signed src msg sig () =
      true ↔ EnumeratedNetwork.ValidSig crypto src msg sig ∧
      ((nodes[src]!).isSome = true → EnumeratedNetwork.Envelope.mk src msg ∈ signed) := by
  simp only [EnumeratedNetwork.verify, decide_eq_true_eq, honestNodes_getElem!]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun hs => h2 ⟨?_, hs⟩⟩
    by_contra hc
    rw [← EnumeratedNetwork.honestNodes_spec nodes] at hc
    rw [getElem!_neg nodes src hc] at hs; cases hs
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h => h2 h.2⟩

theorem check_sendable_isSome_iff {LazySig : Type}
    (codec : Codec.Bytes PreprepareImplementation.Message) (n : PNode)
    (rt : NodeRuntime.QueryInput LazySig) (unseal_ : PreprepareAPI.UnsealQ) :
    (PreprepareImplementation.checkSendableMessage codec n rt unseal_
      ()).isSome = true ↔
      ∃ msg sigs, rt.evt = .message msg sigs ∧ n.recv = none ∧ sigs.length = 1 ∧
        (PreprepareImplementation.decodePay codec msg).isSome = true ∧
        rt.sys.verify (PreprepareImplementation.leader n)
          (PreprepareImplementation.ppData rt.sys.hash codec
            (PreprepareImplementation.decodePay codec msg).get!) sigs[0]! () =
          true ∧ (unseal_ (PreprepareImplementation.decodePay codec msg).get!
            ()).isSome = true := by
  simp only [PreprepareImplementation.checkSendableMessage,
    PreprepareImplementation.checkSendableMessageHelper]
  cases he : rt.evt with
  | interrupt => simp [RuntimeLibrary.futureNone]
  | timeout => simp [RuntimeLibrary.futureNone]
  | message msg sigs =>
    simp only
    by_cases hc :
        (n.recv.isNone && sigs.length == 1 &&
          (PreprepareImplementation.decodePay codec msg).isSome) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hc
      simp [PreprepareImplementation.doCheckSendableMessage, hc]
    · rw [ite_eq_right hc]
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hc
      simp [RuntimeLibrary.futureNone]
      tauto

theorem check_sendable_get {LazySig : Type}
    (codec : Codec.Bytes PreprepareImplementation.Message) (n : PNode)
    (rt : NodeRuntime.QueryInput LazySig) (unseal_ : PreprepareAPI.UnsealQ)
    (msg : Runtime.Message)
    (sigs : List Signature) (he : rt.evt = .message msg sigs)
    (h : (PreprepareImplementation.checkSendableMessage codec n rt unseal_
        ()).isSome = true) :
    (PreprepareImplementation.checkSendableMessage codec n rt unseal_ ()).get! =
      ((unseal_ (PreprepareImplementation.decodePay codec msg).get! ()).get!.1,
        (unseal_ (PreprepareImplementation.decodePay codec msg).get! ()).get!.2,
        (PreprepareImplementation.decodePay codec msg).get!) := by
  revert h
  simp only [PreprepareImplementation.checkSendableMessage,
    PreprepareImplementation.checkSendableMessageHelper, he]
  split
  · simp only [PreprepareImplementation.doCheckSendableMessage]
    split <;> simp
  · simp [RuntimeLibrary.futureNone]

theorem accepts_iff {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (h3 : HonestStep st tr) :
    let ast := absState codec cparams st
    let atr := absTransition crypto addr codec cparams st tr
    let vv := privateCall crypto codec
    match tr with
    | .local_ dest ctx _ =>
      dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true ∧
      atr.base = tr ∧
      (AbstractPreprepare.MessageTransitionOk crypto codec vv ast.extra
          (decide (AbstractPreprepare.LeaderOk ast)) ast.nodes[dest]!.get! atr ↔
        Accepts crypto codec st tr) ∧
      (Accepts crypto codec st tr →
        match EnumeratedNetwork.transitionEvent crypto atr.base with
        | .message emsg _ =>
          let vproof := (vv.decode emsg).get!
          some ((ctx.unseal_ vproof ()).get!.1, vproof) =
            dropCertificate (some (accepted crypto codec st tr))
        | _ => True)
    | .global _ => True := by
  dsimp only
  rcases tr with g | ⟨dest, ctx, l⟩
  · trivial
  obtain ⟨hd, hs⟩ := h3
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨-, hAlen, hAs, hAn, hAok⟩ := abs_leader codec cparams st
  have hL := leader_of_nodeInvar (nodeInvar_of h2 hd hs)
  rw [hn, Option.get!_some] at hL
  have hbase : NetworkAbstraction.filterTransition st (.local_ dest ctx l) =
      .local_ dest ctx l := by simp [NetworkAbstraction.filterTransition]
  have han : (absState codec cparams st).nodes[dest]!.get! =
      interpretNode codec cparams st dest n := by
    rw [hAn dest ⟨hd, hs⟩, hn]; rfl
  simp only [absTransition, hbase, han]
  refine ⟨by rw [hAlen]; exact hd, by rw [hAs dest hd]; exact hs, trivial, ?_⟩
  rcases l with _ | time | ⟨created, src, msg, presigs⟩
  · simp
      [AbstractPreprepare.MessageTransitionOk, AbstractPreprepare.AcceptMessage,
      EnumeratedNetwork.transitionEvent, Accepts]
  · simp
      [AbstractPreprepare.MessageTransitionOk, AbstractPreprepare.AcceptMessage,
      EnumeratedNetwork.transitionEvent, Accepts]
  have hacc : PrivateAccept crypto codec ctx.unseal_ (interpretPrivate st) dest
        (.message msg (EnumeratedNetwork.signMessages crypto presigs src)) ↔
      (n.recv = none ∧ (EnumeratedNetwork.signMessages crypto presigs src).length = 1 ∧
        (PreprepareImplementation.decodePay codec msg).isSome = true ∧
        EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed (leaderOf st.nodes)
          (PreprepareImplementation.ppData crypto.hash codec (PreprepareImplementation.decodePay codec msg).get!)
          (EnumeratedNetwork.signMessages crypto presigs src)[0]! () = true ∧
        (ctx.unseal_ (PreprepareImplementation.decodePay codec msg).get! ()).isSome = true) := by
    simp only [PrivateAccept, PrivateAcceptHelper, interpretPrivate, hn,
      Option.isSome_some, Option.get!_some, check_sendable_isSome_iff, hL]
    constructor
    · rintro ⟨-, -, -, m, sg, he, rest⟩
      cases he
      exact rest
    · intro h
      exact ⟨trivial, hd, trivial, msg, _, rfl, h⟩
  simp only [AbstractPreprepare.MessageTransitionOk,
    AbstractPreprepare.AcceptMessage,
    EnumeratedNetwork.transitionEvent, Accepts, hn, Option.get!_some]
  have hpriv : (absState codec cparams st).extra.priv = interpretPrivate st :=
      rfl
  have hpc : (privateCall crypto codec).Accept = PrivateAccept crypto codec :=
      rfl
  have hdec : (PreprepareImplementation.decodePay codec msg).isSome = true →
      (privateCall crypto codec).decode msg =
        some (PreprepareImplementation.decodePay codec msg).get! := by
    intro h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
    simp [privateCall, privateDecode, hp]
  rw [hpriv, hpc, hacc]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨-, ⟨hr, hl, hdc, hv, hu⟩, -⟩
    exact ⟨trivial, by simp [hr], hl, hdc, hv, hu⟩
  · rintro ⟨-, hr, hl, hdc, hv, hu⟩
    have hr' : n.recv = none := Option.isNone_iff_eq_none.mp hr
    refine ⟨decodePay_isSome hdc, ⟨hr', hl, hdc, hv, hu⟩, by simp [hdec hdc],
      by simpa [hdec hdc] using hu,
      by simp [interpretNode, dropCertificate, hr'], fun hlok => ?_⟩
    obtain ⟨hLH, hnr⟩ := hAok.mp (of_decide_eq_true hlok)
    have henv := ((verify_iff crypto st.nodes st.sched.signed _ _ _).mp
          ((EnumeratedNetwork.nodeVerify_eq_true_iff _ _ _ _ _ _).mp hv).2).2 hLH.2
    obtain ⟨hLS, hpay⟩ := signedBy_leader crypto codec st _ h1 (fun h => (h2.1 h).2)
      hLH hnr henv
    have hsend : (absState codec cparams st).extra.send =
        dropCertificate st.nodes[leaderOf st.nodes]!.get!.send := by
      show interpretSend st.nodes = _
      simp only [interpretSend]
      rw [ite_eq_left hLH]
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hLS.2
    rw [hsend, hdec hdc, hpay, hv']
    simp [dropCertificate]
  · rintro ⟨-, hr, hl, hdc, hv, hu⟩
    rw [hdec hdc]
    simp [accepted, EnumeratedNetwork.transitionEvent, dropCertificate]

theorem node_next_dest {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st) (h3 : HonestStep st tr)
    (h4 : AbstractPreprepare.ContextStep (absState codec cparams st)
      (absTransition crypto addr codec cparams st tr)) :
    let st' := cNext crypto addr codec st tr
    let ast := absState codec cparams st
    let atr := absTransition crypto addr codec cparams st tr
    match tr with
    | .local_ dest _ _ =>
      dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
      dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true ∧
      interpretNode codec cparams st' dest st'.nodes[dest]!.get! =
        AbstractPreprepare.nextNodeHelper crypto codec
          (privateCall crypto codec) ast atr dest ast.nodes[dest]!.get!
    | .global _ => True := by
  dsimp only
  rcases tr with g | ⟨dest, ctx, l⟩
  · trivial
  obtain ⟨hd, hs⟩ := h3
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨hAL, hAlen, hAs, hAn, hAok⟩ := abs_leader codec cparams st
  obtain ⟨hlen', hsome', -⟩ := step_frame crypto (addr := addr) codec st (.local_ dest ctx l)
  have hs' : (cNext crypto addr codec st (.local_ dest ctx l)).nodes[dest]!.isSome =
      true := by rw [hsome' dest hd]; exact hs
  have han : (absState codec cparams st).nodes[dest]!.get! =
      interpretNode codec cparams st dest n := by
    rw [hAn dest ⟨hd, hs⟩, hn]; rfl
  have hbase : NetworkAbstraction.filterTransition st (.local_ dest ctx l) =
      .local_ dest ctx l := by simp [NetworkAbstraction.filterTransition]
  refine
      ⟨by rw [hlen']; exact hd,
           hs', by rw [hAlen]; exact hd, by rw [hAs dest hd]; exact hs, ?_⟩
  have hRO : (interpretNode codec cparams st dest n).retired = true →
      ctx.retire () = true := by
    have h4' := h4
    simp only [AbstractPreprepare.ContextStep, absTransition, hbase] at h4'
    exact (h4' _ (honestNode_iff_get!.2
      ⟨by rw [hAlen]; exact hd, by rw [hAs dest hd]; exact hs, han⟩)).1
  simp only [AbstractPreprepare.nextNodeHelper,
      AbstractPreprepare.nextNodeLocal, han]
  rw [show absTransition crypto addr codec cparams st (.local_ dest ctx l) =
    { base := .local_ dest ctx l,
      abs :=
        (absTransition crypto addr codec cparams st (.local_ dest ctx l)).abs } by
    simp [absTransition, hbase]]
  simp only [↓reduceIte]
  have hLS :=
      local_step crypto (addr := addr) codec cparams st (.local_ dest ctx l) h2 hD ⟨hd, hs⟩
  dsimp only at hLS
  obtain ⟨hni, hL, hnok, hquiet, hret, hnode⟩ := hLS
  have hAI :=
      accepts_iff (addr := addr) crypto codec cparams st (.local_ dest ctx l) h1 h2 ⟨hd, hs⟩
  dsimp only at hAI
  obtain ⟨-, -, -, hMTO, hAcc⟩ := hAI
  simp only [absTransition, hbase, han] at hMTO hAcc
  have hRet : AbstractPreprepare.Retiring (absState codec cparams st).time
      ({ base := .local_ dest ctx l,
         abs :=
           (absTransition crypto addr codec cparams st (.local_ dest ctx l)).abs } :
        AbstractPreprepare.Transition Private Nonce) ↔
      ctx.retire () = true ∧ EnumeratedNetwork.TransitionOk st
        (EnumeratedNetwork.Transition.local_ dest ctx l :
            PreprepareNetwork.Transition Nonce) := by
    simp only [AbstractPreprepare.Retiring, EnumeratedNetwork.TransitionOk]
    exact ⟨fun h => ⟨h.1, hd, hs, h.2⟩, fun h => ⟨h.1, h.2.2.2⟩⟩
  have hmto : AbstractPreprepare.MessageTransitionOk crypto codec
      (privateCall crypto codec) (absState codec cparams st).extra
        (decide (AbstractPreprepare.LeaderOk (absState codec cparams st)))
      (interpretNode codec cparams st dest n)
      ({ base := .local_ dest ctx l,
         abs :=
           (absTransition crypto addr codec cparams st (.local_ dest ctx l)).abs } :
        AbstractPreprepare.Transition Private Nonce) ↔
      Accepts crypto codec st (.local_ dest ctx l) := by
    simpa [absTransition, hbase] using hMTO
  have hANeq : ∀ a b : AbstractPreprepare.Node, a.recv = b.recv →
      a.retired = b.retired → a = b := by
    intro a b h1 h2; cases a; cases b; simp only at h1 h2; rw [h1, h2]
  generalize hR : AbstractPreprepare.nextNodeRule (Private := Private)
    (Message := PreprepareImplementation.Message) (Nonce := Nonce) _ _ _
      _ _ _ _ _ _ = R
  simp only [hn, Option.get!_some] at hni hL hquiet hret hnode
  have hex : (absState codec cparams st).extra =
      interpretExtra codec cparams st := rfl
  have hAs : (absState codec cparams st).extra.send = interpretSend st.nodes :=
      rfl
  have hnotRet : ¬ ctx.retire () = true → ¬ AbstractPreprepare.Retiring
      (absState codec cparams st).time
      ({ base := .local_ dest ctx l,
         abs :=
           (absTransition crypto addr codec cparams st (.local_ dest ctx l)).abs } :
        AbstractPreprepare.Transition Private Nonce) :=
          fun hr h => hr (hRet.mp h).1
  have hsameRet : ∀ node' : PNode, node'.send = n.send → node'.sdig = n.sdig →
      (cNext crypto addr codec st (.local_ dest ctx l)).sched.signed =
        st.sched.signed →
      (RetiredOf codec (cNext crypto addr codec st (.local_ dest ctx l)) dest node' ↔
        RetiredOf codec st dest n) := by
    intro node' h1 h3 h2
    simp only [RetiredOf, h1, h2, h3]
  have key : (interpretNode codec cparams
        (cNext crypto addr codec st (.local_ dest ctx l)) dest
        (cNext crypto addr codec st (.local_ dest ctx l)).nodes[dest]!.get!).recv =
          R.recv ∧
      (((interpretNode codec cparams st dest n).retired = true →
        ctx.retire () = true) →
        (interpretNode codec cparams
          (cNext crypto addr codec st (.local_ dest ctx l)) dest
          (cNext crypto addr codec st
              (.local_ dest ctx l)).nodes[dest]!.get!).retired =
            R.retired) := by
    by_cases hok : EnumeratedNetwork.TransitionOk st
        (EnumeratedNetwork.Transition.local_ dest ctx l :
            PreprepareNetwork.Transition Nonce)
    · by_cases hr : ctx.retire () = true
      ·
        have hnp : ¬ Proposing st (.local_ dest ctx l) := fun hp => hp.2.1 hr
        have hsig : (cNext crypto addr codec st (.local_ dest ctx l)).sched.signed =
            st.sched.signed := by
          rw [(hquiet ⟨hok, hnp⟩).1]; exact (schedHandle_facts _ _).1
        have hn' := hret ⟨⟨hd, hs⟩, hok, hr⟩
        rw [← hR]
        simp only [AbstractPreprepare.nextNodeRule, hRet, hr, hok,
            and_self, ↓reduceIte]
        rw [hn']
        refine
            ⟨by simp [interpretNode, dropCertificate,
                 PreprepareImplementation.init], fun _ => ?_⟩
        have hiff :
              RetiredOf codec (cNext crypto addr codec st (.local_ dest ctx l)) dest
              (PreprepareImplementation.init n.params) ↔
            (RetiredOf codec st dest n ∨
              (dest = leaderOf st.nodes ∧
                  (interpretSend st.nodes).isSome = true)) := by
          simp only [RetiredOf, hsig, PreprepareImplementation.init,
            Option.isNone_none, true_or, and_true]
          constructor
          · rintro ⟨msg, hm, hdc⟩
            cases hsn : n.send with
            | none => exact Or.inl ⟨msg, hm, hdc, Or.inl rfl⟩
            | some v =>
              have hdl : dest = leaderOf st.nodes := by
                by_contra hc
                have := hni.2.2.2.2 hc
                rw [hsn] at this; cases this
              refine Or.inr ⟨hdl, ?_⟩
              have hLH : LeaderHonest st.nodes := ⟨hdl ▸ hd, hdl ▸ hs⟩
              rw [interpretSend_honest hLH, ← hdl, hn, Option.get!_some, hsn]
              rfl
          · rintro (⟨msg, hm, hdc, -⟩ | ⟨hdl, hsome⟩)
            · exact ⟨msg, hm, hdc⟩
            · have hLH : LeaderHonest st.nodes := ⟨hdl ▸ hd, hdl ▸ hs⟩
              have hLS : LeaderSends st.nodes := by
                refine ⟨hLH, ?_⟩
                rwa [interpretSend_honest hLH, dropCertificate_isSome'] at hsome
              refine ⟨leaderSig st.nodes, ?_, ?_⟩
              · rw [hdl]; exact (h2.1 hLS).1
              · rw [(h2.1 hLS).2]; exact ppData_isSome h1 _ _
        simp only [interpretNode, hAL, hAs]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true]
        exact hiff
      · by_cases hp : Proposing st (.local_ dest ctx l)
        ·
          rcases l with _ | _ | _
          · have hPS := propose_step crypto (addr := addr) codec cparams st
                (.local_ dest ctx .interrupt) h2 hD hp
            have hp_send := hp.2.2.2.2.1
            have hint := hp.2.2.2.2.2
            rw [hn, Option.get!_some] at hp_send
            dsimp only at hPS ⊢
            cases hi : ctx.interrupt () with
            | noop => rw [hi] at hint; exact hint.elim
            | send val pay ocert =>
              rw [hi] at hPS
              simp only [hn, Option.get!_some] at hPS
              obtain ⟨hnodes, hsig, -⟩ := hPS
              have hA : ¬ Accepts crypto codec st
                  (.local_ dest ctx .interrupt) := by simp [Accepts]
              rw [← hR]
              simp only [AbstractPreprepare.nextNodeRule, hRet, hr,
                Bool.false_eq_true, false_and, ↓reduceIte, hmto, hA]
              rw [hnodes, List.getElem!_set_option, ite_eq_left ⟨rfl, hd⟩,
                  Option.get!_some]
              refine ⟨rfl, fun hro => ?_⟩
              have hnr : ¬ RetiredOf codec st dest n := by
                intro h
                exact absurd (hro (by simp [interpretNode, h])) (by simp)
              simp only [interpretNode, hnr, decide_false,
                  decide_eq_false_iff_not]
              rintro ⟨msg, hm, hdc, hne⟩
              rw [hsig] at hm
              simp only [Bool.false_eq_true, Option.get!_some, false_or,
                  Option.isNone_some] at hne
              rcases Finset.mem_union.mp hm with hm | hm
              · have hsn := hp_send
                exact hnr ⟨msg, hm, hdc, Or.inl hsn⟩
              · simp only [Finset.mem_singleton, EnumeratedNetwork.Envelope.mk.injEq,
                    true_and] at hm
                exact hne hm
          · exact hp.2.2.1.elim
          · exact hp.2.2.1.elim
        ·
          obtain ⟨hsched, hnodes⟩ := hquiet ⟨hok, hp⟩
          have hsig :
              (cNext crypto addr codec st (.local_ dest ctx l)).sched.signed =
              st.sched.signed := by rw [hsched]; exact (schedHandle_facts _ _).1
          have hn' := hnode ⟨hok, hr, hp⟩
          rw [← hR]
          simp only [AbstractPreprepare.nextNodeRule, hRet, hr,
            Bool.false_eq_true, false_and, ↓reduceIte, hmto]
          by_cases hA : Accepts crypto codec st (.local_ dest ctx l)
          · rw [ite_eq_left hA] at hn'
            have hrc := hAcc hA
            rcases l with _ | _ | ⟨created, src, msg, presigs⟩
            · simp [Accepts] at hA
            · simp [Accepts] at hA
            simp only [hA, ↓reduceIte, EnumeratedNetwork.transitionEvent] at hrc ⊢
            rw [hn']
            refine ⟨?_, fun _ => ?_⟩
            · simp only [interpretNode]
              exact hrc.symm
            · simp only [interpretNode]
              congr 1
              exact propext (hsameRet _ rfl rfl hsig)
          · rw [ite_eq_right hA] at hn'
            simp only [hA, ↓reduceIte]
            rw [hn']
            refine ⟨rfl, fun _ => ?_⟩
            simp only [interpretNode]
            congr 1
            exact propext (hsameRet _ rfl rfl hsig)
    ·
      have hA : ¬ Accepts crypto codec st (.local_ dest ctx l) := by
        rcases l with _ | _ | _
        · simp [Accepts]
        · simp [Accepts]
        · exact absurd ⟨hd, hs, trivial⟩ hok
      rw [← hR]
      simp only [AbstractPreprepare.nextNodeRule, hRet, hok, and_false,
          ↓reduceIte, hmto, hA]
      rw [hnok hok, hn, Option.get!_some]
      exact ⟨rfl, fun _ => rfl⟩
  exact hANeq _ _ key.1 (key.2 hRO)

theorem nextNodes_getElem!
    {ExtraState ExtraTransition Node Context Nonce : Type}
    (nextNode : ProofBuilder.AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition →
        NodeID → Node → Node) (st : ProofBuilder.AbstractState ExtraState Node)
    (tr : AbstractNetwork.Transition Context Nonce ExtraTransition) (i : Nat) :
    (ProofBuilder.nextNodes nextNode st tr)[i]! =
      (st.nodes[i]!).map (nextNode st tr i) := by
  by_cases hi : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.nextNodes] using hi),
        getElem!_pos _ i hi]
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.nextNodes] using hi),
        getElem!_neg _ i hi]
    rfl

theorem nextNodeHelper_other {Private Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (priv : AbstractPreprepare.PrivateCall Private)
    (ast : AbstractPreprepare.State Private)
    (atr : AbstractPreprepare.Transition Private Nonce) (i : Nat)
    (node : AbstractPreprepare.Node) (h :
        ¬ (match atr.base with | .local_ dest _ _ => dest =
                                i | .global _ => False)) :
    AbstractPreprepare.nextNodeHelper crypto codec priv ast atr i node =
      node := by
  unfold AbstractPreprepare.nextNodeHelper
  split
  next dest _ _ hb =>
    rw [hb] at h
    simp only at h
    simp [h]
  · rfl

theorem p_nextNodes_getElem! {Private Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (priv : AbstractPreprepare.PrivateCall Private)
    (ast : AbstractPreprepare.State Private)
    (atr : AbstractPreprepare.Transition Private Nonce) (i : Nat) :
    (AbstractPreprepare.nextNodes crypto codec priv ast atr)[i]! =
      (ast.nodes[i]!).map
        (AbstractPreprepare.nextNodeHelper crypto codec priv ast atr i) := by
  unfold AbstractPreprepare.nextNodes
  split
  next dest ctx l hb =>
    simp only [ifHonest_eq_ite_get!]
    split
    next hc =>
      rw [List.getElem!_set_option]
      by_cases hdi : dest = i
      · subst hdi
        rw [ite_eq_left ⟨rfl, hc.1⟩]
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hc.2
        rw [hv]
        rfl
      · rw [ite_eq_right (fun h => hdi h.1)]
        cases ast.nodes[i]! with
        | none => rfl
        | some v =>
          simp only [Option.map_some]
          rw [nextNodeHelper_other crypto codec priv ast atr i v
              (by rw [hb]; exact hdi)]
    next hc =>
      cases hv : ast.nodes[i]! with
      | none => rfl
      | some v =>
        simp only [Option.map_some]
        rw [nextNodeHelper_other crypto codec priv ast atr i v]
        rw [hb]
        rintro rfl
        exact hc ⟨lt_of_getElem!_some hv, by rw [hv]; rfl⟩
  next g hb =>
    cases hv : ast.nodes[i]! with
    | none => rfl
    | some v =>
      simp only [Option.map_some]
      rw [nextNodeHelper_other crypto codec priv ast atr i v
          (by rw [hb]; exact id)]

theorem abs_nodes_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st)
    (h4 : AbstractPreprepare.ContextStep (absState codec cparams st)
      (absTransition crypto addr codec cparams st tr)) :
    let st' := cNext crypto addr codec st tr
    let ast := absState codec cparams st
    let atr := absTransition crypto addr codec cparams st tr
    let vx := AbstractPreprepare.spec (Private := Private)
      (Message := PreprepareImplementation.Message) (Nonce := Nonce)
    (absState codec cparams st').nodes =
      ProofBuilder.nextNodes (vx.node' crypto codec (privateCall crypto)) ast
        atr ∧
    (absState codec cparams st').nodes =
      AbstractPreprepare.nextNodes crypto codec
        (privateCall crypto codec) ast atr := by
  dsimp only
  obtain ⟨hlen', hsome', -, hother, -⟩ := step_frame crypto (addr := addr) codec st tr
  obtain ⟨-, hAlen, -, -, -⟩ := abs_leader codec cparams st
  have key :
      ∀ i, (absState codec cparams (cNext crypto addr codec st tr)).nodes[i]! =
      Option.map
        (AbstractPreprepare.nextNodeHelper (Nonce := Nonce) crypto codec
        (privateCall crypto codec) (absState codec cparams st)
        (absTransition crypto addr codec cparams st tr) i)
          (absState codec cparams st).nodes[i]! := by
    intro i
    rw [absState_nodes, absState_nodes, interpretNodes_getElem!,
        interpretNodes_getElem!]
    by_cases hi : i < st.nodes.length
    · cases hn : st.nodes[i]! with
      | none =>
        have : (cNext crypto addr codec st tr).nodes[i]!.isSome =
            false := by rw [hsome' i hi, hn]; rfl
        cases h' : (cNext crypto addr codec st tr).nodes[i]! with
        | none => rfl
        | some _ => rw [h'] at this; cases this
      | some n =>
        by_cases hdi :
            (match tr with | .local_ dest _ _ => dest = i | .global _ => False)
        · rcases tr with g | ⟨dest, ctx, l⟩
          · exact hdi.elim
          · simp only at hdi
            subst hdi
            have hND :=
              node_next_dest crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 h2
              hD ⟨hi, by rw [hn]; rfl⟩ h4
            dsimp only at hND
            obtain ⟨-, hs', -, -, heq⟩ := hND
            obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hs'
            rw [hn'] at heq ⊢
            simp only [Option.map_some, Option.get!_some] at heq ⊢
            rw [heq, absState_nodes, interpretNodes_getElem!, hn]
            rfl
        · rw [hother i ⟨hi, hdi⟩, hn]
          simp only [Option.map_some, Option.some.injEq]
          rw [nextNodeHelper_other]
          · simp only [interpretNode]
            rw [decide_eq_decide.mpr
                (retiredOf_frame crypto (addr := addr) codec st tr i n hdi)]
          · rcases tr with g | ⟨dest, ctx, l⟩
            · simp only [absTransition, NetworkAbstraction.filterTransition]
              by_cases hT : ¬EnumeratedNetwork.TickOk st.sched st.nodes.length ∧
                  (EnumeratedNetwork.Transition.global g :
                    PreprepareNetwork.Transition Nonce) =
                    EnumeratedNetwork.Transition.global EnumeratedNetwork.GlobalTransition.tick
              · rw [ite_eq_left hT]; exact id
              · rw [ite_eq_right hT]; exact id
            · simpa [absTransition, NetworkAbstraction.filterTransition]
                  using hdi
    · rw [getElem!_neg _ i (by rw [hlen']; exact hi), getElem!_neg _ i hi]
      rfl
  refine ⟨?_, ?_⟩
  · apply List.ext_getElem!_option
    · simp [absState_nodes, interpretNodes_length, hlen',
          ProofBuilder.nextNodes]
    · intro i _
      rw [key, nextNodes_getElem!]
      rfl
  · apply List.ext_getElem!_option
    · rw [absState_nodes, interpretNodes_length, hlen',
          AbstractPreprepare.nextNodes]
      split
      · simp only [ifHonest_eq_ite_get!]
        split <;> simp [hAlen]
      · simp [hAlen]
    · intro i _
      rw [key, p_nextNodes_getElem!]

theorem interpretDeadline_cases
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) :
    ((st.sched.stable = true ∧ ¬ AbstractPreprepare.AllDelivered
        (absState codec cparams st).nodes ∧
        LeaderSends st.nodes ∧ AllTransmissionsLive codec st ∧ times st ≠ ∅) →
      interpretDeadline codec cparams st =
        some (Set_.max_ (times st) + st.sched.delay)) ∧
    (¬ (st.sched.stable = true ∧
        ¬ AbstractPreprepare.AllDelivered (absState codec cparams st).nodes ∧
        LeaderSends st.nodes ∧ AllTransmissionsLive codec st ∧ times st ≠ ∅) →
      interpretDeadline codec cparams st = none) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    unfold interpretDeadline
    rw [ite_eq_right]
    rintro (h | h | h | h | h)
    · rw [h1] at h; cases h
    · exact h2 h
    · exact h h3
    · exact h h4
    · exact h5 h
  · intro h
    unfold interpretDeadline
    rw [ite_eq_left]
    by_contra hc
    simp only [not_or, Bool.not_eq_false, not_not] at hc
    exact h ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩

theorem interpretDeadline_isSome
    {codec : Codec.Bytes PreprepareImplementation.Message}
    {cparams : List (Option PreprepareAPI.Parameters)}
    {st : PreprepareNetwork.State}
    (h : (interpretDeadline codec cparams st).isSome = true) :
    (st.sched.stable = true ∧ ¬ AbstractPreprepare.AllDelivered
        (absState codec cparams st).nodes ∧
        LeaderSends st.nodes ∧ AllTransmissionsLive codec st ∧ times st ≠ ∅) ∧
    interpretDeadline codec cparams st =
      some (Set_.max_ (times st) + st.sched.delay) := by
  have hc := interpretDeadline_cases codec cparams st
  by_cases hp : st.sched.stable = true ∧
      ¬ AbstractPreprepare.AllDelivered (absState codec cparams st).nodes ∧
      LeaderSends st.nodes ∧ AllTransmissionsLive codec st ∧ times st ≠ ∅
  · exact ⟨hp, hc.1 hp⟩
  · rw [hc.2 hp] at h; cases h

theorem mem_times (st : PreprepareNetwork.State) (t : Nat) :
    t ∈ times st ↔ ∃ evt, evt ∈ st.sched.pendingm ∧
      evt.src = leaderOf st.nodes ∧
      evt.dest < st.nodes.length ∧ st.nodes[evt.dest]!.isSome = true ∧
        evt.created = t := by
  simp only [times, eventsCreatedFrom, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨e, h1, h2, h3, h4, h5⟩
  · rintro ⟨e, h1, h2, h3, h4, h5⟩; exact ⟨e, ⟨h1, h2, h3, h4⟩, h5⟩

theorem times_mono {st st' : PreprepareNetwork.State}
    (h1 : st'.nodes.length = st.nodes.length)
    (h2 : ∀ i, i < st.nodes.length → st'.nodes[i]!.isSome = st.nodes[i]!.isSome)
    (h3 : leaderOf st'.nodes = leaderOf st.nodes)
    (h4 : st'.sched.pendingm ⊆ st.sched.pendingm) : times st' ⊆ times st := by
  intro t ht
  obtain ⟨e, he, hsrc, hd, hs, hc⟩ := (mem_times st' t).mp ht
  rw [h1] at hd
  rw [h2 _ hd] at hs
  exact (mem_times st t).mpr ⟨e, h4 he, hsrc.trans h3, hd, hs, hc⟩

theorem deadline_bound {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (h1 : PendingMessageInvar crypto codec st)
    (h2 : (interpretDeadline codec cparams st).isSome = true) :
    st.sched.time ≤ (interpretDeadline codec cparams st).get! + 1 ∧
    (interpretDeadline codec cparams st).get! ≤ st.sched.time +
      st.sched.delay := by
  obtain ⟨⟨-, -, hLS, -, hne⟩, heq⟩ := interpretDeadline_isSome h2
  rw [heq, Option.get!_some]
  obtain ⟨evt, he, hsrc, hd, -, hc⟩ := (mem_times st _).mp (max_mem_le _ hne).1
  have := h1 evt ⟨he, by rw [hsrc]; exact hLS.1.1, by rw [hsrc]; exact hLS.1.2⟩
  obtain ⟨-, -, -, hle, hd'⟩ := this
  have h3 := hd' hd
  rw [hc] at hle h3
  have a1 :
      @LE.le Nat _ st.sched.time (Set_.max_ (times st) + st.sched.delay + 1) :=
      h3
  have a2 : @LE.le Nat _ (Set_.max_ (times st)) st.sched.time := hle
  exact
    ⟨(by omega : @LE.le Nat _ st.sched.time
          (Set_.max_ (times st) + st.sched.delay + 1)),
    (by omega : @LE.le Nat _ (Set_.max_ (times st) + st.sched.delay)
      (st.sched.time + st.sched.delay))⟩

theorem deadline_quiet_bound {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (st' : PreprepareNetwork.State)
    (h1 : PendingMessageInvar crypto codec st')
    (h2 : st'.nodes.length = st.nodes.length)
    (h3 : ∀ i, i < st.nodes.length → st'.nodes[i]!.isSome = st.nodes[i]!.isSome)
    (h4 : leaderOf st'.nodes = leaderOf st.nodes)
    (h5 : st'.sched.pendingm ⊆ st.sched.pendingm)
    (h6 : st'.sched.time = st.sched.time ∧ st'.sched.delay = st.sched.delay) :
    let d' := interpretDeadline codec cparams st'
    let d := interpretDeadline codec cparams st
    d'.isSome = true → st.sched.time ≤ d'.get! + 1 ∧
      d'.get! ≤ st.sched.time + st.sched.delay ∧
      (d.isSome = true → d'.get! ≤ d.get!) := by
  intro d' d hd'
  obtain ⟨b1, b2⟩ := deadline_bound crypto codec cparams st' h1 hd'
  obtain ⟨ht, hdl⟩ := h6
  rw [ht] at b1 b2
  rw [hdl] at b2
  refine ⟨b1, b2, fun hd => ?_⟩
  obtain ⟨⟨-, -, -, -, hne'⟩, heq'⟩ := interpretDeadline_isSome hd'
  obtain ⟨-, heq⟩ := interpretDeadline_isSome hd
  have hsub := times_mono h2 h3 h4 h5
  have hm := max_subset (times st) (times st') ⟨hsub, hne'⟩
  show (interpretDeadline codec cparams st').get! ≤
      (interpretDeadline codec cparams st).get!
  rw [heq', heq, Option.get!_some, Option.get!_some, hdl]
  exact (Nat.add_le_add_right hm _ : @LE.le Nat _ _ _)

theorem deadline_quiet_keep
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (st' : PreprepareNetwork.State)
    (h1 : st'.nodes.length = st.nodes.length)
    (h2 : ∀ i, i < st.nodes.length → st'.nodes[i]!.isSome = st.nodes[i]!.isSome)
    (h3 : leaderOf st'.nodes = leaderOf st.nodes) (h4 : LeaderSends st.nodes →
      LeaderSends st'.nodes ∧ st'.nodes[leaderOf st.nodes]!.get!.send =
          st.nodes[leaderOf st.nodes]!.get!.send ∧
        st'.nodes[leaderOf st.nodes]!.get!.sdig =
          st.nodes[leaderOf st.nodes]!.get!.sdig)
    (h5 : st'.sched.pendingm ⊆ st.sched.pendingm)
    (h6 : st'.sched.stable = st.sched.stable ∧ st'.sched.delay = st.sched.delay)
    (h7 : (interpretDeadline codec cparams st).isSome = true)
    (h8 : ¬ AbstractPreprepare.AllDelivered (absState codec cparams st').nodes)
    (h9 : ∀ id, id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
        st'.nodes[id]!.get!.recv.isNone = true →
      st.nodes[id]!.get!.recv.isNone = true ∧
      (LeaderSends st.nodes → liveEvent codec st id ∈ st'.sched.pendingm)) :
    interpretDeadline codec cparams st' =
      interpretDeadline codec cparams st := by
  obtain ⟨⟨hstab, -, hLS, hATL, -⟩, heq⟩ := interpretDeadline_isSome h7
  obtain ⟨hLS', hsend, hsdig⟩ := h4 hLS
  have hmsg : leaderMsg codec st'.nodes = leaderMsg codec st.nodes := by
    simp only [leaderMsg, h3, hsend]
  have hsg : leaderSig st'.nodes = leaderSig st.nodes := by
    simp only [leaderSig, h3, hsdig]
  obtain ⟨id0, hi0, hs0, hr0⟩ : ∃ id0, id0 < st.nodes.length ∧
      st.nodes[id0]!.isSome = true ∧
      st'.nodes[id0]!.get!.recv.isNone = true := by
    by_contra hc
    apply h8
    rw [allDelivered_iff]
    rintro id ⟨hi, hs⟩
    rw [h1] at hi
    rw [h2 id hi] at hs
    by_contra hr
    exact hc ⟨id, hi,
        hs, by simpa [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none]
                using hr⟩
  obtain ⟨-, hlive0⟩ := h9 id0 ⟨hi0, hs0, hr0⟩
  have hmax : Set_.max_ (times st) ∈ times st' := by
    refine (mem_times st' _).mpr ⟨_, hlive0 hLS, ?_, by show id0 < _; rw
                                                         [h1]; exact hi0,
      by show st'.nodes[id0]!.isSome = true; rw [h2 id0 hi0]; exact hs0, rfl⟩
    simp only [liveEvent, h3]
  have hsub := times_mono h1 h2 h3 h5
  have hkept := max_kept (times st) (times st') ⟨hsub, hmax⟩
  have hne' : times st' ≠ ∅ := fun he => by rw [he] at hmax; simp at hmax
  have hlive : ∀ id, liveEvent codec st' id = liveEvent codec st id := by
    intro id
    simp only [liveEvent, hkept, h3, hmsg, hsg]
  have hATL' : AllTransmissionsLive codec st' := by
    intro id ⟨_, hi, hs⟩
    rw [hlive]
    by_cases hr : st'.nodes[id]!.get!.recv.isSome = true
    · exact Or.inr hr
    · left
      rw [h1] at hi
      rw [h2 id hi] at hs
      exact (h9 id ⟨hi, hs, by simpa [Option.isNone_iff_eq_none,
        Option.isSome_iff_ne_none] using hr⟩).2 hLS
  rw [(interpretDeadline_cases codec cparams st').1
    ⟨by rw [h6.1]; exact hstab, h8, hLS', hATL', hne'⟩, heq, hkept, h6.2]

theorem deadline_propose {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce)
    (h1 : Invar crypto codec cparams st) (hD : NodesAtDir crypto addr st)
    (h2 : Proposing st tr)
    (h3 : st.sched.stable = true) (h4 : ¬ AbstractPreprepare.AllDelivered
      (absState codec cparams (cNext crypto addr codec st tr)).nodes) :
    interpretDeadline codec cparams (cNext crypto addr codec st tr) =
      some (st.sched.time + st.sched.delay) := by
  obtain ⟨hlen', hsome', -, -, -, -, -, hL', -⟩ := step_frame crypto (addr := addr) codec st tr
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h2.1.elim
  have hPS := propose_step crypto (addr := addr) codec cparams st _ h1 hD h2
  have hd := h2.1.1
  have hs := h2.1.2
  have hdl := h2.2.2.2.1
  have hint := h2.2.2.2.2.2
  dsimp only at hPS
  cases hi : ctx.interrupt () with
  | noop => rw [hi] at hint; exact hint.elim
  | send val pay ocert =>
  rw [hi] at hPS
  obtain ⟨hnodes, -, hpend, hstab', htime, hdelay⟩ := hPS
  set st' := cNext crypto addr codec st (.local_ dest ctx l) with hst'
  set emsg :=
      codec.enc (PreprepareImplementation.Message.proposal pay) with hemsg
  have hnodeL : st'.nodes[leaderOf st'.nodes]! =
      some { st.nodes[dest]!.get! with
        send := some (val, ocert, pay)
        sdig := PreprepareImplementation.ppData crypto.hash codec pay } := by
    rw [hL', ← hdl, hnodes, List.getElem!_set_option, ite_eq_left ⟨rfl, hd⟩]
  have hLS' : LeaderSends st'.nodes :=
    ⟨⟨by rw [hlen', hL', ← hdl]; exact hd, by rw [hnodeL]; rfl⟩, by
        rw [hnodeL]; rfl⟩
  have hmsg : leaderMsg codec st'.nodes = emsg := by
    simp only [leaderMsg, hnodeL, Option.get!_some, hemsg]
  simp only [h3, ↓reduceIte] at hpend
  have hT : times st' = times st ∪ {st.sched.time} := by
    ext t
    rw [mem_times, Finset.mem_union, mem_times, Finset.mem_singleton,
        hpend, hL', hlen']
    constructor
    · rintro ⟨e, he, hsrc, hed, hes, hc⟩
      rcases Finset.mem_union.mp he with he | he
      · rw [hsome' _ hed] at hes
        exact Or.inl ⟨e, he, hsrc, hed, hes, hc⟩
      · simp only [Dafny.Set.mem_ofFn] at he
        obtain ⟨i, -, rfl⟩ := he
        exact Or.inr hc.symm
    · rintro (⟨e, he, hsrc, hed, hes, hc⟩ | rfl)
      · exact ⟨e, Finset.mem_union_left _ he, hsrc,
            hed, by rw [hsome' _ hed]; exact hes, hc⟩
      · refine ⟨_, Finset.mem_union_right _
          (Dafny.Set.mem_ofFn _ _ _ |>.mpr ⟨dest, hd, rfl⟩),
          hdl, hd, by rw [hsome' _ hd]; exact hs, rfl⟩
  have hle : ∀ x, x ∈ times st → x ≤ st.sched.time := by
    intro x hx
    obtain ⟨e, he, hsrc, -, -, rfl⟩ := (mem_times st x).mp hx
    exact (h1.2.2.2.1 e
        ⟨he, by rw [hsrc, ← hdl]; exact hd, by
                 rw [hsrc, ← hdl]; exact hs⟩).2.2.2.1
  have hmax : Set_.max_ (times st') =
      st.sched.time := by rw [hT]; exact max_add_ _ _ hle
  have hATL' : AllTransmissionsLive codec st' := by
    rintro id ⟨-, hid, -⟩
    left
    rw [hpend]
    apply Finset.mem_union_right
    rw [Dafny.Set.mem_ofFn]
    refine ⟨id, by rw [← hlen']; exact hid, ?_⟩
    have hsg : leaderSig st'.nodes =
        PreprepareImplementation.ppData crypto.hash codec pay := by
      rw [leaderSig, hnodeL, Option.get!_some]
    simp only [liveEvent, hmax, hmsg, hsg, hL', hdl]
  have hne : times st' ≠ ∅ := by rw [hT]; simp
  rw [(interpretDeadline_cases codec cparams st').1
    ⟨by rw [hstab']; exact h3, h4, hLS', hATL', hne⟩, hmax, hdelay]

theorem aNext_extra {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce) :
    (aNext crypto addr codec cparams st tr).extra =
      AbstractPreprepare.nextBaseHelper crypto codec (privateCall crypto codec)
        (absState codec cparams st)
        (absTransition crypto addr codec cparams st tr) := by
  simp only [aNext, ProofBuilder.next, AbstractPreprepare.spec,
      AbstractPreprepare.nextBase]
  generalize absTransition crypto addr codec cparams st tr = atr
  rcases atr with ⟨base, abs⟩
  rcases base with g | ⟨d, c, l⟩
  · rcases g with _ | _ | _
    · simp [AbstractPreprepare.nextBaseHelper]
    · by_cases ht : AbstractPreprepare.TickOk (absState codec cparams st) <;>
        simp [AbstractPreprepare.nextBaseHelper, ht]
    · simp [AbstractPreprepare.nextBaseHelper]
  · simp

theorem interpretDeadline_congr
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st st' : PreprepareNetwork.State) (hn : st'.nodes = st.nodes)
    (hs : st'.sched.stable = st.sched.stable)
    (hd : st'.sched.delay = st.sched.delay) (hT : times st' = times st)
    (hp : ∀ id, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
      (liveEvent codec st id ∈ st'.sched.pendingm ↔ liveEvent codec st id ∈
          st.sched.pendingm)) : interpretDeadline codec cparams st' =
      interpretDeadline codec cparams st := by
  have hLE : ∀ id, liveEvent codec st' id = liveEvent codec st id := by
    intro id; simp only [liveEvent, leaderMsg, hn, hT]
  have hAD :
      AbstractPreprepare.AllDelivered (absState codec cparams st').nodes ↔
      AbstractPreprepare.AllDelivered (absState codec cparams st).nodes := by
    rw [allDelivered_iff, allDelivered_iff, hn]
  have hATL : AllTransmissionsLive codec st' ↔
      AllTransmissionsLive codec st := by
    simp only [AllTransmissionsLive, NodeTransmissionLive, hLE, hn]
    constructor
    · intro h id hc
      rcases h id hc with h' | h'
      · exact Or.inl ((hp id hc.2).mp h')
      · exact Or.inr h'
    · intro h id hc
      rcases h id hc with h' | h'
      · exact Or.inl ((hp id hc.2).mpr h')
      · exact Or.inr h'
  have hc := interpretDeadline_cases codec cparams st
  have hc' := interpretDeadline_cases codec cparams st'
  by_cases h : st.sched.stable = true ∧
      ¬ AbstractPreprepare.AllDelivered (absState codec cparams st).nodes ∧
      LeaderSends st.nodes ∧ AllTransmissionsLive codec st ∧ times st ≠ ∅
  · rw [hc.1 h, hc'.1 (by rw [hs, hAD, hn, hATL, hT]; exact h), hT, hd]
  · rw [hc.2 h, hc'.2 (by rw [hs, hAD, hn, hATL, hT]; exact h)]

theorem extra_next_unseen {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce)
    (h1 : Invar crypto codec cparams st) (h2 : ¬ HonestStep st tr) :
    (absState codec cparams (cNext crypto addr codec st tr)).extra =
      (aNext crypto addr codec cparams st tr).extra := by
  rw [aNext_extra]
  obtain ⟨-, hAlen, hAs, -, -⟩ := abs_leader codec cparams st
  have hR :
      AbstractPreprepare.nextBaseHelper crypto codec (privateCall crypto codec)
      (absState codec cparams st) (absTransition crypto addr codec cparams st tr) =
      (absState codec cparams st).extra := by
    rcases tr with g | ⟨dest, ctx, l⟩
    · simp only [absTransition, NetworkAbstraction.filterTransition]
      by_cases hT : ¬EnumeratedNetwork.TickOk st.sched st.nodes.length ∧
          (EnumeratedNetwork.Transition.global g : PreprepareNetwork.Transition Nonce) =
            EnumeratedNetwork.Transition.global EnumeratedNetwork.GlobalTransition.tick
      · rw [ite_eq_left hT]; rfl
      · rw [ite_eq_right hT]; rfl
    · have hf : NetworkAbstraction.filterTransition st (.local_ dest ctx l) =
          .local_ dest ctx l := by simp [NetworkAbstraction.filterTransition]
      simp only [absTransition, hf, AbstractPreprepare.nextBaseHelper]
      rw [ifHonest_of_not]
      rintro ⟨hd, hs⟩
      rw [hAlen] at hd
      rw [hAs _ hd] at hs
      exact h2 ⟨hd, hs⟩
  rw [hR]
  show interpretExtra codec cparams (cNext crypto addr codec st tr) =
      interpretExtra codec cparams st
  have key : (cNext crypto addr codec st tr).nodes = st.nodes ∧
      (cNext crypto addr codec st tr).sched.signed = st.sched.signed ∧
      interpretDeadline codec cparams (cNext crypto addr codec st tr) =
        interpretDeadline codec cparams st := by
    rcases tr with g | ⟨dest, ctx, l⟩
    · rw [cNext_global]
      rcases g with _ | _ | _
      · by_cases hst : st.sched.stable = true
        · refine ⟨rfl, rfl, ?_⟩
          apply interpretDeadline_congr <;> simp [hst, times]
        · have hpm : st.sched.pendingm = ∅ := by
            by_contra hc; exact hst (h1.2.1 hc)
          refine ⟨rfl, rfl, ?_⟩
          rw [(interpretDeadline_cases codec cparams _).2
              (fun h => h.2.2.2.2 (by
            simp [times, eventsCreatedFrom, hpm])),
            (interpretDeadline_cases codec cparams st).2 (fun h => h.2.2.2.2 (by
            simp [times, eventsCreatedFrom, hpm]))]
      · by_cases ht : EnumeratedNetwork.TickOk st.sched st.nodes.length
        · simp only [ht, ↓reduceIte, true_and]
          apply interpretDeadline_congr <;> simp [times]
        · simp [ht]
      · simp
    · have hok : ¬ EnumeratedNetwork.TransitionOk st
          (EnumeratedNetwork.Transition.local_ dest ctx l :
              PreprepareNetwork.Transition Nonce) :=
        fun h => h2 ⟨h.1, h.2.1⟩
      rw [cNext_local, ite_eq_right hok]
      obtain ⟨hH1, -, -, hH4, hHsub, hHm, hHn⟩ := schedHandle_facts st.sched
        (EnumeratedNetwork.Transition.local_ dest ctx l :
            PreprepareNetwork.Transition Nonce)
      refine ⟨rfl, hH1, ?_⟩
      have hcons : ∀ e, e ∈ st.sched.pendingm → e.dest < st.nodes.length →
          st.nodes[e.dest]!.isSome = true →
          e ∈ (EnumeratedNetwork.schedHandle st.sched
            (EnumeratedNetwork.Transition.local_ dest ctx l : PreprepareNetwork.Transition
                Nonce)).pendingm := by
        intro e he hd hs
        rcases l with _ | _ | ⟨created, src, msg, presigs⟩
        · rw [hHn (fun h => h)]; exact he
        · rw [hHn (fun h => h)]; exact he
        · rw [hHm trivial]
          refine Finset.mem_sdiff.mpr ⟨he, fun hc => ?_⟩
          rw [Finset.mem_singleton] at hc
          subst hc
          exact h2 ⟨hd, hs⟩
      apply interpretDeadline_congr
      · rfl
      · exact (schedHandle_facts _ _).2.1
      · exact hH4
      · apply Finset.Subset.antisymm
        · exact times_mono rfl (fun _ _ => rfl) rfl hHsub
        · intro t ht
          obtain ⟨e, he, hsrc, hd, hs, hc⟩ := (mem_times st t).mp ht
          exact (mem_times _ t).mpr ⟨e, hcons e he hd hs, hsrc, hd, hs, hc⟩
      · intro id hid
        exact ⟨fun h => hHsub h, fun h => hcons _ h hid.1 hid.2⟩
  simp only [interpretExtra, interpretPrivate, key.1, key.2.1, key.2.2]

def ValidContextAt {Nonce : Type} (ast : AbstractPreprepare.State Private)
    (tr : PreprepareNetwork.Transition Nonce) : Prop :=
  match tr with
  | .local_ dest ctx _ =>
    dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true →
      AbstractPreprepare.ValidContextHelper ast.extra.send ctx.unseal_
  | .global _ => True

theorem quiet_base {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce)
    (h1 : Invar crypto codec cparams st) (hD : NodesAtDir crypto addr st)
    (h2 : ¬ Proposing st tr) :
    (cNext crypto addr codec st tr).sched.signed = st.sched.signed ∧
    (cNext crypto addr codec st tr).sched.pendingm ⊆ st.sched.pendingm ∧
    (∀ i, i < st.nodes.length → st.nodes[i]!.isSome = true →
      ((cNext crypto addr codec st tr).nodes[i]!.get!.send = st.nodes[i]!.get!.send ∧
        (cNext crypto addr codec st tr).nodes[i]!.get!.sdig = st.nodes[i]!.get!.sdig) ∨
      (RetireStep st tr ∧
        (match tr with | .local_ dest _ _ => dest = i | .global _ => False) ∧
        (cNext crypto addr codec st tr).nodes[i]!.get!.send = none)) := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · rw [cNext_global]
    rcases g with _ | _ | _
    · simp
    · by_cases ht : EnumeratedNetwork.TickOk st.sched st.nodes.length <;> simp [ht]
    · simp
  obtain ⟨hH1, -, -, -, hHsub, -⟩ := schedHandle_facts st.sched
    (EnumeratedNetwork.Transition.local_ dest ctx l : PreprepareNetwork.Transition Nonce)
  by_cases hh : HonestStep st (.local_ dest ctx l)
  · have hLS := local_step crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 hD hh
    dsimp only at hLS
    obtain ⟨-, -, hnok, hquiet, hret, hnode⟩ := hLS
    by_cases hok : EnumeratedNetwork.TransitionOk st
        (EnumeratedNetwork.Transition.local_ dest ctx l :
            PreprepareNetwork.Transition Nonce)
    · obtain ⟨hsched, hnodes⟩ := hquiet ⟨hok, h2⟩
      rw [hsched]
      refine ⟨hH1, hHsub, fun i hi _ => ?_⟩
      by_cases hdi : dest = i
      · subst hdi
        by_cases hr : ctx.retire () = true
        · right
          refine ⟨⟨hh, hok, hr⟩, rfl, ?_⟩
          rw [hret ⟨hh, hok, hr⟩]
          rfl
        · left
          rw [hnode ⟨hok, hr, h2⟩]
          split <;> exact ⟨rfl, rfl⟩
      · left
        rw [hnodes, List.getElem!_set_option, ite_eq_right (fun h => hdi h.1)]
        exact ⟨rfl, rfl⟩
    · rw [hnok hok]
      exact ⟨rfl, subset_refl _, fun _ _ _ => Or.inl ⟨rfl, rfl⟩⟩
  · rw [cNext_local, ite_eq_right (fun h => hh ⟨h.1, h.2.1⟩)]
    exact ⟨hH1, hHsub, fun _ _ _ => Or.inl ⟨rfl, rfl⟩⟩

theorem nodesInvar_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce)
    (h : NodesInvar codec st)
    (hsend : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome = true →
      i ≠ leaderOf st.nodes →
      (cNext crypto addr codec st tr).nodes[i]!.get!.send.isNone = true) :
    NodesInvar codec (cNext crypto addr codec st tr) := by
  obtain ⟨hlen', hsome', hpar, -, -, -, hIP, hL', -⟩ :=
      step_frame crypto (addr := addr) codec st tr
  rintro i ⟨hi, hs⟩
  rw [hlen'] at hi
  rw [hsome' _ hi] at hs
  obtain ⟨a1, a2, a3, a4, -⟩ := h i ⟨hi, hs⟩
  have hp := hpar i ⟨hi, hs⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hp, hIP]; exact a1
  · rw [hp, hIP]; exact a2
  · rw [hp, hlen']; exact a3
  · rw [hp]; exact a4
  · rw [hL']; exact hsend i hi hs

theorem step_clock {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce) :
    (st.sched.stable = true → (cNext crypto addr codec st tr).sched.stable = true) ∧
    ((cNext crypto addr codec st tr).sched.time = st.sched.time ∨
      ((cNext crypto addr codec st tr).sched.time = st.sched.time + 1 ∧
        EnumeratedNetwork.TickOk st.sched st.nodes.length)) := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · rw [cNext_global]
    rcases g with _ | _ | _
    · simp
    · by_cases ht : EnumeratedNetwork.TickOk st.sched st.nodes.length <;> simp [ht]
    · simp
  · obtain ⟨-, -, -, -, -, -, -, -, -, ⟨h1, h2⟩, -⟩ :=
        step_frame crypto (addr := addr) codec st (.local_ dest ctx l)
    exact ⟨fun h => by rw [h1]; exact h, Or.inl h2⟩

theorem invar_nextBase {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st) :
    Invar crypto codec cparams (cNext crypto addr codec st tr) := by
  obtain ⟨hlen', hsome', -, hother, -, -, -, hL', hdelay, -, hsub, -⟩ :=
      step_frame crypto (addr := addr) codec st tr
  obtain ⟨hstab, htime⟩ := step_clock crypto (addr := addr) codec st tr
  have hEx : ExistsHonest (cNext crypto addr codec st tr) := by
    obtain ⟨i, hi, hs⟩ := h2.2.2.2.2
    exact ⟨i, by rw [hlen']; exact hi, by rw [hsome' _ hi]; exact hs⟩
  have hold : ∀ mevt, mevt ∈ st.sched.pendingm → mevt.src < st.nodes.length →
      st.nodes[mevt.src]!.isSome = true →
      (cNext crypto addr codec st tr).sched.time ≤ mevt.created +
        st.sched.delay + 1 ∨ ¬ mevt.dest < st.nodes.length →
      mevt.sigs.length = 1 ∧
      EnumeratedNetwork.Envelope.mk mevt.src (PreprepareImplementation.ppData
        crypto.hash codec (PreprepareImplementation.decodePay codec mevt.msg).get!) ∈
        (cNext crypto addr codec st tr).sched.signed ∧
      (PreprepareImplementation.decodePay codec mevt.msg).isSome = true ∧
      mevt.created ≤ (cNext crypto addr codec st tr).sched.time ∧
      (mevt.dest < (cNext crypto addr codec st tr).nodes.length →
        (cNext crypto addr codec st tr).sched.time ≤
          mevt.created + (cNext crypto addr codec st tr).sched.delay + 1) := by
    intro mevt hm hsrc hs htd
    obtain ⟨a1, a2, a3, a4, a5⟩ := h2.2.2.2.1 mevt ⟨hm, hsrc, hs⟩
    refine ⟨a1, hsub a2, a3, ?_, fun hd => ?_⟩
    · rcases htime with h | ⟨h, -⟩
      · rw [h]; exact a4
      · rw [h]; exact Nat.le_succ_of_le a4
    · rw [hlen'] at hd
      rw [hdelay]
      rcases htd with h | h
      · exact h
      · exact absurd hd h
  have hold' : ∀ mevt, mevt ∈ st.sched.pendingm → mevt.src < st.nodes.length →
      st.nodes[mevt.src]!.isSome = true →
      (cNext crypto addr codec st tr).sched.time ≤ mevt.created +
        st.sched.delay + 1 ∨ ¬ mevt.dest < st.nodes.length := by
    intro mevt hm hsrc hs
    by_cases hd : mevt.dest < st.nodes.length
    · left
      have a5 := (h2.2.2.2.1 mevt ⟨hm, hsrc, hs⟩).2.2.2.2 hd
      rcases htime with h | ⟨h, hT⟩
      · rw [h]; exact a5
      · rw [h]
        have h7 : @LE.le Nat _ st.sched.time (mevt.created + st.sched.delay) :=
            hT.1 mevt ⟨hm, hd⟩
        exact
            (by omega : @LE.le Nat _ (st.sched.time + 1)
                 (mevt.created + st.sched.delay + 1))
    · exact Or.inr hd
  by_cases hp : Proposing st tr
  · rcases tr with g | ⟨dest, ctx, l⟩
    · exact hp.1.elim
    have hPS := propose_step crypto (addr := addr) codec cparams st _ h2 hD hp
    have hd := hp.1.1
    have hs := hp.1.2
    have hdl := hp.2.2.2.1
    have hint := hp.2.2.2.2.2
    dsimp only at hPS
    cases hi : ctx.interrupt () with
    | noop => rw [hi] at hint; exact hint.elim
    | send val pay ocert =>
    rw [hi] at hPS
    obtain ⟨hnodes, hsig, hpend, hstab', htime', -⟩ := hPS
    have hnodeL : (cNext crypto addr codec st (.local_ dest ctx l)).nodes[leaderOf
        (cNext crypto addr codec st (.local_ dest ctx l)).nodes]! =
        some { st.nodes[dest]!.get! with
          send := some (val, ocert, pay)
          sdig := PreprepareImplementation.ppData crypto.hash codec pay } := by
      rw [hL', ← hdl, hnodes, List.getElem!_set_option, ite_eq_left ⟨rfl, hd⟩]
    refine ⟨fun _ => ⟨?_, ?_⟩, fun hne => ?_, ?_, ?_, hEx⟩
    · rw [hsig, hL', ← hdl]
      apply Finset.mem_union_right
      simp [leaderSig, hnodeL]
    · simp [leaderSig, hnodeL]
    · rw [hstab']
      by_contra hns
      apply hne
      rw [hpend]
      simp only [hns, ↓reduceIte, Finset.union_empty]
      by_contra hc
      exact hns (h2.2.1 hc)
    · apply nodesInvar_next crypto (addr := addr) codec st _ h2.2.2.1
      intro i hi hsi hne
      rw [hother i ⟨hi, fun h => hne (h.symm ▸ hdl)⟩]
      exact (h2.2.2.1 i ⟨hi, hsi⟩).2.2.2.2 hne
    · rintro mevt ⟨hm, hsrc, hs'⟩
      rw [hlen'] at hsrc
      rw [hsome' _ hsrc] at hs'
      rw [hpend] at hm
      rcases Finset.mem_union.mp hm with hm | hm
      · exact hold mevt hm hsrc hs' (hold' mevt hm hsrc hs')
      · by_cases hst : st.sched.stable = true
        · simp only [hst, ↓reduceIte, Dafny.Set.mem_ofFn] at hm
          obtain ⟨i, -, rfl⟩ := hm
          refine ⟨rfl, ?_, ?_, ?_, fun _ => ?_⟩
          · rw [hsig]; simp [decodePay_enc h1]
          · simp [decodePay_enc h1]
          · rw [htime']
          · rw [htime', hdelay]
            show @LE.le Nat _ st.sched.time (st.sched.time + st.sched.delay + 1)
            omega
        · simp [hst] at hm
  · obtain ⟨hsig, hpm, hsend⟩ := quiet_base crypto (addr := addr) codec cparams st tr h2 hD hp
    refine ⟨fun hLS' => ?_, fun hne => ?_, ?_, ?_, hEx⟩
    · obtain ⟨hLS, hsd, hsdg⟩ : LeaderSends st.nodes ∧
          (cNext crypto addr codec st tr).nodes[leaderOf
          st.nodes]!.get!.send = st.nodes[leaderOf st.nodes]!.get!.send ∧
          (cNext crypto addr codec st tr).nodes[leaderOf
          st.nodes]!.get!.sdig = st.nodes[leaderOf st.nodes]!.get!.sdig := by
        obtain ⟨⟨hl, hs⟩, hss⟩ := hLS'
        rw [hL', hlen'] at hl
        rw [hL'] at hs hss
        rw [hsome' _ hl] at hs
        rcases hsend _ hl hs with ⟨h, hg⟩ | ⟨-, -, h⟩
        · exact ⟨⟨⟨hl, hs⟩, by rw [← h]; exact hss⟩, h, hg⟩
        · rw [h] at hss; cases hss
      have hm : leaderSig (cNext crypto addr codec st tr).nodes =
          leaderSig st.nodes := by simp only [leaderSig, hL', hsdg]
      rw [hsig, hm, hL', hsd]
      exact h2.1 hLS
    · exact hstab (h2.2.1 (fun he => hne (Finset.subset_empty.mp (he ▸ hpm))))
    · apply nodesInvar_next crypto (addr := addr) codec st _ h2.2.2.1
      intro i hi hsi hne
      have hn := (h2.2.2.1 i ⟨hi, hsi⟩).2.2.2.2 hne
      rcases hsend i hi hsi with ⟨h, -⟩ | ⟨-, -, h⟩
      · rw [h]; exact hn
      · rw [h]; rfl
    · rintro mevt ⟨hm, hsrc, hs'⟩
      rw [hlen'] at hsrc
      rw [hsome' _ hsrc] at hs'
      have hm' := hpm hm
      have := hold mevt hm' hsrc hs' (hold' mevt hm' hsrc hs')
      rw [hsig] at this ⊢
      exact this

theorem accepts_of_live {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State)
    (dest : Nat) (ctx : PreprepareAPI.Context) (created src : Nat)
    (msg : Runtime.Message)
    (presigs : List (EnumeratedNetwork.Message × Nonce)) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto codec cparams st) (hLS : LeaderSends st.nodes)
    (hr : st.nodes[dest]!.get!.recv.isNone = true) (hc : consumed
      (EnumeratedNetwork.Transition.local_ dest ctx (.message created src msg presigs) :
      PreprepareNetwork.Transition Nonce) = liveEvent codec st dest)
    (hv : AbstractPreprepare.ValidContextHelper
      (absState codec cparams st).extra.send ctx.unseal_) :
    Accepts crypto codec st
      (.local_ dest ctx (.message created src msg presigs)) := by
  simp only [consumed, liveEvent, EnumeratedNetwork.MessageEvent.mk.injEq] at hc
  obtain ⟨-, -, hsrc, hmsg, hsigs⟩ := hc
  have hlen : presigs.length = 1 := by
    have := congrArg List.length hsigs
    simpa [EnumeratedNetwork.presigsMessages] using this
  have hp0 : (presigs[0]'(by omega)).1 = PreprepareImplementation.ppData crypto.hash
      codec st.nodes[leaderOf st.nodes]!.get!.send.get!.2.2 := by
    have := List.getElem_of_eq hsigs
        (by simp [EnumeratedNetwork.presigsMessages, hlen] : 0 < _)
    simp only [EnumeratedNetwork.presigsMessages, Dafny.Seq.getElem_gen] at this
    rw [← (h2.1 hLS).2]
    exact this
  have hdec : PreprepareImplementation.decodePay codec msg =
      some st.nodes[leaderOf st.nodes]!.get!.send.get!.2.2 := by
    rw [hmsg]; exact decodePay_enc h1 _
  simp only [Accepts, EnumeratedNetwork.transitionEvent, true_and]
  refine ⟨hr, by simp [EnumeratedNetwork.signMessages, hlen], by rw [hdec]; rfl, ?_, ?_⟩
  · rw [EnumeratedNetwork.nodeVerify_eq_true_iff]
    refine ⟨by simpa [EnumeratedNetwork.honestNodes] using hLS.1.1, ?_⟩
    rw [verify_iff]
    refine ⟨⟨(presigs[0]'(by omega)).2, ?_⟩, fun _ => ?_⟩
    · rw [getElem!_pos _ 0 (by simp [EnumeratedNetwork.signMessages, hlen])]
      simp only [EnumeratedNetwork.signMessages, Dafny.Seq.getElem_gen, hsrc,
          Fin.getElem_fin]
      rw [hp0, hdec, Option.get!_some]
    · rw [hdec, Option.get!_some, ← (h2.1 hLS).2]; exact (h2.1 hLS).1
  · rw [hdec]
    have hsend : (absState codec cparams st).extra.send =
        dropCertificate st.nodes[leaderOf st.nodes]!.get!.send :=
          interpretSend_honest hLS.1
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hLS.2
    have := (hv (by rw [hsend, hv']; rfl)).1
    rw [hsend, hv'] at this
    rw [hv']
    simpa [dropCertificate] using this

theorem quiet_keep_base {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st)
    (h3 : HonestStep st tr) (h4 : ¬ Proposing st tr ∧ ¬ RetireStep st tr)
    (h5 : ValidContextAt (absState codec cparams st) tr)
    (h6 : (interpretDeadline codec cparams st).isSome = true) :
    let st' := cNext crypto addr codec st tr
    ∀ id, id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
        st'.nodes[id]!.get!.recv.isNone = true →
      st.nodes[id]!.get!.recv.isNone = true ∧
      (LeaderSends st.nodes → liveEvent codec st id ∈ st'.sched.pendingm) := by
  dsimp only
  obtain ⟨⟨-, -, hLS, hATL, -⟩, -⟩ := interpretDeadline_isSome h6
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.elim
  have hLSt := local_step crypto (addr := addr) codec cparams st (.local_ dest ctx l) h2 hD h3
  dsimp only at hLSt
  obtain ⟨-, -, hnok, hquiet, -, hnode⟩ := hLSt
  rintro id ⟨hi, hs, hr'⟩
  by_cases hok : EnumeratedNetwork.TransitionOk st
      (EnumeratedNetwork.Transition.local_ dest ctx l :
          PreprepareNetwork.Transition Nonce)
  · have hret : ¬ ctx.retire () = true := fun h => h4.2 ⟨h3, hok, h⟩
    obtain ⟨hsched, hnodes⟩ := hquiet ⟨hok, h4.1⟩
    have hn' := hnode ⟨hok, hret, h4.1⟩
    have hrecv : st.nodes[id]!.get!.recv.isNone = true := by
      by_cases hdi : dest = id
      · subst hdi
        by_cases hA : Accepts crypto codec st (.local_ dest ctx l)
        · rw [hn', ite_eq_left hA] at hr'; cases hr'
        · rw [hn', ite_eq_right hA] at hr'; exact hr'
      · rw [hnodes, List.getElem!_set_option, ite_eq_right (fun h => hdi h.1)]
            at hr'
        exact hr'
    refine ⟨hrecv, fun _ => ?_⟩
    have hlive := (hATL id ⟨hLS, hi, hs⟩).resolve_right
      (by rw [Option.isSome_iff_ne_none, not_not]; exact
           Option.isNone_iff_eq_none.mp hrecv)
    rw [hsched]
    obtain ⟨-, -, -, -, -, hHm, hHn⟩ := schedHandle_facts st.sched
      (EnumeratedNetwork.Transition.local_ dest ctx l :
          PreprepareNetwork.Transition Nonce)
    rcases l with _ | _ | ⟨created, src, msg, presigs⟩
    · rw [hHn (fun h => h)]; exact hlive
    · rw [hHn (fun h => h)]; exact hlive
    rw [hHm trivial]
    refine Finset.mem_sdiff.mpr ⟨hlive, fun hc => ?_⟩
    rw [Finset.mem_singleton] at hc
    have hdi : dest = id := by
      have := congrArg EnumeratedNetwork.MessageEvent.dest hc
      simpa [liveEvent, PreprepareRemoveNetwork.consumed] using this.symm
    subst hdi
    have hA := accepts_of_live crypto codec cparams st dest ctx created src msg
      presigs h1 h2 hLS
      hrecv hc.symm (h5 ⟨by rw [(abs_leader codec cparams st).2.1]; exact hi,
        by rw [(abs_leader codec cparams st).2.2.1 _ hi]; exact hs⟩)
    rw [hn', ite_eq_left hA] at hr'
    cases hr'
  · rw [hnok hok] at hr' ⊢
    refine ⟨hr', fun _ => ?_⟩
    exact (hATL id ⟨hLS, hi, hs⟩).resolve_right
      (by rw [Option.isSome_iff_ne_none, not_not]; exact
           Option.isNone_iff_eq_none.mp hr')

theorem nextExtra_cases {Private : Type}
    (ex : AbstractPreprepare.ExtraState Private) (stable : Bool)
    (time delay : Time) (newsend del : Bool) (D : Option Time)
    (interrupt : PreprepareAPI.InterruptQ)
    (retiring lr : Bool) (E : AbstractPreprepare.ExtraState Private)
    (hE : AbstractPreprepare.nextExtra ex stable time delay newsend del D
      interrupt retiring lr = E) : E.params = ex.params ∧
    (lr = true → E.send = none ∧ E.deadline = none) ∧
    (lr = false → ∀ val pay ocert, newsend = true → interrupt () =
      .send val pay ocert → E.send = some (val, pay) ∧
      E.deadline = if stable = false ∨
        del = true then none else some (time + delay)) ∧
    (lr = false → (newsend = false ∨ interrupt () = .noop) → E.send = ex.send ∧
      E.deadline =
        if stable = false ∨ del = true then none
        else if ex.deadline.isSome = true ∧ retiring = false then ex.deadline
        else if ex.send.isSome = true then
          (if D.isSome = true ∧ time ≤ D.get! + 1 ∧ D.get! ≤ time + delay ∧
              (ex.deadline.isSome = true → D.get! ≤ ex.deadline.get!) then
                D else none)
        else ex.deadline) := by
  subst hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold AbstractPreprepare.nextExtra; dsimp only; split_ifs <;> rfl
  · intro h; simp [AbstractPreprepare.nextExtra, h]
  · intro h val pay ocert hn hi
    cases stable <;> cases del <;>
        simp [AbstractPreprepare.nextExtra, h, hn, hi]
  · intro h hq
    rcases hq with hq | hq
    · subst hq
      cases stable <;> cases del <;> cases retiring <;>
        simp [AbstractPreprepare.nextExtra, h] <;> split_ifs <;> simp_all
    · cases stable <;> cases del <;> cases retiring <;>
        simp [AbstractPreprepare.nextExtra, h, hq] <;> split_ifs <;> simp_all

theorem extra_next_honest {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st) (h3 : HonestStep st tr)
    (h4 : AbstractPreprepare.ContextStep (absState codec cparams st)
      (absTransition crypto addr codec cparams st tr)) :
    (absState codec cparams (cNext crypto addr codec st tr)).extra =
      (aNext crypto addr codec cparams st tr).extra := by
  rw [aNext_extra]
  have hNN := (abs_nodes_next crypto (addr := addr) codec cparams st tr h1 h2 hD h4).2
  obtain ⟨hAL, hAlen, hAs, -, -⟩ := abs_leader codec cparams st
  have hinv' := invar_nextBase crypto (addr := addr) codec cparams st tr h1 h2 hD
  have hQB := quiet_base crypto (addr := addr) codec cparams st tr h2 hD
  have hQK := quiet_keep_base crypto (addr := addr) codec cparams st tr h1 h2 hD h3
  obtain ⟨hlen', hsome', -, hother, -, -, hIP, hL', hdelay, hloc, -, -⟩ :=
    step_frame crypto (addr := addr) codec st tr
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.elim
  obtain ⟨hd, hs⟩ := h3
  have hf : NetworkAbstraction.filterTransition st (.local_ dest ctx l) =
      .local_ dest ctx l := by simp [NetworkAbstraction.filterTransition]
  have hhon : (dest < (absState codec cparams st).nodes.length ∧
      (absState codec cparams st).nodes[dest]!.isSome = true) := by
    rw [hAlen, hAs _ hd]; exact ⟨hd, hs⟩
  simp only [absTransition, hf] at hNN
  simp only [absTransition, hf, AbstractPreprepare.nextBaseHelper]
  rw [ifHonest_of_honestNode (honestNode_of_guard hhon)]
  rw [← hNN]
  generalize hE :
      AbstractPreprepare.nextExtra (Private := Private) _ _ _ _ _ _ _ _ _ _ =
      E
  obtain ⟨hEp, hE1, hE2, hE3⟩ := nextExtra_cases _ _ _ _ _ _ _ _ _ _ _ hE
  clear hE
  have hRetIff : AbstractPreprepare.Retiring st.sched.time
      ({ base := .local_ dest ctx l,
         abs := interpretTransition crypto addr codec cparams st
           (.local_ dest ctx l) } :
        AbstractPreprepare.Transition Private Nonce) ↔
          RetireStep st (.local_ dest ctx l) := by
    simp only [AbstractPreprepare.Retiring, RetireStep, HonestStep,
        EnumeratedNetwork.TransitionOk]
    exact ⟨fun h => ⟨⟨hd, hs⟩, ⟨hd, hs, h.2⟩, h.1⟩, fun h => ⟨h.2.2, h.2.1.2.2⟩⟩
  have hst : (absState codec cparams st).stable = st.sched.stable := rfl
  have htm : (absState codec cparams st).time = st.sched.time := rfl
  have hdl0 : (absState codec cparams st).delay = st.sched.delay := rfl
  have hsd : (absState codec cparams st).extra.send = interpretSend st.nodes :=
      rfl
  have hdd : (absState codec cparams st).extra.deadline =
      interpretDeadline codec cparams st := rfl
  have hD' : (interpretTransition crypto addr codec cparams st
      (.local_ dest ctx l)).deadline = interpretDeadline codec cparams
        (cNext crypto addr codec st (.local_ dest ctx l)) := rfl
  simp only [hAL, hst, htm, hdl0, hsd, hdd, hD', Bool.and_eq_true,
    Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not] at hE1 hE2 hE3
  simp only [hRetIff] at hE1 hE2 hE3
  have hLSt :=
      local_step crypto (addr := addr) codec cparams st (.local_ dest ctx l) h2 hD ⟨hd, hs⟩
  dsimp only at hLSt
  obtain ⟨hni, -, hnok, hquiet, hret, hnode⟩ := hLSt
  have hnosend :
      ¬ LeaderSends (cNext crypto addr codec st (.local_ dest ctx l)).nodes →
      interpretSend (cNext crypto addr codec st (.local_ dest ctx l)).nodes = none ∧
      interpretDeadline codec cparams
        (cNext crypto addr codec st (.local_ dest ctx l)) = none := by
    intro hns
    refine
        ⟨?_, (interpretDeadline_cases codec cparams _).2 (fun h => hns h.2.2.1)⟩
    by_cases hLH :
        LeaderHonest (cNext crypto addr codec st (.local_ dest ctx l)).nodes
    · rw [interpretSend_honest hLH]
      have : ¬ ((cNext crypto addr codec st (.local_ dest ctx l)).nodes[leaderOf
          (cNext crypto addr codec st
              (.local_ dest ctx l)).nodes]!.get!.send.isSome = true) :=
        fun h => hns ⟨hLH, h⟩
      generalize (cNext crypto addr codec st (.local_ dest ctx l)).nodes[leaderOf
          (cNext crypto addr codec st (.local_ dest ctx l)).nodes]!.get!.send =
            x at this ⊢
      cases x
      · rfl
      · exact absurd rfl this
    · exact interpretSend_not_honest hLH
  have hpost :
      interpretSend (cNext crypto addr codec st (.local_ dest ctx l)).nodes =
      E.send ∧ interpretDeadline codec cparams
        (cNext crypto addr codec st (.local_ dest ctx l)) = E.deadline := by
    by_cases hA : RetireStep st (.local_ dest ctx l) ∧ dest = leaderOf st.nodes
    · obtain ⟨e1, e2⟩ := hE1 hA
      rw [e1, e2]
      apply hnosend
      rintro ⟨-, hss⟩
      rw [hL', ← hA.2, hret hA.1] at hss
      cases hss
    · have hnA : ¬ RetireStep st (.local_ dest ctx l) ∨
          ¬ dest = leaderOf st.nodes := not_and_or.mp hA
      by_cases hp : Proposing st (.local_ dest ctx l)
      ·
        have hDP :=
            deadline_propose crypto (addr := addr) codec cparams st (.local_ dest ctx l) h2 hD
              hp
        have hPS :=
            propose_step crypto (addr := addr) codec cparams st (.local_ dest ctx l) h2 hD hp
        have hdl := hp.2.2.2.1
        have hsn := hp.2.2.2.2.1
        have hint := hp.2.2.2.2.2
        have hli := hp.2.2.1
        dsimp only at hPS
        cases hi : ctx.interrupt () with
        | noop => rw [hi] at hint; exact hint.elim
        | send val pay ocert =>
        rw [hi] at hPS
        obtain ⟨hnodes, -, -, hstab', -, -⟩ := hPS
        have hLH : LeaderHonest st.nodes := ⟨hdl ▸ hd, hdl ▸ hs⟩
        have hITO : AbstractPreprepare.InterruptTransitionOk (leaderOf st.nodes)
            (decide (∃ n, HonestNode (absState codec cparams st).nodes
                (leaderOf st.nodes) n))
            (absState codec cparams st).extra
            ({ base := EnumeratedNetwork.Transition.local_ dest ctx l,
               abs := interpretTransition crypto addr codec cparams st
                 (.local_ dest ctx l) } :
              AbstractPreprepare.Transition Private Nonce) := by
          simp only [AbstractPreprepare.InterruptTransitionOk]
          refine ⟨hli, ?_, hdl, ?_, by rw [hi]; trivial⟩
          · rw [decide_eq_true_eq]
            exact honestNode_iff_guard.2
                ⟨by rw [hAlen]; exact hLH.1, by rw [hAs _ hLH.1]; exact hLH.2⟩
          · rw [hsd, interpretSend_honest hLH, ← hdl]
            simp only [Option.isNone_iff_eq_none] at hsn
            rw [hsn]; rfl
        obtain ⟨e1, e2⟩ := hE2 hnA val pay ocert hITO hi
        have hnodeL :
            (cNext crypto addr codec st (.local_ dest ctx l)).nodes[leaderOf
            (cNext crypto addr codec st (.local_ dest ctx l)).nodes]! =
            some
              { st.nodes[dest]!.get! with
                send := some (val, ocert, pay)
                sdig := PreprepareImplementation.ppData crypto.hash codec pay } := by
          rw [hL', ← hdl, hnodes, List.getElem!_set_option,
              ite_eq_left ⟨rfl, hd⟩]
        have hLH' :
            LeaderHonest (cNext crypto addr codec st (.local_ dest ctx l)).nodes :=
          ⟨by rw [hlen', hL']; exact hLH.1, by rw [hnodeL]; rfl⟩
        refine ⟨?_, ?_⟩
        · rw [e1, interpretSend_honest hLH', hnodeL]; rfl
        · rw [e2]
          by_cases hc : st.sched.stable = false ∨
              AbstractPreprepare.AllDelivered
              (absState codec cparams
                  (cNext crypto addr codec st (.local_ dest ctx l))).nodes
          · rw [ite_eq_left hc]
            apply (interpretDeadline_cases codec cparams _).2
            rintro ⟨h1', h2', -⟩
            rcases hc with hc | hc
            · rw [hstab', hc] at h1'; cases h1'
            · exact h2' hc
          · rw [ite_eq_right hc]
            simp only [not_or, Bool.not_eq_false] at hc
            exact hDP hc.1 hc.2
      ·
        obtain ⟨hsig, hpm, hsendQ⟩ := hQB hp
        have hLsend : LeaderHonest st.nodes →
            (cNext crypto addr codec st (.local_ dest ctx l)).nodes[leaderOf
              st.nodes]!.get!.send =
              st.nodes[leaderOf st.nodes]!.get!.send := by
          intro hLH
          rcases hsendQ _ hLH.1 hLH.2 with h | ⟨hr, hdl, -⟩
          · exact h.1
          · exact hnA.elim (fun h => absurd hr h) (fun h => absurd hdl h)
        have hLsdig : LeaderHonest st.nodes →
            (cNext crypto addr codec st (.local_ dest ctx l)).nodes[leaderOf
              st.nodes]!.get!.sdig =
              st.nodes[leaderOf st.nodes]!.get!.sdig := by
          intro hLH
          rcases hsendQ _ hLH.1 hLH.2 with h | ⟨hr, hdl, -⟩
          · exact h.2
          · exact hnA.elim (fun h => absurd hr h) (fun h => absurd hdl h)
        have hLHiff :
            LeaderHonest (cNext crypto addr codec st (.local_ dest ctx l)).nodes ↔
            LeaderHonest st.nodes := by
          simp only [LeaderHonest, hL', hlen']
          constructor
          · rintro ⟨a, b⟩; exact ⟨a, by rw [← hsome' _ a]; exact b⟩
          · rintro ⟨a, b⟩; exact ⟨a, by rw [hsome' _ a]; exact b⟩
        have hLSiff :
            LeaderSends (cNext crypto addr codec st (.local_ dest ctx l)).nodes ↔
            LeaderSends st.nodes := by
          simp only [LeaderSends]
          rw [hLHiff, hL']
          constructor
          · rintro ⟨a, b⟩; exact ⟨a, by rw [← hLsend a]; exact b⟩
          · rintro ⟨a, b⟩; exact ⟨a, by rw [hLsend a]; exact b⟩
        have hIS :
            interpretSend (cNext crypto addr codec st (.local_ dest ctx l)).nodes =
            interpretSend st.nodes := by
          by_cases hLH : LeaderHonest st.nodes
          · rw [interpretSend_honest hLH, interpretSend_honest (hLHiff.mpr hLH),
                hL', hLsend hLH]
          · rw [interpretSend_not_honest hLH,
              interpretSend_not_honest (fun h => hLH (hLHiff.mp h))]
        have hq : ¬ AbstractPreprepare.InterruptTransitionOk (leaderOf st.nodes)
            (decide (∃ n, HonestNode (absState codec cparams st).nodes
                (leaderOf st.nodes) n))
            (absState codec cparams st).extra
            ({ base := EnumeratedNetwork.Transition.local_ dest ctx l,
               abs := interpretTransition crypto addr codec cparams st
                 (.local_ dest ctx l) } :
              AbstractPreprepare.Transition Private Nonce) ∨
                ctx.interrupt () = .noop := by
          cases hi : ctx.interrupt () with
          | noop => exact Or.inr rfl
          | send val pay ocert =>
            left
            intro hITO
            simp only [AbstractPreprepare.InterruptTransitionOk] at hITO
            obtain ⟨hli, -, hdl, hsn, -⟩ := hITO
            have hLH : LeaderHonest st.nodes := ⟨hdl ▸ hd, hdl ▸ hs⟩
            by_cases hr : ctx.retire () = true
            · have hl3 : ∀ l' : EnumeratedNetwork.LocalTransition Nonce,
                  (match l' with | .interrupt => True | _ => False) →
                    (match l' with | .timeout time =>
                                      time ≤ st.sched.time | _ => True) := by
                intro l' h
                rcases l' with _ | _ | _
                · trivial
                · exact h.elim
                · trivial
              exact hnA.elim (fun h => h ⟨⟨hd, hs⟩, ⟨hd, hs, hl3 l hli⟩, hr⟩)
                (fun h => h hdl)
            · apply hp
              refine ⟨⟨hd, hs⟩, hr, hli, hdl, ?_, by rw [hi]; trivial⟩
              rw [hsd, interpretSend_honest hLH, ← hdl] at hsn
              cases hx : st.nodes[dest]!.get!.send with
              | none => rfl
              | some v => rw [hx] at hsn; cases hsn
        obtain ⟨e1, e2⟩ := hE3 hnA hq
        refine ⟨by rw [e1, hIS], ?_⟩
        rw [e2]
        have hstab' :
            (cNext crypto addr codec st (.local_ dest ctx l)).sched.stable =
            st.sched.stable := hloc.1
        by_cases hc1 : st.sched.stable = false ∨ AbstractPreprepare.AllDelivered
            (absState codec cparams
                (cNext crypto addr codec st (.local_ dest ctx l))).nodes
        · rw [ite_eq_left hc1]
          apply (interpretDeadline_cases codec cparams _).2
          rintro ⟨h1', h2', -⟩
          rcases hc1 with hc | hc
          · rw [hstab', hc] at h1'; cases h1'
          · exact h2' hc
        rw [ite_eq_right hc1]
        simp only [not_or, Bool.not_eq_false] at hc1
        by_cases hc2 : (interpretDeadline codec cparams st).isSome = true ∧
            ¬ RetireStep st (.local_ dest ctx l)
        · rw [ite_eq_left hc2]
          have hVC : ∀ n, HonestNode (absState codec cparams st).nodes dest n →
              AbstractPreprepare.ValidContextHelper
                (interpretSend st.nodes) ctx.unseal_ := by
            have h4' := h4
            simp only [AbstractPreprepare.ContextStep, absTransition, hf] at h4'
            exact fun n hn => (h4' n hn).2
          have hk := hQK ⟨hp, hc2.2⟩ ((forall_honest_iff _ _ _).1 hVC) hc2.1
          dsimp only at hk
          refine (deadline_quiet_keep codec cparams st _ hlen' hsome' hL' ?_ hpm
            ⟨hstab', hdelay⟩ hc2.1 hc1.2 hk)
          intro hLS
          exact ⟨hLSiff.mpr hLS, hLsend hLS.1, hLsdig hLS.1⟩
        rw [ite_eq_right hc2]
        have hQBd := deadline_quiet_bound crypto codec cparams st _ hinv'.2.2.2.1
          hlen' hsome' hL' hpm ⟨hloc.2, hdelay⟩
        dsimp only at hQBd
        by_cases hc3 : (interpretSend st.nodes).isSome = true
        · rw [ite_eq_left hc3]
          by_cases hD' : (interpretDeadline codec cparams
              (cNext crypto addr codec st (.local_ dest ctx l))).isSome = true
          · rw [ite_eq_left ⟨hD', hQBd hD'⟩]
          · rw [ite_eq_right (fun h => hD' h.1)]
            cases hx : interpretDeadline codec cparams
                (cNext crypto addr codec st (.local_ dest ctx l))
            · rfl
            · rw [hx] at hD'; exact absurd rfl hD'
        · rw [ite_eq_right hc3]
          have hnLS : ¬ LeaderSends st.nodes := by
            intro hLS
            apply hc3
            rw [interpretSend_honest hLS.1, dropCertificate_isSome']
            exact hLS.2
          rw [(interpretDeadline_cases codec cparams st).2
            (fun h => hnLS h.2.2.1), (interpretDeadline_cases codec cparams _).2
              (fun h => hnLS (hLSiff.mp h.2.2.1))]
  have hfin : (absState codec cparams
      (cNext crypto addr codec st (.local_ dest ctx l))).extra =
      { params := interpretParams
          (cNext crypto addr codec st (.local_ dest ctx l)).nodes,
        priv := interpretPrivate (cNext crypto addr codec st (.local_ dest ctx l)),
        send :=
          interpretSend (cNext crypto addr codec st (.local_ dest ctx l)).nodes,
        deadline := interpretDeadline codec cparams
          (cNext crypto addr codec st (.local_ dest ctx l)) } :=
    rfl
  rw [hfin, hpost.1, hpost.2, hIP, hEp]
  rfl

theorem invar_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st) :
    Invar crypto codec cparams (cNext crypto addr codec st tr) :=
  invar_nextBase crypto (addr := addr) codec cparams st tr h1 h2 hD

theorem reachable_tickOk {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State)
    (h : Invar crypto codec cparams st ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length) :
    AbstractPreprepare.TickOk (absState codec cparams st) := by
  intro hs
  obtain ⟨⟨-, -, -, -, hne⟩, heq⟩ :=
    interpretDeadline_isSome (codec := codec) (cparams := cparams) (st := st) hs
  show st.sched.time ≤ (interpretDeadline codec cparams st).get!
  rw [heq, Option.get!_some]
  obtain ⟨evt, he, -, hd, -, hc⟩ := (mem_times st _).mp (max_mem_le _ hne).1
  have := h.2.1 evt ⟨he, hd⟩
  rw [hc] at this
  exact this

theorem reachable_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (tr : PreprepareNetwork.Transition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st)
    (h4 : AbstractPreprepare.ContextStep (absState codec cparams st)
      (absTransition crypto addr codec cparams st tr)) :
    (absState codec cparams (cNext crypto addr codec st tr)).extra =
      (aNext crypto addr codec cparams st tr).extra ∧
    (absState codec cparams (cNext crypto addr codec st tr)).nodes =
      (aNext crypto addr codec cparams st tr).nodes := by
  refine ⟨?_, ?_⟩
  · by_cases hh : HonestStep st tr
    · exact extra_next_honest crypto (addr := addr) codec cparams st tr h1 h2 hD hh h4
    · exact extra_next_unseen crypto (addr := addr) codec cparams st tr h2 hh
  rw [(abs_nodes_next crypto (addr := addr) codec cparams st tr h1 h2 hD h4).1]
  have hbase :
      ∀ g, ∃ g', (absTransition crypto addr codec cparams st (.global g)).base =
      .global g' := by
    intro g
    simp only [absTransition, NetworkAbstraction.filterTransition]
    by_cases hT : ¬EnumeratedNetwork.TickOk st.sched st.nodes.length ∧
        (EnumeratedNetwork.Transition.global g : PreprepareNetwork.Transition Nonce) =
          EnumeratedNetwork.Transition.global EnumeratedNetwork.GlobalTransition.tick
    · rw [ite_eq_left hT]; exact ⟨_, rfl⟩
    · rw [ite_eq_right hT]; exact ⟨_, rfl⟩
  rcases tr with g | ⟨dest, ctx, l⟩
  · obtain ⟨g', hg'⟩ := hbase g
    simp only [aNext]
    generalize absTransition crypto addr codec cparams st (.global g) = atr at hg' ⊢
    rcases atr with ⟨base, abs⟩
    simp only at hg'
    subst hg'
    have hNN : ProofBuilder.nextNodes
        ((AbstractPreprepare.spec (Private := Private)
            (Message := PreprepareImplementation.Message)
            (Nonce := Nonce)).node' crypto codec (privateCall crypto))
        (absState codec cparams st) { base := .global g', abs := abs } =
        (absState codec cparams st).nodes := by
      apply List.ext_getElem!_option
      · simp [ProofBuilder.nextNodes]
      · intro i _
        rw [nextNodes_getElem!]
        cases (absState codec cparams st).nodes[i]! with
        | none => rfl
        | some v =>
          simp only [Option.map_some, AbstractPreprepare.spec,
              AbstractPreprepare.nextNode]
          rw [nextNodeHelper_other _ _ _ _ _ _ _ id]
    rw [hNN]
    simp only [ProofBuilder.next]
    split_ifs
    · rfl
    · rcases g' with _ | _ | _ <;> rfl
  · have hf : NetworkAbstraction.filterTransition st (.local_ dest ctx l) =
        .local_ dest ctx l := by simp [NetworkAbstraction.filterTransition]
    simp [aNext, ProofBuilder.next, absTransition, hf]

theorem task_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (atask : AbstractPreprepare.Task) (st : PreprepareNetwork.State)
    (tr : PreprepareNetwork.Transition Nonce) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto codec cparams st) (hD : NodesAtDir crypto addr st)
    (h3 : AbstractPreprepare.ContextStep (absState codec cparams st)
      (absTransition crypto addr codec cparams st tr)) :
    let st' := cNext crypto addr codec st tr
    let ast := absState codec cparams st
    let atr := absTransition crypto addr codec cparams st tr
    let m := measure_ crypto codec cparams atask st
    let m' := measure_ crypto codec cparams atask st'
    AbstractPreprepare.FairHelper crypto codec (privateCall crypto codec)
      atask ast atr ∨
    (¬ SimpleNetwork.Fair m.2 st tr ∧ m.1 = m'.1 ∧ m.2 = m'.2) := by
  dsimp only
  obtain ⟨-, hAlen, hAs, hAn, hAok⟩ := abs_leader codec cparams st
  obtain ⟨hlen', hsome', -, -, -, -, -, hL', -, -, -, -⟩ :=
      step_frame crypto (addr := addr) codec st tr
  have hm1 : ∀ s, (measure_ crypto codec cparams atask s).1 = 0 := by
    intro s; unfold measure_; split <;> rfl
  by_cases hF : AbstractPreprepare.FairHelper crypto codec
      (privateCall crypto codec) atask
      (absState codec cparams st) (absTransition crypto addr codec cparams st tr)
  · exact Or.inl hF
  right
  unfold AbstractPreprepare.FairHelper at hF
  rw [not_imp] at hF
  obtain ⟨⟨⟨dn, hdn, hdr0, -⟩, hLok, hsend, hdead, hctx⟩, hnc⟩ := hF
  obtain ⟨hdl, hds, hdg⟩ := honestNode_iff_get!.1 hdn
  have hdr : (absState codec cparams st).nodes[atask.dest]!.get!.recv.isNone =
      true := by rw [hdg]; exact hdr0
  rw [hAlen] at hdl
  rw [hAs _ hdl] at hds
  rw [hAn _ ⟨hdl, hds⟩] at hdr
  simp only [interpretNode, dropCertificate_isNone] at hdr
  obtain ⟨hLH, -⟩ := hAok.mp hLok
  have hLS : LeaderSends st.nodes := by
    refine ⟨hLH, ?_⟩
    have : (interpretSend st.nodes).isSome = true := hsend
    rwa [interpretSend_honest hLH, dropCertificate_isSome'] at this
  obtain ⟨⟨-, -, -, hATL, -⟩, -⟩ :=
    interpretDeadline_isSome (codec := codec) (cparams := cparams)
    (st := st) hdead
  have hmem : liveEvent codec st atask.dest ∈ st.sched.pendingm :=
    (hATL atask.dest ⟨hLS, hdl, hds⟩).resolve_right
      (by rw [Option.isSome_iff_ne_none, not_not]; exact
           Option.isNone_iff_eq_none.mp hdr)
  have hM : measure_ crypto codec cparams atask st =
      (0, .messageF (liveEvent codec st atask.dest)) := by
    simp only [measure_, hLS, ↓reduceIte]
  rw [hM]
  by_cases hFair :
      SimpleNetwork.Fair (.messageF (liveEvent codec st atask.dest)) st tr
  ·
    exfalso
    have hF' := hFair hmem
    rcases tr with g | ⟨d, c, _ | _ | ⟨created, src, msg, presigs⟩⟩
    · exact hF'
    · exact hF'
    · exact hF'
    obtain ⟨hd, hc, hsrc, hmsg, hps⟩ := hF'
    have hcons : consumed
        (EnumeratedNetwork.Transition.local_ d c (.message created src msg presigs) :
        PreprepareNetwork.Transition Nonce) =
          liveEvent codec st atask.dest := by
      simp only [consumed, hd, hc, hsrc, hmsg, hps]
    have hdd : d = atask.dest := hd
    subst hdd
    have hf : NetworkAbstraction.filterTransition st
        (.local_ atask.dest c (.message created src msg presigs)) =
        .local_ atask.dest c (.message created src msg presigs) := by
      simp [NetworkAbstraction.filterTransition]
    simp only [absTransition, hf] at hnc
    have hvc : AbstractPreprepare.ValidContextHelper
        (absState codec cparams st).extra.send c.unseal_ := by
      simp only [AbstractPreprepare.ContextStep, absTransition, hf] at h3
      exact (h3 _ (honestNode_iff_get!.2 ⟨by rw [hAlen]; exact hdl,
        by rw [hAs _ hdl]; exact hds, rfl⟩)).2
    have hA :=
      accepts_of_live crypto codec cparams st atask.dest c created src msg
      presigs h1 h2 hLS hdr hcons hvc
    have hAI := accepts_iff (addr := addr) crypto codec cparams st
      (.local_ atask.dest c (.message created src msg presigs)) h1 h2 ⟨hdl, hds⟩
    dsimp only at hAI
    obtain ⟨-, -, -, hMTO, -⟩ := hAI
    simp only [absTransition, hf] at hMTO
    have := hMTO.mpr hA
    simp only [AbstractPreprepare.MessageTransitionOk, decide_eq_true hLok]
        at this
    exact hnc ⟨trivial, fun node hn => by
      obtain ⟨-, -, e⟩ := honestNode_iff_get!.1 hn
      rw [← e]; exact this⟩
  refine ⟨hFair, by rw [hm1], ?_⟩
  have hnp : ¬ Proposing st tr := by
    intro hp
    rcases tr with g | ⟨d, c, l⟩
    · exact hp.1
    have hsn := hp.2.2.2.2.1
    have hss := hLS.2
    rw [← hp.2.2.2.1] at hss
    rw [Option.isNone_iff_eq_none] at hsn
    rw [hsn] at hss
    cases hss
  have hnr : ¬ RetireStep st tr := by
    rintro ⟨hh, -, hr⟩
    rcases tr with g | ⟨d, c, l⟩
    · exact hh
    have hf : NetworkAbstraction.filterTransition st (.local_ d c l) =
        .local_ d c l := by simp [NetworkAbstraction.filterTransition]
    simp only [absTransition, hf] at hctx
    exact (hctx (honestNode_iff_guard.2 (by rw [hAlen, hAs _ hh.1]; exact hh)))
        hr
  obtain ⟨-, hpm, hsendQ⟩ := quiet_base crypto (addr := addr) codec cparams st tr h2 hD hnp
  have hLsend : (cNext crypto addr codec st tr).nodes[leaderOf st.nodes]!.get!.send =
      st.nodes[leaderOf st.nodes]!.get!.send := by
    rcases hsendQ _ hLH.1 hLH.2 with h | ⟨hr, -, -⟩
    · exact h.1
    · exact absurd hr hnr
  have hLsdig : (cNext crypto addr codec st tr).nodes[leaderOf st.nodes]!.get!.sdig =
      st.nodes[leaderOf st.nodes]!.get!.sdig := by
    rcases hsendQ _ hLH.1 hLH.2 with h | ⟨hr, -, -⟩
    · exact h.2
    · exact absurd hr hnr
  have hLS' : LeaderSends (cNext crypto addr codec st tr).nodes :=
    ⟨⟨by rw [hL', hlen']; exact hLH.1, by
          rw [hL', hsome' _ hLH.1]; exact hLH.2⟩,
      by rw [hL', hLsend]; exact hLS.2⟩
  have hmsg : leaderMsg codec (cNext crypto addr codec st tr).nodes =
      leaderMsg codec st.nodes := by simp only [leaderMsg, hL', hLsend]
  have hsg : leaderSig (cNext crypto addr codec st tr).nodes =
      leaderSig st.nodes := by simp only [leaderSig, hL', hLsdig]
  have hmem' : liveEvent codec st atask.dest ∈
      (cNext crypto addr codec st tr).sched.pendingm := by
    rcases tr with g | ⟨d, c, l⟩
    · rw [cNext_global]
      rcases g with _ | _ | _
      · exact hmem
      · by_cases ht : EnumeratedNetwork.TickOk st.sched st.nodes.length
        · simp only [ht, ↓reduceIte]; exact hmem
        · simp only [ht, ↓reduceIte]; exact hmem
      · exact hmem
    have hsh : liveEvent codec st atask.dest ∈ (EnumeratedNetwork.schedHandle st.sched
        (EnumeratedNetwork.Transition.local_ d c l : PreprepareNetwork.Transition
            Nonce)).pendingm := by
      obtain ⟨-, -, -, -, -, hHm, hHn⟩ := schedHandle_facts st.sched
        (EnumeratedNetwork.Transition.local_ d c l : PreprepareNetwork.Transition Nonce)
      rcases l with _ | _ | ⟨created, src, msg, presigs⟩
      · rw [hHn (fun h => h)]; exact hmem
      · rw [hHn (fun h => h)]; exact hmem
      rw [hHm trivial]
      refine Finset.mem_sdiff.mpr ⟨hmem, fun hc => hFair ?_⟩
      rw [Finset.mem_singleton] at hc
      have e1 := congrArg EnumeratedNetwork.MessageEvent.dest hc
      have e2 := congrArg EnumeratedNetwork.MessageEvent.created hc
      have e3 := congrArg EnumeratedNetwork.MessageEvent.src hc
      have e4 := congrArg EnumeratedNetwork.MessageEvent.msg hc
      have e5 := congrArg EnumeratedNetwork.MessageEvent.sigs hc
      simp only [consumed] at e1 e2 e3 e4 e5
      exact fun _ => ⟨e1.symm, e2.symm, e3.symm, e4.symm, e5.symm⟩
    by_cases hh : HonestStep st (.local_ d c l)
    · have hLSt := local_step crypto (addr := addr) codec cparams st (.local_ d c l) h2 hD hh
      dsimp only at hLSt
      obtain ⟨-, -, hnok, hquiet, -, -⟩ := hLSt
      by_cases hok : EnumeratedNetwork.TransitionOk st
          (EnumeratedNetwork.Transition.local_ d c l : PreprepareNetwork.Transition Nonce)
      · rw [(hquiet ⟨hok, hnp⟩).1]; exact hsh
      · rw [hnok hok]; exact hmem
    · rw [cNext_local, ite_eq_right (fun h => hh ⟨h.1, h.2.1⟩)]
      exact hsh
  have hmax : Set_.max_ (times st) ∈ times (cNext crypto addr codec st tr) :=
    (mem_times _ _).mpr ⟨_, hmem', hL'.symm, by rw [hlen']; exact hdl,
      by show (cNext crypto addr codec st tr).nodes[atask.dest]!.isSome = true
         rw [hsome' _ hdl]; exact hds, rfl⟩
  have hkept := max_kept (times st) (times (cNext crypto addr codec st tr))
    ⟨times_mono hlen' hsome' hL' hpm, hmax⟩
  simp only [measure_, hLS', ↓reduceIte, liveEvent, hkept, hmsg, hsg, hL']

theorem acceptMessage_iff {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (unseal_ : PreprepareAPI.UnsealQ) (b : Bool)
    (hb : b = true → LeaderHonest st.nodes ∧
      ¬ RetiredOf codec st (leaderOf st.nodes)
        st.nodes[leaderOf st.nodes]!.get!)
    (id : Nat) (n : PNode) (hn : st.nodes[id]! = some n) (evt : Event) :
    AbstractPreprepare.AcceptMessage codec unseal_ (privateCall crypto codec)
        (interpretExtra codec cparams st) b
          (interpretNode codec cparams st id n) id evt ↔
      (PreprepareImplementation.checkSendableMessage codec n
        { sys := { sign := EnumeratedNetwork.sign,
                   verify :=
                     EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes st.nodes)
                     st.sched.signed, hash := crypto.hash },
          evt := evt } unseal_ ()).isSome = true := by
  have hid := lt_of_getElem!_some hn
  have hL := leader_of_nodeInvar (nodeInvar_of h2 hid (by rw [hn]; rfl))
  rw [hn, Option.get!_some] at hL
  have hacc : PrivateAccept crypto codec unseal_ (interpretPrivate st) id evt ↔
      (PreprepareImplementation.checkSendableMessage codec n
        { sys := { sign := EnumeratedNetwork.sign,
                   verify :=
                     EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes st.nodes)
                     st.sched.signed, hash := crypto.hash },
          evt := evt } unseal_ ()).isSome = true := by
    simp only [PrivateAccept, PrivateAcceptHelper, interpretPrivate, hn,
      Option.isSome_some, Option.get!_some]
    constructor
    · rintro ⟨-, -, -, h⟩; exact h
    · intro h
      obtain ⟨msg, sigs, he, -⟩ :=
          (check_sendable_isSome_iff codec n _ unseal_).mp h
      simp only at he
      exact ⟨by rw [he]; trivial, hid, trivial, h⟩
  rw [← hacc]
  constructor
  · intro h
    simp only [AbstractPreprepare.AcceptMessage] at h
    split at h
    · exact h.2.1
    · exact h.elim
  · intro h
    have h' := hacc.mp h
    obtain ⟨msg, sigs, he, hr, hl, hd, hv, hu⟩ :=
        (check_sendable_isSome_iff codec n _ unseal_).mp h'
    simp only at he
    subst he
    have hdec : (privateCall crypto codec).decode msg =
        some (PreprepareImplementation.decodePay codec msg).get! := by
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hd
      simp [privateCall, privateDecode, hp]
    simp only [AbstractPreprepare.AcceptMessage, hdec, decodePay_isSome hd,
      Option.isSome_some, Option.get!_some, true_and]
    refine ⟨h, hu, by simp [interpretNode, hr, dropCertificate], fun hbt => ?_⟩
    obtain ⟨hLH, hnr⟩ := hb hbt
    simp only [hL] at hv
    have henv := ((verify_iff crypto st.nodes st.sched.signed _ _ _).mp
          ((EnumeratedNetwork.nodeVerify_eq_true_iff _ _ _ _ _ _).mp hv).2).2 hLH.2
    obtain ⟨hLS, hpay⟩ := signedBy_leader crypto codec st _ h1 (fun h => (h2.1 h).2)
      hLH hnr henv
    have hsend : (interpretExtra codec cparams st).send =
        dropCertificate st.nodes[leaderOf st.nodes]!.get!.send :=
          interpretSend_honest hLH
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hLS.2
    rw [hsend, hpay, hv']
    simp [dropCertificate]

theorem queryValid_state {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (id : NodeID) (evt : Event)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let vx := AbstractPreprepare.spec (Private := Private)
     (Message := PreprepareImplementation.Message) (Nonce := Nonce)
    let input : ProgramQuery.Input LazySignature :=
      { sys := { sign := EnumeratedNetwork.sign,
                 verify := EnumeratedNetwork.verifyKey crypto
                   (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed, hash := crypto.hash },
        evt := evt }
    (vx.Qyp crypto codec (privateCall crypto))
      (absState codec cparams st) id evt
      (PreprepareImplementation.interface codec st.nodes[id]!.get! input) := by
  dsimp only
  obtain ⟨hid, hs⟩ := h3
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨hAL, hAlen, hAs, hAn, hAok⟩ := abs_leader codec cparams st
  have hL := leader_of_nodeInvar (nodeInvar_of h2 hid hs)
  rw [hn, Option.get!_some] at hL ⊢
  have hdir := hD id n (honestNode_iff_getElem!.2 hn)
  have hin : ProgramQuery.Input.atNodes n.params.dir
      ({ sys := { sign := EnumeratedNetwork.sign,
                  verify := EnumeratedNetwork.verifyKey crypto
                    (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed, hash := crypto.hash },
         evt := evt } : ProgramQuery.Input LazySignature) =
      { sys := { sign := EnumeratedNetwork.sign,
                 verify := EnumeratedNetwork.nodeVerify crypto
                   (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed, hash := crypto.hash },
        evt := evt } := by
    simp only [ProgramQuery.Input.atNodes, ProgramQuery.Cryptography.atNodes]
    rw [EnumeratedNetwork.verifier_verifyKey crypto _ _ _ hdir.1.symm
      (by rw [hdir.2]; simp [EnumeratedNetwork.honestNodes])]
  simp only [PreprepareImplementation.interface, hin]
  refine ⟨fun unseal_ => ?_, ?_, privateAccept_equivalence crypto codec⟩
  · simp only [AbstractPreprepare.NowSendableMessageOkAt]
    have han : (absState codec cparams st).nodes[id]!.get! =
        interpretNode codec cparams st id n := by rw [hAn id ⟨hid, hs⟩, hn]; rfl
    have hacc := acceptMessage_iff crypto codec cparams st h1 h2 unseal_
      (decide (∃ n, HonestNode (absState codec cparams st).nodes
          (AbstractPreprepare.leader (absState codec cparams st)) n ∧
            n.retired = false))
      (by
        intro h
        rw [decide_eq_true_eq] at h
        exact hAok.mp h)
      id n hn evt
    have hq : (PreprepareImplementation.interfaceHelper codec n
        { sys := { sign := EnumeratedNetwork.sign,
                   verify :=
                     EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes st.nodes)
                     st.sched.signed, hash := crypto.hash },
          evt := evt }).nowSendableMessage unseal_ () =
        PreprepareImplementation.checkSendableMessage codec n
          { sys := { sign := EnumeratedNetwork.sign,
                     verify :=
                       EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes st.nodes)
                       st.sched.signed, hash := crypto.hash },
            evt := evt } unseal_ () := rfl
    have hh : HonestNode (absState codec cparams st).nodes id
        (interpretNode codec cparams st id n) := honestNode_iff_get!.2
        ⟨by rw [hAlen]; exact hid, by rw [hAs _ hid]; exact hs, han⟩
    rw [hq, honestNode_exists_and hh]
    refine ⟨?_, fun hsm => ?_⟩
    · exact hacc.symm
    · obtain ⟨msg, sigs, he, -, -, hd, -, -⟩ :=
          (check_sendable_isSome_iff codec n _ unseal_).mp hsm
      simp only at he
      rw [check_sendable_get codec n _ unseal_ msg sigs he hsm]
      subst he
      simp [privateCall, privateDecode, hd]
  · show AbstractPreprepare.leader _ = PreprepareImplementation.leader n
    rw [hAL, hL]

theorem initNodes_getElem! (cparams : List (Option PreprepareAPI.Parameters))
    (i : Nat) : (EnumeratedNetwork.initNodes PreprepareImplementation.init cparams)[i]! =
      Option.map PreprepareImplementation.init cparams[i]! := by
  by_cases hi : i < cparams.length
  · rw [getElem!_pos _ i (by simpa [EnumeratedNetwork.initNodes] using hi),
        getElem!_pos _ i hi]
    simp only [EnumeratedNetwork.initNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [getElem!_neg _ i (by simpa [EnumeratedNetwork.initNodes] using hi),
        getElem!_neg _ i hi]
    rfl

theorem honestNodes_getElem (nodes : List (Option PNode)) (i : Nat)
    (h : i < (honestNodes nodes).length) :
    (honestNodes nodes)[i] = (nodes[i]!).isSome := by
  have hi : i < nodes.length := by rw [honestNodes_spec nodes]; exact h
  simp only [honestNodes, Dafny.Seq.getElem_gen]
  rw [getElem!_pos nodes i hi]; rfl

theorem interpretParams_first (nodes : List (Option PNode))
    (h : ∃ i, i < nodes.length ∧ (nodes[i]!).isSome = true) :
    ∃ (i1 : Nat) (n1 : PNode), nodes[i1]! = some n1 ∧ interpretParams nodes =
        { leader0 := n1.params.leader0, view := n1.params.view } := by
  obtain ⟨i0, hi0, hs0⟩ := h
  have hlen := honestNodes_spec nodes
  have hf := SeqUtil.find_spec (honestNodes nodes)
  have hlt : SeqUtil.find (honestNodes nodes) < nodes.length := by
    by_contra hc
    have hle : i0 < SeqUtil.find (honestNodes nodes) := by omega
    have := SeqUtil.find_at (honestNodes nodes) i0 hle
    rw [honestNodes_getElem] at this
    rw [hs0] at this; cases this
  have hs1 := hf.2 (by omega)
  rw [honestNodes_getElem] at hs1
  obtain ⟨n1, hn1⟩ := Option.isSome_iff_exists.mp hs1
  refine ⟨_, n1, hn1, ?_⟩
  simp only [interpretParams]
  rw [ite_eq_left ⟨hlt, hs1⟩, hn1]
  rfl

def ParamsFull (params : List (Option PreprepareAPI.Parameters)) : Prop :=
  ∃ id : Nat, id < params.length ∧ params[id]!.isSome = true ∧
    ProofBuilder.Params.ParamsInitFull PreprepareAPI.Parameters.size
      PreprepareAPI.Parameters.id
      (fun p q => p.toPublicParameters = q.toPublicParameters) params
        params[id]!.get!

theorem ParamsFull.of_agree {params : List (Option PreprepareAPI.Parameters)}
    (h : ProofBuilder.Params.Agree
      (fun p : PreprepareAPI.Parameters => p.toPublicParameters) params)
    (hI : PreprepareImplementation.implParamsOk params) :
      ParamsFull params := by
  obtain ⟨pub, hpub⟩ := h
  obtain ⟨hid, i0, p0, h0⟩ := hI
  have e := honestNode_iff_getElem!.1 h0
  refine ⟨i0, h0.lt, by simp [e], ?_⟩
  rw [e, Option.get!_some]
  intro i p hp
  exact ⟨(hpub i p hp).trans (hpub i0 p0 h0).symm, (hid i p hp).1,
      (hid i p hp).2⟩

theorem init_ok {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters))
    (st : PreprepareNetwork.State) (hok : ParamsFull cparams)
    (hinit : EnumeratedNetwork.Init PreprepareImplementation.init cparams st) :
    Invar crypto codec cparams st ∧ ProofBuilder.Params.PublicAt
        (fun p : PreprepareAPI.Parameters => p.toPublicParameters)
        (interpretParams st.nodes) cparams ∧
      AbstractPreprepare.Init (ProofBuilder.interpretStateExtra codec cparams
        interpretExtra interpretNode st) := by
  obtain ⟨⟨-, hsig, hpm, -⟩, hnodes⟩ := hinit
  have hsig' : st.sched.signed = ∅ := Finset.card_eq_zero.mp hsig
  have hpm' : st.sched.pendingm = ∅ := Finset.card_eq_zero.mp hpm
  have hget : ∀ i : Nat, st.nodes[i]! = Option.map PreprepareImplementation.init
      cparams[i]! := by intro i; rw [hnodes, initNodes_getElem!]
  have hlen : st.nodes.length =
      cparams.length := by rw [hnodes]; simp [EnumeratedNetwork.initNodes]
  obtain ⟨i0, hi0, hs0, hpi⟩ := hok
  have hex : ∃ i, i < st.nodes.length ∧ (st.nodes[i]!).isSome = true :=
    ⟨i0, by omega, by rw [hget]; simpa using hs0⟩
  obtain ⟨i1, n1, hn1, hip⟩ := interpretParams_first st.nodes hex
  have hpar : ∀ (i : Nat) (n : PNode), st.nodes[i]! = some n →
      n.params.leader0 = (interpretParams st.nodes).leader0 ∧
      n.params.view = (interpretParams st.nodes).view ∧
      n.params.size = st.nodes.length ∧ n.params.id = i := by
    have key : ∀ (i : Nat) (n : PNode), st.nodes[i]! = some n →
        n.params.leader0 = (cparams[i0]!).get!.leader0 ∧
          n.params.view = (cparams[i0]!).get!.view ∧
        n.params.size = st.nodes.length ∧ n.params.id = i := by
      intro i n hn
      rw [hget] at hn
      cases hp : cparams[i]! with
      | none => rw [hp] at hn; cases hn
      | some p =>
        rw [hp] at hn; cases hn
        have hi : i < cparams.length := by
          by_contra hc; rw [getElem!_neg _ i hc] at hp; cases hp
        obtain ⟨hpub, h3, h4⟩ := hpi.get i ⟨hi, by rw [hp]; rfl⟩
        have h1 := congrArg PreprepareAPI.PublicParameters.leader0 hpub
        have h2 := congrArg PreprepareAPI.PublicParameters.view hpub
        rw [hp] at h1 h2 h3 h4
        exact ⟨h1, h2, by rw [hlen]; exact h3, h4⟩
    intro i n hn
    obtain ⟨a1, a2, a3, a4⟩ := key i n hn
    obtain ⟨b1, b2, -, -⟩ := key i1 n1 hn1
    rw [hip]
    exact ⟨by rw [a1, b1], by rw [a2, b2], a3, a4⟩
  have hrecv : ∀ (i : Nat) (n : PNode), st.nodes[i]! = some n → n.recv = none ∧
      n.send = none := by
    intro i n hn
    rw [hget] at hn
    cases hp : cparams[i]! with
    | none => rw [hp] at hn; cases hn
    | some p => rw [hp] at hn; cases hn; exact ⟨rfl, rfl⟩
  have hnLS : ¬ LeaderSends st.nodes := by
    rintro ⟨⟨-, hs⟩, hss⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    rw [hn, Option.get!_some, (hrecv _ n hn).2] at hss; cases hss
  have hnret : ∀ i n, ¬ RetiredOf codec st i n := by
    rintro i n ⟨msg, hm, -⟩; rw [hsig'] at hm; simp at hm
  have hsend : interpretSend st.nodes = none := by
    by_cases hLH : LeaderHonest st.nodes
    · rw [interpretSend_honest hLH]
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hLH.2
      rw [hn, Option.get!_some, (hrecv _ n hn).2]; rfl
    · exact interpretSend_not_honest hLH
  refine ⟨⟨fun h => absurd h hnLS, fun h => absurd hpm' h, ?_, ?_, hex⟩, ?_, ?_⟩
  · rintro i ⟨hi, hs⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨h1, h2, h3, h4⟩ := hpar i n hn
    rw [hn, Option.get!_some]
    exact ⟨h1, h2, h3, h4, fun _ => by rw [(hrecv i n hn).2]; rfl⟩
  · rintro mevt ⟨hm, -⟩; rw [hpm'] at hm; simp at hm
  · intro i p hp
    have hi : i < cparams.length := hp.lt
    have hpx : cparams[i]! = some p := honestNode_iff_getElem!.1 hp
    have hn : st.nodes[i]! = some (PreprepareImplementation.init p) := by
      rw [hget, hpx]; rfl
    obtain ⟨h1, h2, -, -⟩ := hpar i _ hn
    simp only [PreprepareImplementation.init] at h1 h2
    exact PreprepareAPI.PublicParameters.ext h1 h2
  · refine
        ⟨?_, ?_, by show (interpretSend st.nodes).isNone = true; rw
                     [hsend]; rfl, ?_⟩
    · intro i node hnode
      simp only [ProofBuilder.interpretStateExtra] at hnode
      rw [honestNode_iff_getElem!, interpretNodes_getElem!] at hnode
      cases hn : st.nodes[i]! with
      | none => rw [hn] at hnode; cases hnode
      | some n =>
        rw [hn] at hnode
        cases hnode
        simp [interpretNode, (hrecv i n hn).1, dropCertificate, hnret]
    · obtain ⟨i, hi, hs⟩ := hex
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
      refine ⟨i, interpretNode codec cparams st i n, ?_⟩
      simp only [ProofBuilder.interpretStateExtra]
      rw [honestNode_iff_getElem!, interpretNodes_getElem!, hn]
      rfl
    · show (interpretDeadline codec cparams st).isNone = true
      rw [(interpretDeadline_cases codec cparams st).2 (fun h => hnLS h.2.2.1)]
      rfl

noncomputable def refinementP {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) : Route Nonce :=
  { refinement crypto addr with
    Invar := fun codec params st =>
      Invar crypto codec params st ∧ NodesAtDir crypto addr st }

theorem reachable {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (cparams : List (Option PreprepareAPI.Parameters)) :
    ProofBuilder.Params.Agree
      (fun p : PreprepareAPI.Parameters => p.toPublicParameters) cparams ∧
      Codec.Invertible codec →
      PreprepareImplementation.implParamsOkAt (crypto.directory addr) cparams →
      AbstractPreprepare.Reachable crypto addr codec (privateCall crypto) cparams
        (refinementP crypto addr) (PreprepareImplementation.program (Env := Buffer)
          (LazySig := LazySignature))
        (PreprepareImplementation.interface (LazySig := LazySignature)) := by
  rintro ⟨hag, hcodec⟩ ⟨hI, hdir⟩
  have hok := ParamsFull.of_agree hag hI
  have hDinit : ∀ st : PreprepareNetwork.State,
      EnumeratedNetwork.Init PreprepareImplementation.init cparams st →
      NodesAtDir crypto addr st := fun st hinit =>
    EnumeratedNetwork.NodesAtDirectory.init (dirOf := fun n : PNode => n.params.dir) hdir
      (fun i p hp => (hI.1 i p hp).1)
      (fun _ => rfl) st hinit.2
  have hDnext : ∀ st tr, NodesAtDir crypto addr st →
      NodesAtDir crypto addr (cNext crypto addr codec st tr) := fun st tr hD =>
    EnumeratedNetwork.NodesAtDirectory.nextState _ (fun n input => by
      simp only [PreprepareImplementation.program,
        PreprepareImplementation.handle, handle_params]) hD tr
  have htrans : ProofBuilder.ReducedConditionsTransition crypto addr codec cparams
      (refinementP crypto addr).refst (refinementP crypto addr).refn
      (refinementP crypto addr).reftr (refinementP crypto addr).Invar
      (PreprepareImplementation.program (Env := Buffer)
          (LazySig := LazySignature))
      (AbstractPreprepare.spec (Private := Private)
          (Message := PreprepareImplementation.Message) (Nonce := Nonce)).Tickp
      ((AbstractPreprepare.spec (Private := Private)
          (Message := PreprepareImplementation.Message) (Nonce := Nonce)).extra'
          crypto codec (privateCall crypto))
      ((AbstractPreprepare.spec (Private := Private)
          (Message := PreprepareImplementation.Message) (Nonce := Nonce)).node'
          crypto codec (privateCall crypto))
            AbstractPreprepare.ContextStep := by
    intro st tr ⟨⟨hinv, hD⟩, hcs⟩
    have h := reachable_next crypto (addr := addr) codec cparams st tr hcodec hinv hD hcs
    exact ⟨⟨invar_next crypto (addr := addr) codec cparams st tr hcodec hinv hD,
      hDnext st tr hD⟩, h.1, h.2⟩
  refine ⟨Orders.nat_spec, ⟨?_, ?_⟩, ?_, programHandleValid crypto codec hcodec, ?_,
      ?_, htrans, ?_, ?_⟩
  ·
    intro qy qy'
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun u u' hu => (h1 u' u (fun pay => (hu pay).symm)).symm, h2.symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun u u' hu => (h1 u' u (fun pay => (hu pay).symm)).symm, h2.symm⟩
  ·
    rintro qy qy' qy'' ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨fun u u' hu => (h1 u u' hu).trans (h3 u' u' (fun _ => rfl)),
        h2.trans h4⟩
  ·
    intro ast id evt qy qy' ⟨h1, h2⟩
    simp only [AbstractPreprepare.spec, AbstractPreprepare.QueryValid,
      AbstractPreprepare.QueryValidHelper,
        AbstractPreprepare.NowSendableMessageOk,
      AbstractPreprepare.CurrentLeaderOk]
    have hq : ∀ u, qy.nowSendableMessage u () = qy'.nowSendableMessage u () :=
      fun u => h1 u u (fun _ => rfl)
    simp only [hq, h2]
  · intro st
    refine ⟨fun h => reachable_tickOk crypto codec cparams st ⟨h.1.1, h.2⟩,
      fun hinit => ?_⟩
    have h := init_ok crypto codec cparams st hok hinit
    exact ⟨⟨h.1, hDinit st hinit⟩, h.2.1, h.2.2⟩
  · intro st id evt ⟨hinit, hid, hs⟩
    have hinv := (init_ok crypto codec cparams st hok hinit).1
    have := queryValid_state crypto (addr := addr) codec cparams st id evt hcodec hinv
          (hDinit st hinit) ⟨hid, hs⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    have hget : st.nodes[id]!.get hs = st.nodes[id]!.get! := by simp [hn]
    simp only [hget, EnumeratedNetwork.procedures]
    exact this
  · intro st tr id evt ⟨⟨hinv, hD⟩, hid, hs, _⟩ _
    have hinv' := invar_next crypto (addr := addr) codec cparams st tr hcodec hinv hD
    obtain ⟨hlen', hsome', -⟩ := step_frame crypto (addr := addr) codec st tr
    have hs' := hsome' id hid
    rw [hs] at hs'
    obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hs'
    have hQ :=
      queryValid_state crypto (addr := addr) codec cparams (cNext crypto addr codec st tr) id
      evt hcodec hinv' (hDnext st tr hD) ⟨by rw [hlen']; exact hid, hs'⟩
    dsimp only at hQ
    rw [hn', Option.get!_some] at hQ
    have hh : EnumeratedNetwork.honestNodes st.nodes =
        EnumeratedNetwork.honestNodes (cNext crypto addr codec st tr).nodes :=
      ((step_frame crypto (addr := addr) codec st tr).2.2.2.2.2.1).symm
    simp only [EnumeratedNetwork.procedures]
    have hn'' : (EnumeratedNetwork.nextState crypto
        addr ((PreprepareImplementation.program (Env := Buffer)
          (LazySig := LazySignature)).handle codec) st tr).nodes[id]! =
            some n' := hn'
    have hh' : EnumeratedNetwork.honestNodes st.nodes =
        EnumeratedNetwork.honestNodes (EnumeratedNetwork.nextState crypto
        addr ((PreprepareImplementation.program (Env := Buffer)
          (LazySig := LazySignature)).handle codec) st tr).nodes := hh
    rw [hn'']
    simp only
    rw [hh']
    exact hQ
  · intro atask st tr ⟨⟨hinv, hD⟩, hcs⟩
    have h := task_next crypto (addr := addr) codec cparams atask st tr hcodec hinv hD hcs
    dsimp only at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

theorem codec_invertible :
    Codec.Invertible PreprepareImplementation.messageCodec := by
  intro x
  cases x <;> simp [Codec.invertibleFor, PreprepareImplementation.messageCodec,
    PreprepareImplementation.encodeMessage,
      PreprepareImplementation.decodeMessage]

noncomputable def proof {Nonce : Type} :
    ProofBuilder.Leaf PreprepareImplementation.Node Nonce Nat
          (AbstractPreprepare.sig
          (Codec.Bytes PreprepareImplementation.Message →
          AbstractPreprepare.PrivateCall Private) Private
            PreprepareImplementation.Message) :=
  { prog := PreprepareImplementation.leaf,
    spec := AbstractPreprepare.proofSpec,
    priv := privateCall,
    rte := refinementP,
    ImplParamsOk := PreprepareImplementation.implParamsOkAt,
    ContextStep := AbstractPreprepare.contextStep }

theorem proof_ok {Nonce : Type} :
    ProofBuilder.LeafOk (proof (Nonce := Nonce)) := by
  refine ⟨codec_invertible, ?_, ?_, ?_⟩
  · intro codec params input he
    simp only [ProofBuilder.networkProgram, proof,
      PreprepareImplementation.leaf,
      PreprepareImplementation.handle, PreprepareImplementation.handleHelper,
      PreprepareImplementation.handleActive, Runtime.Input.atNodes]
    rcases hev : input.evt with _ | t | _ <;> simp only [hev] at he
    by_cases hr : input.ctx.retire () = true
    · simp only [hr, ↓reduceIte]; rfl
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
  · intro params node h
    simpa [ProofBuilder.networkProgram, proof, PreprepareImplementation.leaf,
      PreprepareImplementation.empty] using h
  · intro crypto addr codec params hI hok
    exact reachable crypto (addr := addr) codec params hok hI

theorem proof_from {Nonce : Type} :
    ProofBuilderImplementation.LeafFrom ProofBuilder.Params.UIE
      (proof (Nonce := Nonce)) :=
  ⟨proof_ok, fun _ _ h => PreprepareImplementation.implParamsOk_of_uie h⟩

end PreprepareRemoveNetwork
