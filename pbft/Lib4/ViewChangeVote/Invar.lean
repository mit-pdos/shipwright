import Lib4.ViewChangeVote.Interpret

open Runtime (NodeID)
open ProtocolDefinitions (ViewValue)
open EnumeratedNetwork (Cryptosystem LazySignature)
open Classical

namespace ViewChangeRemoveNetwork

def NodeNoSupermajority
    (node : ViewChangeVoteImplementation.Node LazySignature) : Prop :=
  ¬ Quorum.supermajority node.params.size node.voters.length

noncomputable def NodeVotersInvar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (st : ViewChangeNetwork.State) (votes : Dafny.Map NodeID
      (ViewChangeVoteImplementation.Record × ViewValue))
    (voters : List (NodeID × ViewChangeVoteImplementation.Record)) : Prop :=
  ∀ i : Nat, i < voters.length →
    let honest := EnumeratedNetwork.honestNodes st.nodes
    let verify := EnumeratedNetwork.verify crypto honest st.sched.signed
    let src := voters[i]!.1
    let raw := voters[i]!.2.raw
    let sig := voters[i]!.2.sig
    verify src raw sig () ∧
    src < st.nodes.length ∧
    (codec.dec raw).isSome ∧
    (match codec.dec raw with
     | some (.rawVote pcert) =>
       (voters[i]!.2.pcert = pcert) ∧
       src ∈ votes ∧
       (votes.get! src).1.pcert = pcert ∧
       (pcert.isNone → (votes.get! src).2.isNone)
     | _ => False)

noncomputable def NodeVotersCollectionInvar {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (st : ViewChangeNetwork.State) (votes : Dafny.Map NodeID
      (ViewChangeVoteImplementation.Record × ViewValue))
    (voters : List (NodeID × ViewChangeVoteImplementation.Record)) : Prop :=
  ViewChangeVoteImplementation.voterIDs voters = votes.keys ∧
  Partition.count (voterPartition st.nodes.length voters) = voters.length ∧
  NodeVotersInvar crypto codec st votes voters

noncomputable def NodeInvar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (st : ViewChangeNetwork.State) (id : NodeID)
    (node : ViewChangeVoteImplementation.Node LazySignature) : Prop :=
  let params := interpretParams st.nodes
  let duration := ProtocolDefinitions.duration node.params.duration0
    node.params.size node.params.view

  node.params.duration0 = params.duration0 ∧
  node.params.view = params.view ∧
  node.params.size = st.nodes.length ∧
  node.params.id = id ∧
  (node.vproof.isNone → node.start = node.time) ∧
  (node.vproof.isNone → node.votes.size = 0) ∧
  (node.cert.isNone → NodeNoSupermajority node) ∧

  (node.send.isSome →
    ({ src := id, msg := codec.enc (rawVote node.send.get!) } :
      EnumeratedNetwork.Envelope) ∈ st.sched.signed) ∧
  (node.send.isSome → node.vproof.isSome) ∧
  (node.send.isSome = true ↔ ((node.start + duration < node.time) ∨
      Quorum.superminority node.params.size node.voters.length)) ∧

  (node.start ≤ node.time) ∧
  (node.start < node.time → node.vproof.isSome) ∧

  (id ∉ st.sched.donet → node.time = 0) ∧
  (node.vproof.isSome ∧ id ∈ st.sched.donet → node.time =
      st.sched.donet.get! id) ∧
  (node.vproof.isSome ∧ node.time > 0 →
    id ∈ st.sched.donet ∧ node.time = st.sched.donet.get! id) ∧
  (node.vproof.isSome ∧ node.time = 0 → id ∉ st.sched.donet ∨
      st.sched.donet.get! id = 0) ∧

  (node.vproof.isNone → node.time = 0) ∧

  (node.vproof.isNone → node.sent = node.time) ∧
  (node.send.isNone → node.sent = node.start) ∧
  (node.sent ≤ node.time) ∧
  (node.time ≤ node.sent + duration) ∧

  NodeVotersCollectionInvar crypto codec st node.votes node.voters

noncomputable def NodesInvar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (st : ViewChangeNetwork.State) : Prop :=
  ∀ id : Nat, id < st.nodes.length ∧ st.nodes[id]!.isSome →
    NodeInvar crypto codec st id st.nodes[id]!.get!

def SignedEnvelopeInvar
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (st : ViewChangeNetwork.State) (env : EnumeratedNetwork.Envelope) : Prop :=
  env ∈ st.sched.signed ∧
  env.src < st.nodes.length ∧
  st.nodes[env.src]!.isSome
  →
  st.nodes[env.src]!.get!.send.isSome ∧
  env.msg = codec.enc (rawVote st.nodes[env.src]!.get!.send.get!)

def SignedEnvelopesInvar
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (st : ViewChangeNetwork.State) : Prop :=
  ∀ env, SignedEnvelopeInvar codec st env

def PendingMessageInvar
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (st : ViewChangeNetwork.State) (evt : EnumeratedNetwork.MessageEvent) : Prop :=
  evt ∈ st.sched.pendingm → st.sched.stable ∧ evt.created ≤ st.sched.time ∧
    (evt.dest < st.nodes.length → st.sched.time ≤ evt.created +
        st.sched.delay + 1) ∧
    (evt.src < st.nodes.length ∧ st.nodes[evt.src]!.isSome →
      (codec.dec evt.msg).isSome ∧
      (match codec.dec evt.msg with | some (.vote _ _ _) => True | _ => False) ∧
      st.nodes[evt.src]!.get!.send.isSome ∧
      st.nodes[evt.src]!.get!.vproof.isSome ∧
      evt.msg = codec.enc (ViewChangeVoteImplementation.Message.vote evt.src
        (codec.enc (rawVote st.nodes[evt.src]!.get!.send.get!))
        st.nodes[evt.src]!.get!.vproof.get!.1) ∧
      evt.sigs = [codec.enc (rawVote st.nodes[evt.src]!.get!.send.get!)])

def PendingMessagesInvar
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (st : ViewChangeNetwork.State) : Prop :=
  ∀ evt, PendingMessageInvar codec st evt

noncomputable def InvarHelper {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (params : List (Option ViewChangeVoteAPI.Parameters))
    (st : ViewChangeNetwork.State) : Prop :=
  NodesInvar crypto codec st ∧
  SignedEnvelopesInvar codec st ∧
  PendingMessagesInvar codec st ∧
  Quorum.supermajority st.nodes.length
    (Partition.count (AbstractViewChangeVote.seqHonest st.nodes))

noncomputable def Invar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (params : List (Option ViewChangeVoteAPI.Parameters))
    (st : ViewChangeNetwork.State) : Prop :=
  InvarHelper crypto codec params st

noncomputable def refinement {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) : Route Nonce :=
  { pfx0 := (0, 0),
    Less := Orders.NatNat,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := fun _ => interpretTransition crypto addr,
    measure := measure_,
    Invar := Invar crypto }

noncomputable def InvarP {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (params : List (Option ViewChangeVoteAPI.Parameters))
    (st : ViewChangeNetwork.State) : Prop :=
  Invar crypto codec params st ∧ NodesAtDir crypto addr st

noncomputable def refinementP {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) : Route Nonce :=
  { refinement crypto addr with Invar := InvarP crypto addr }

end ViewChangeRemoveNetwork
