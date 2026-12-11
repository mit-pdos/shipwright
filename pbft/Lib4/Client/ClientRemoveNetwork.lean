import Lib4.Client.ClientNetwork
import Lib4.Client.Spec
import Lib4.Client.Guards

open Runtime (NodeID Time Signature)
open ProtocolDefinitions (ViewValue ViewProof)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace ClientRemoveNetwork

noncomputable def interpretParams
    (nodes : List (Option ClientImplementation.Node)) :
    AbstractClient.Parameters :=
  let honest := EnumeratedNetwork.honestNodes nodes
  let id := SeqUtil.find honest

  if id < nodes.length ∧ nodes[id]!.isSome = true then
    let node := nodes[id]!.get!
    { client := node.params.client, duration := node.params.duration }
  else
    { client := 0, duration := 0 }

noncomputable def interpretSend
    (nodes : List (Option ClientImplementation.Node)) :
    Option ProtocolDefinitions.Value :=
  let params := interpretParams nodes
  if params.client < nodes.length ∧ nodes[params.client]!.isSome = true then
    nodes[params.client]!.get!.sendreqval
  else
    none

noncomputable def interpretTimer
    (nodes : List (Option ClientImplementation.Node)) :
    Option AbstractClient.Timer :=
  let params := interpretParams nodes
  if params.client < nodes.length ∧ nodes[params.client]!.isSome = true then
    let cnode := nodes[params.client]!.get!
    some { time := cnode.time, sent := cnode.sent }
  else
    none

noncomputable def interpretReceive
    (codec : Codec.Bytes ClientImplementation.Message)
    (nodes : List (Option ClientImplementation.Node)) : Option ViewValue :=
  let params := interpretParams nodes
  if params.client < nodes.length ∧ nodes[params.client]!.isSome = true then
    let cert := nodes[params.client]!.get!.cert
    if cert.isSome = true then
      some cert.get!.val
    else
      none
  else
    none

structure Private where
  client : NodeID
  nodes : List (Option ClientImplementation.Node)
  signed : Finset EnumeratedNetwork.Envelope

noncomputable def CheckRequest {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message) (priv : Private)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) : Prop :=
  let honest := EnumeratedNetwork.honestNodes priv.nodes
  let input : NodeRuntime.QueryInput LazySignature :=
    { sys :=
        { sign := EnumeratedNetwork.sign, verify := EnumeratedNetwork.nodeVerify crypto
           honest priv.signed, hash := crypto.hash },
      evt := .message msg sigs }
  id < priv.nodes.length ∧
  priv.nodes[id]!.isSome = true ∧
  (ClientImplementation.checkSendableMessage codec priv.nodes[id]!.get! input
      ()).isSome = true

noncomputable def validateRequest {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message) (priv : Private)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) :
    Option (ProtocolDefinitions.Value × Signature) :=
  if CheckRequest crypto codec priv id msg sigs then
    match codec.dec msg with
    | some (.request val) => some (val, RuntimeLibrary.packPair msg sigs[0]!)
    | _ => none
  else
    none

noncomputable def CheckResponse {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message) (priv : Private)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) : Prop :=
  let honest := EnumeratedNetwork.honestNodes priv.nodes
  let input : NodeRuntime.QueryInput LazySignature :=
    { sys :=
        { sign := EnumeratedNetwork.sign, verify := EnumeratedNetwork.nodeVerify crypto
           honest priv.signed, hash := crypto.hash },
      evt := .message msg sigs }
  let oval := codec.dec msg
  oval.isSome = true ∧
  (match oval with
   | some (.response _ raw) =>
     (codec.dec raw).isSome = true ∧
     (match codec.dec raw with
      | some (.rawResponse _) => True
      | _ => False)
   | _ => False) ∧
  id < priv.nodes.length ∧
  priv.nodes[id]!.isSome = true ∧
  (ClientImplementation.checkTermination codec priv.nodes[id]!.get! input
      ()).isSome = true

noncomputable def validateResponse {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message) (priv : Private)
    (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option ViewValue :=
  if CheckResponse crypto codec priv id msg sigs then
    let oval := codec.dec msg
    match oval with
    | some (.response _ raw) =>
      match codec.dec raw with
      | some (.rawResponse rval) => some rval
      | _ => none
    | _ => none
  else
    none

noncomputable def unseal_ {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message) (priv : Private)
    (vproof : ViewProof) : Option ProtocolDefinitions.Value :=
  let oval := RuntimeLibrary.unpackPair vproof
  match oval with
  | none => none
  | some (msg, sig) =>
    let honest := EnumeratedNetwork.honestNodes priv.nodes
    match codec.dec msg with
    | some (.request val) =>
      if EnumeratedNetwork.verify crypto honest priv.signed priv.client msg sig () =
          true then
        some val
      else
        none
    | _ => none

def unpack (codec : Codec.Bytes ClientImplementation.Message)
    (proof : ViewProof) : Option (ProtocolDefinitions.Value × Signature) :=
  let res := RuntimeLibrary.unpackPair proof
  match res with
  | some (msg, sig) =>
    match codec.dec msg with
    | some (.request val) => some (val, sig)
    | _ => none
  | none => none

noncomputable def privateCall {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message) :
    AbstractClient.PrivateCall Private :=
  { request := validateRequest crypto codec,
    response := validateResponse crypto codec,
    unseal_ := ClientRemoveNetwork.unseal_ crypto codec }

abbrev Route (Nonce : Type) :=
  AbstractClient.Route Private ClientImplementation.ImplParameters
    ClientImplementation.Node ClientImplementation.Message Nonce (Nat × Nat)

def eventsCreatedAt (evts : Finset EnumeratedNetwork.MessageEvent)
    (created : Time) : Finset EnumeratedNetwork.MessageEvent :=
  evts.filter (fun evt => evt.created = created)

noncomputable def pendingResponsesBetween
    (codec : Codec.Bytes ClientImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (src : NodeID)
    (dest : NodeID) : Finset EnumeratedNetwork.MessageEvent :=
  pendingm.filter (fun evt =>
    evt.src = src ∧
    evt.dest = dest ∧
    (codec.dec evt.msg).isSome = true ∧
    (match codec.dec evt.msg with | some (.response _ _) => True | _ => False))

noncomputable def pendingRequestsBetween
    (codec : Codec.Bytes ClientImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (src : NodeID)
    (dest : NodeID) : Finset EnumeratedNetwork.MessageEvent :=
  pendingm.filter (fun evt =>
    evt.src = src ∧
    evt.dest = dest ∧
    (codec.dec evt.msg).isSome = true ∧
    (match codec.dec evt.msg with | some (.request _) => True | _ => False))

def eventsCreated (evts : Finset EnumeratedNetwork.MessageEvent) : Finset Time :=
  evts.image (fun evt => evt.created)

noncomputable def pickFirstRequest
    (codec : Codec.Bytes ClientImplementation.Message)
    (nodes : List (Option ClientImplementation.Node))
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (dest : NodeID) :
    Option EnumeratedNetwork.MessageEvent :=
  let params := interpretParams nodes
  let client := params.client
  let evts := pendingRequestsBetween codec pendingm client dest
  let first := Set_.min_ (eventsCreated evts)
  Set_.pick (eventsCreatedAt evts first)

noncomputable def pickFirstResponse
    (codec : Codec.Bytes ClientImplementation.Message)
    (nodes : List (Option ClientImplementation.Node))
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (src : NodeID) :
    Option EnumeratedNetwork.MessageEvent :=
  let params := interpretParams nodes
  let client := params.client
  let evts := pendingResponsesBetween codec pendingm src client
  let first := Set_.min_ (eventsCreated evts)
  Set_.pick (eventsCreatedAt evts first)

noncomputable def clientPendingRequestBounds
    (codec : Codec.Bytes ClientImplementation.Message)
    (nodes : List (Option ClientImplementation.Node))
    (pendingm : Finset EnumeratedNetwork.MessageEvent) : Finset Time :=
  let params := interpretParams nodes
  ((Finset.range nodes.length).filter (fun id =>
      nodes[id]!.isSome = true ∧ nodes[id]!.get!.recvreq.isNone = true)).image
    (fun id => Set_.min_ (eventsCreated
        (pendingRequestsBetween codec pendingm params.client id)))

noncomputable def RequestLive (codec : Codec.Bytes ClientImplementation.Message)
    (nodes : List (Option ClientImplementation.Node))
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (id : NodeID) : Prop :=
  let params := interpretParams nodes
  let evts := pendingRequestsBetween codec pendingm params.client id
  (params.client < nodes.length ∧ nodes[params.client]!.isSome = true ∧
   id < nodes.length ∧
   nodes[id]!.isSome = true ∧
   nodes[params.client]!.get!.sendreqval.isSome = true)
  →
  (evts.card > 0 ∨ nodes[id]!.get!.recvreq.isSome = true)

def AllRequestsLive (codec : Codec.Bytes ClientImplementation.Message)
    (nodes : List (Option ClientImplementation.Node))
    (pendingm : Finset EnumeratedNetwork.MessageEvent) : Prop :=
  ∀ id : NodeID, RequestLive codec nodes pendingm id

def interpretNodeHelper (codec : Codec.Bytes ClientImplementation.Message)
    (node : ClientImplementation.Node) : AbstractClient.Node :=
  { recvreq := node.recvreq, sendresp := node.sendrespval }

def interpretNode (codec : Codec.Bytes ClientImplementation.Message)
    (params : List (Option ClientImplementation.ImplParameters))
    (st : ClientNetwork.State) (id : NodeID)
    (node : ClientImplementation.Node) : AbstractClient.Node :=
  interpretNodeHelper codec node

noncomputable def interpretDeadline
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : ClientNetwork.State) : Option Time :=
  let _params := interpretParams st.nodes
  let send := interpretSend st.nodes
  let anodes := ProofBuilder.interpretNodes interpretNode codec cparams st
  if ¬ st.sched.stable = true then
    none
  else if AbstractClient.AllSendsDelivered anodes then
    none
  else if send.isSome = true then
    if ¬ AllRequestsLive codec st.nodes st.sched.pendingm then
      none
    else
      some (Set_.max_
        (clientPendingRequestBounds codec st.nodes st.sched.pendingm) +
        st.sched.delay + 1)
  else
    none

noncomputable def interpretExtra
    (codec : Codec.Bytes ClientImplementation.Message)
    (params : List (Option ClientImplementation.ImplParameters))
    (st : ClientNetwork.State) : AbstractClient.ExtraState Private :=
  let pparams := interpretParams st.nodes
  { params := interpretParams st.nodes,
    priv :=
      { client := pparams.client, nodes := st.nodes, signed :=
         st.sched.signed },
    send := interpretSend st.nodes,
    recv := interpretReceive codec st.nodes,
    sdeadline := interpretDeadline codec params st,
    ctimer := interpretTimer st.nodes }

noncomputable def interpretTransition {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ClientImplementation.Message)
    (cparams : List (Option ClientImplementation.ImplParameters))
    (st : ClientNetwork.State) (tr : ClientNetwork.Transition Nonce) :
    AbstractClient.ExtraTransition Private :=
  let cspec := ClientNetwork.spec crypto addr codec cparams
  let st' := cspec.next st tr
  let pparams' := interpretParams st'.nodes
  let timer' := interpretTimer st'.nodes
  let stime := if timer'.isNone = true then 0 else timer'.get!.time
  { priv :=
                                                    { client := pparams'.client,
                                                       nodes := st'.nodes,
                                                       signed :=
                                                       st'.sched.signed },
    stime := stime,
    sdeadline := interpretDeadline codec cparams st' }

def voterIDs (voters : List (NodeID × Signature)) : Finset NodeID :=
  Dafny.Set.ofFn voters.length (fun i => voters[i]!.1)

def voterPartition (size : Nat)
    (voters : List (NodeID × Signature)) : Partition.T :=
  Dafny.Seq.gen size (fun i : Fin size => decide (i.val ∈ voterIDs voters))

theorem voterPartition_spec (size : Nat) (voters : List (NodeID × Signature)) :
    size = (voterPartition size voters).length := by
  simp [voterPartition]

noncomputable def measure_ {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message)
    (params : List (Option ClientImplementation.ImplParameters))
    (atask : AbstractClient.Task) (st : ClientNetwork.State) :
    (Nat × Nat) × ClientNetwork.Task :=
  let params := interpretParams st.nodes
  let client := params.client

  match atask with
  | .requestF adest =>
    let evt := pickFirstRequest (codec := codec) (nodes := st.nodes)
      (pendingm := st.sched.pendingm) (dest := adest)
    if evt.isSome = true then
      ((0, 0), EnumeratedNetwork.Task.messageF evt.get!)
    else
      if client < st.nodes.length ∧ st.nodes[client]!.isSome = true then
        if ¬ st.sched.stable = true then
          ((2, 0), EnumeratedNetwork.Task.stabilizeF)
        else
          let cnode := st.nodes[client]!.get!
          let send := cnode.params.duration + cnode.sent
          if st.sched.time < send + 1 then
            let left := send + 1 - st.sched.time
            ((1, left), EnumeratedNetwork.Task.tickF)
          else
            let bit := if client ∈ st.sched.donet then 0 else 1
            let left :=
                if cnode.time < bit + send then bit + send - cnode.time else 0
            ((0, left + 1), EnumeratedNetwork.Task.timeoutF client)
      else
        ((0, 0), EnumeratedNetwork.Task.tickF)
  | .responseF =>
    if client < st.nodes.length ∧ st.nodes[client]!.isSome = true then
      if ¬ st.sched.stable = true then
        ((st.nodes.length + st.nodes.length + 2, 0), EnumeratedNetwork.Task.stabilizeF)
      else
        let src := SeqUtil.find (EnumeratedNetwork.honestNodes st.nodes)
        if src < st.nodes.length ∧ st.nodes[src]!.isSome = true ∧
            st.nodes[src]!.get!.sendrespval.isSome = true then
          let val := st.nodes[src]!.get!.sendrespval.get!
          let rmsg := ClientImplementation.Message.rawResponse (oval := val)
          let data := codec.enc rmsg
          let cnode := st.nodes[client]!.get!
          let voters :=
              if h : data ∈ cnode.voters then cnode.voters.get data h else []
          let hpart := AbstractClient.seqHonest st.nodes
          let vpart := voterPartition st.nodes.length voters
          let hvpart := Partition.and_ hpart vpart
          let nvpart := Partition.compl_ hvpart hpart
          let earliest := SeqUtil.find nvpart
          let rest :=
              if earliest <
              st.nodes.length then st.nodes.length - earliest else 0
          let evt := pickFirstResponse (codec := codec) (nodes := st.nodes)
            (pendingm := st.sched.pendingm) (src := earliest)
          if evt.isSome = true then
            ((rest + rest, 0), EnumeratedNetwork.Task.messageF evt.get!)
          else
            let evt := pickFirstRequest (codec := codec) (nodes := st.nodes)
              (pendingm := st.sched.pendingm) (dest := earliest)
            if evt.isSome = true then
              ((rest + rest, 1), EnumeratedNetwork.Task.messageF evt.get!)
            else
              let cnode := st.nodes[client]!.get!
              let send := cnode.params.duration + cnode.sent
              if st.sched.time < send + 1 then
                let left := send + 1 - st.sched.time
                ((rest + rest + 1, left), EnumeratedNetwork.Task.tickF)
              else
                let bit := if client ∈ st.sched.donet then 0 else 1
                let left :=
                    if cnode.time < bit +
                    send then bit + send - cnode.time else 0
                ((rest + rest, left + 2), EnumeratedNetwork.Task.timeoutF client)
        else
          ((0, 0), EnumeratedNetwork.Task.tickF)
    else
      ((0, 0), EnumeratedNetwork.Task.tickF)

noncomputable def NodeVotersInvarFor {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : ClientNetwork.State) (data : Runtime.Message)
    (voters : List (NodeID × Signature)) (id : NodeID) : Prop :=
  let honest := EnumeratedNetwork.honestNodes st.nodes
  let verify := EnumeratedNetwork.verify crypto honest st.sched.signed
  let omsg := codec.dec data

  id < voters.length
  →
  let src := voters[id]!.1
  let sig := voters[id]!.2

  omsg.isSome = true ∧
  (match omsg with | some (.rawResponse _) => True | _ => False) ∧
  verify src data sig () = true ∧
  src < st.nodes.length

def NodeVotersInvar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : ClientNetwork.State) (data : Runtime.Message)
    (voters : List (NodeID × Signature)) : Prop :=
  ∀ id : NodeID, NodeVotersInvarFor crypto codec st data voters id

def NodeVotersCollectionInvar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : ClientNetwork.State)
    (votes : Dafny.Map NodeID (Runtime.Message × Signature))
    (voters : Dafny.Map Runtime.Message (List (NodeID × Signature))) : Prop :=
  ∀ data, data ∈ voters → voterIDs (voters.get! data) ⊆ votes.keys ∧
    Partition.count (voterPartition st.nodes.length (voters.get! data)) =
      (voters.get! data).length ∧
    NodeVotersInvar crypto codec st data (voters.get! data)

def NodeVotesInvar (votes : Dafny.Map NodeID (Runtime.Message × Signature))
    (voters : Dafny.Map Runtime.Message (List (NodeID × Signature))) : Prop :=
  ∀ src, src ∈ votes → (votes.get! src).1 ∈ voters ∧
    src ∈ voterIDs (voters.get! (votes.get! src).1)

def NodeNoSuperminorityFor (node : ClientImplementation.Node)
    (data : Runtime.Message) : Prop :=
  data ∈ node.voters →
    ¬ (Quorum.superminority node.params.size (node.voters.get! data).length =
        true)

def NodeNoSuperminority (node : ClientImplementation.Node) : Prop :=
  ∀ data, NodeNoSuperminorityFor node data

noncomputable def NodeInvar {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : ClientNetwork.State) (node : ClientImplementation.Node)
    (id : Nat) : Prop :=
  let params := interpretParams st.nodes
  node.params.client = params.client ∧
  node.params.duration = params.duration ∧
  node.params.size = st.nodes.length ∧
  node.params.id = id ∧

  (node.cert.isNone = true → NodeNoSuperminority node) ∧

  node.sent ≤ node.time ∧
  (node.sendreqval.isSome = true ∧ node.cert.isNone = true →
    node.time ≤ node.sent + node.params.duration) ∧

  (node.time ≤ st.sched.time) ∧

  (id ∉ st.sched.donet → 0 = node.time) ∧
  (id ∈ st.sched.donet ∧ node.sendreqval.isNone = true → 0 = node.time) ∧
  (id ∈ st.sched.donet → st.sched.donet.get! id ≤ st.sched.time) ∧
  (id ∈ st.sched.donet ∧ node.sendreqval.isSome = true →
      st.sched.donet.get! id = node.time) ∧

  NodeVotesInvar node.recvresp node.voters ∧
  NodeVotersCollectionInvar crypto codec st node.recvresp node.voters ∧

  node.params.dir.dir = (crypto.directory addr) ∧
  node.params.priv.leader0 < node.params.size ∧
  node.params.client < node.params.size

def NodesInvar {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : ClientNetwork.State) : Prop :=
  ∀ id : Nat, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
    NodeInvar crypto addr codec st st.nodes[id]!.get! id

noncomputable def ClientValidEnvelope
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : ClientNetwork.State) (val : Option ProtocolDefinitions.Value)
    (env : EnumeratedNetwork.Envelope) : Prop :=
  let params := interpretParams st.nodes
  (env ∈ st.sched.signed ∧ env.src = params.client)
  →
  (codec.dec env.msg).isSome = true ∧
  (match codec.dec env.msg with
   | some (.request dval) =>
     val.isSome = true ∧
     env.msg = codec.enc (.request val.get!) ∧
     val = some dval
   | _ => True)

def ClientValidEnvelopes (codec : Codec.Bytes ClientImplementation.Message)
    (st : ClientNetwork.State)
    (val : Option ProtocolDefinitions.Value) : Prop :=
  ∀ env, ClientValidEnvelope codec st val env

def ServerValidEnvelope (codec : Codec.Bytes ClientImplementation.Message)
    (st : ClientNetwork.State) (env : EnumeratedNetwork.Envelope) : Prop :=
  (env ∈ st.sched.signed ∧ env.src < st.nodes.length ∧
   st.nodes[env.src]!.isSome = true)
  →
  (codec.dec env.msg).isSome = true ∧
  (match codec.dec env.msg with
   | some (.rawResponse _) =>
     st.nodes[env.src]!.get!.sendrespval.isSome = true ∧
     env.msg = codec.enc (.rawResponse st.nodes[env.src]!.get!.sendrespval.get!)
   | _ => True)

def ServerValidEnvelopes (codec : Codec.Bytes ClientImplementation.Message)
    (st : ClientNetwork.State) : Prop :=
  ∀ env, ServerValidEnvelope codec st env

noncomputable def ClientPendingRequest {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : ClientNetwork.State) (mevt : EnumeratedNetwork.MessageEvent) : Prop :=
  let params := interpretParams st.nodes
  let _honest := EnumeratedNetwork.honestNodes st.nodes
  (mevt ∈ st.sched.pendingm ∧ mevt.src = params.client)
  →
  (codec.dec mevt.msg).isSome = true ∧
  (match codec.dec mevt.msg with
   | some (.request _) =>
     mevt.sigs = [mevt.msg] ∧
     ({ src := mevt.src, msg := mevt.msg } : EnumeratedNetwork.Envelope) ∈
         st.sched.signed ∧
     (mevt.created ≤ st.sched.time) ∧
     (mevt.dest < st.nodes.length → st.sched.time ≤ mevt.created +
         st.sched.delay + 1)
   | _ => True)

def ClientPendingRequests {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : ClientNetwork.State) : Prop :=
  ∀ mevt, ClientPendingRequest crypto codec st mevt

noncomputable def ServerPendingResponse {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : ClientNetwork.State) (mevt : EnumeratedNetwork.MessageEvent) : Prop :=
  let _params := interpretParams st.nodes
  let _honest := EnumeratedNetwork.honestNodes st.nodes
  (mevt ∈ st.sched.pendingm ∧ mevt.src < st.nodes.length ∧
   st.nodes[mevt.src]!.isSome = true)
  →
  (codec.dec mevt.msg).isSome = true ∧
  (match codec.dec mevt.msg with
   | some (.response msrc raw) =>
     (codec.dec raw).isSome = true ∧
     (match codec.dec raw with | some (.rawResponse _) => True | _ => False) ∧
     msrc = mevt.src ∧
     mevt.msg = codec.enc (.response mevt.src raw) ∧
     mevt.sigs = [raw] ∧
     ({ src := mevt.src, msg := raw } : EnumeratedNetwork.Envelope) ∈ st.sched.signed ∧
     (mevt.created ≤ st.sched.time)
   | _ => True)

def ServerPendingResponses {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ClientImplementation.Message)
    (st : ClientNetwork.State) : Prop :=
  ∀ mevt, ServerPendingResponse crypto codec st mevt

noncomputable def InvarHelper {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ClientImplementation.Message)
    (params : List (Option ClientImplementation.ImplParameters))
    (st : ClientNetwork.State) : Prop :=
  let params := interpretParams st.nodes
  Quorum.supermajority st.nodes.length
    (Partition.count (AbstractClient.seqHonest st.nodes)) = true ∧
  NodesInvar crypto addr codec st ∧
  ServerValidEnvelopes codec st ∧
  ServerPendingResponses crypto codec st ∧
  (¬ st.sched.stable = true → st.sched.pendingm.card = 0) ∧
  (params.client < st.nodes.length ∧ st.nodes[params.client]!.isSome = true →
    let cnode := st.nodes[params.client]!.get!
    (cnode.sendreqval.isSome = true →
      ({ src := params.client, msg :=
          codec.enc (.request (val := cnode.sendreqval.get!)) } :
        EnumeratedNetwork.Envelope) ∈ st.sched.signed) ∧
    ClientValidEnvelopes codec st cnode.sendreqval ∧
    ClientPendingRequests crypto codec st)

noncomputable def Invar {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ClientImplementation.Message)
    (params : List (Option ClientImplementation.ImplParameters))
    (st : ClientNetwork.State) : Prop :=
  InvarHelper crypto addr codec params st

noncomputable def refinement {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) : Route Nonce :=
  { pfx0 := (0, 0),
    Less := Orders.NatNat,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := fun _ => interpretTransition crypto addr,
    measure := measure_,
    Invar := Invar crypto addr }

noncomputable def systemInput {Nonce : Type}
    (crypto : Cryptosystem Nonce) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time)
    (inputb : Runtime.Input Buffer ClientAPI.Context LazySignature) :
    Runtime.Input Buffer ClientAPI.Context LazySignature :=
  let sys := EnumeratedNetwork.procedures crypto honest signed time
  { inputb with sys := sys }

end ClientRemoveNetwork
