import Framework.Pbftaux.Spec.AbstractProtocol2Sum
import Lib4H.Chain.Spec
import Lib4H.ChainState.Safety
import Lib4H.RClients.Spec
import Lib4H.HSLogService.LedgerSpec
import Lib4H.HotStuffLogService.Position
import Lib4H.HotStuff.HotStuffLogServiceImplementation

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

abbrev CL := RClientsImplementation.Message

abbrev Message (M CS CL : Type) :=
  HotStuffLogServiceImplementation.Message3 M CS CL

abbrev Parameters3 := HotStuffLogServiceImplementation.Parameters3

abbrev Context := HotStuffLogServiceImplementation.Context3

abbrev Query := HotStuffLogServiceImplementation.Query3

abbrev ImplParameters := HotStuffLogServiceImplementation.ImplParameters

abbrev ExtraState (P1 P2 : Type) :=
  JoinProgram2Sum.X2
    (JoinProgram2Sum.X2 (AbstractChain.ExtraState P1)
      (AbstractChainState.ExtraState P2))
    AbstractRClients.ExtraState

abbrev Node :=
  JoinProgram2Sum.X2 (JoinProgram2Sum.X2 AbstractChain.Node
    AbstractChainState.Node) AbstractRClients.Node

abbrev State (P1 P2 : Type) :=
  ProofBuilder.AbstractState (ExtraState P1 P2) Node

abbrev ExtraTransition (P1 P2 : Type) :=
  JoinProgram2Sum.X2
    (JoinProgram2Sum.X2 (AbstractChain.ExtraTransition P1)
      (AbstractChainState.ExtraTransition P2))
    AbstractRClients.ExtraTransition

abbrev Task :=
  JoinProgram2Sum.U2 (JoinProgram2Sum.U2 AbstractChain.Task
    AbstractChainState.Task) AbstractRClients.Task

abbrev PrePrivateCall (M CS CL P1 P2 : Type) :=
  JoinProgram2Sum.X2
    (JoinProgram2Sum.X2
      (Codec.Bytes (View × M) → AbstractChain.PrivateCall P1)
      (Codec.Bytes CS → AbstractChainState.PrivateCall))
    (Codec.Bytes CL → AbstractRClients.PrivateCall)

abbrev chainSig (M P1 : Type) :=
  AbstractChain.sig (Codec.Bytes (View × M) → AbstractChain.PrivateCall P1) P1
    (View × M)

abbrev csSig (CS P2 : Type) :=
  AbstractChainState.sig (Codec.Bytes CS → AbstractChainState.PrivateCall) P2
    CS

abbrev clSig (CL : Type) :=
  AbstractRClients.sig (Codec.Bytes CL → AbstractRClients.PrivateCall) CL

abbrev sig (M CS CL P1 P2 : Type) :=
  AbstractProtocol2Sum.sig (AbstractProtocol2Sum.sig (chainSig M P1)
    (csSig CS P2)) (clSig CL)

abbrev Private (P1 P2 : Type) :=
  ExtraState P1 P2 × List (Option Node)

abbrev APrivateCall (M CS CL P1 P2 : Type) :=
  Codec.Bytes (Message M CS CL) →
    HSLedgerLogService.PrivateCall (Private P1 P2)

abbrev aSig (M CS CL P1 P2 : Type) :=
  HSLedgerLogService.sig
    (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters)
    (APrivateCall M CS CL P1 P2) (Private P1 P2) (Message M CS CL)

abbrev Prefix := Nat

abbrev AExtraState (P1 P2 : Type) :=
  AbstractReplicatedLogService.ExtraState (Private P1 P2)

abbrev AExtraTransition (P1 P2 : Type) :=
  AbstractReplicatedLogService.ExtraTransition (Private P1 P2)

abbrev Edge (M CS CL P1 P2 Nonce : Type) := ProofBuilder.AbstractEdge
  (ExtraState P1 P2)
  (AExtraState P1 P2)
  (ExtraTransition P1 P2)
  (AExtraTransition P1 P2)
  Node
  HSLedgerLogService.Node
  (Message M CS CL)
  Query
  ReplicatedLogServiceAPI.Context
  Nonce
  Task
  Empty
  Prefix

noncomputable def childSpec {M CS P1 P2 Nonce : Type} :
    ProofBuilder.Vertex (sig M CS CL P1 P2) Nonce :=
  AbstractProtocol2Sum.spec
    (AbstractProtocol2Sum.spec
      (AbstractChain.spec (Private := P1) (Message := View × M)
        (Nonce := Nonce))
      (AbstractChainState.spec (Private := P2) (Message := CS)
        (Nonce := Nonce)))
    (AbstractRClients.spec (Nonce := Nonce))

noncomputable def childContextStep {M CS P1 P2 Nonce : Type} :
    (sig M CS CL P1 P2).ContextStep Nonce :=
  AbstractProtocol2Sum.contextStep
    (AbstractProtocol2Sum.spec
      (AbstractChain.spec (Private := P1) (Message := View × M)
        (Nonce := Nonce))
      (AbstractChainState.spec (Private := P2) (Message := CS)
        (Nonce := Nonce)))
    (AbstractRClients.spec (Nonce := Nonce))
    (AbstractProtocol2Sum.contextStep
      (AbstractChain.spec (Private := P1) (Message := View × M)
        (Nonce := Nonce))
      (AbstractChainState.spec (Private := P2) (Message := CS)
        (Nonce := Nonce))
      (AbstractChain.contextStep (Private := P1) (Message := View × M)
        (Nonce := Nonce)) none)
    none

def ChildParamsOk : List (Option Parameters3) → Prop :=
  ProofBuilder.TreeFrom2ParamsOk
    (ProofBuilder.TreeFrom2ParamsOk
      (ProofBuilder.Params.Agree ChainAPI.Parameters.toPublicParameters)
      (ProofBuilder.Params.Agree ChainStateAPI.Parameters.toPublicParameters))
    (ProofBuilder.Params.Agree RClientsAPI.Parameters.toPublicParameters)

def chainSt {P1 P2 : Type} (st : State P1 P2) :
    AbstractChain.State P1 :=
  AbstractProtocol2Sum.state1 (AbstractProtocol2Sum.state1 st)

def csSt {P1 P2 : Type} (st : State P1 P2) :
    AbstractChainState.State P2 :=
  AbstractProtocol2Sum.state2 (AbstractProtocol2Sum.state1 st)

def clSt {P1 P2 : Type} (st : State P1 P2) : AbstractRClients.State :=
  AbstractProtocol2Sum.state2 st

def chainCodec {M CS : Type} (codec : Codec.Bytes (Message M CS CL)) :
    Codec.Bytes (View × M) :=
  AbstractProtocol2Sum.codec1 (AbstractProtocol2Sum.codec1 codec)

def csCodec {M CS : Type} (codec : Codec.Bytes (Message M CS CL)) :
    Codec.Bytes CS :=
  AbstractProtocol2Sum.codec2 (AbstractProtocol2Sum.codec1 codec)

def clCodec {M CS : Type} (codec : Codec.Bytes (Message M CS CL)) :
    Codec.Bytes CL :=
  AbstractProtocol2Sum.codec2 codec

def chainPC {M CS P1 P2 : Type} (pcall0 : PrePrivateCall M CS CL P1 P2)
    (codec : Codec.Bytes (Message M CS CL)) : AbstractChain.PrivateCall P1 :=
  pcall0.first.first (chainCodec codec)

def csPC {M CS P1 P2 : Type} (pcall0 : PrePrivateCall M CS CL P1 P2)
    (codec : Codec.Bytes (Message M CS CL)) : AbstractChainState.PrivateCall :=
  pcall0.first.second (csCodec codec)

def clPC {M CS P1 P2 : Type} (pcall0 : PrePrivateCall M CS CL P1 P2)
    (codec : Codec.Bytes (Message M CS CL)) : AbstractRClients.PrivateCall :=
  pcall0.second (clCodec codec)

abbrev reqValue : ViewProof → ProtocolDefinitions.Value :=
  RClientsImplementation.valueOfRequest

def readsAt (wf : Runtime.Message → Bool)
    (chk : ReplicatedLogServiceAPI.CheckQ) (cs : AbstractChainState.Node)
    (cl : AbstractRClients.Node) : ChainAPI.Reads :=
  { curView := fun () => cs.curView,
    entryProof := AbstractChainState.entryProof cs,
    lockedQC := fun () => cs.lockedQC.map (·.1),
    prepareQC := fun () => cs.prepareQC,
    checkRequest := HotStuffLogServiceImplementation.wrapCheck wf chk,
    heldRequest := fun () =>
      (AbstractRClients.firstProposable cl cs.curView
        (ExecutionLedger.expected cl.ledger) 0).isSome,
    failures := fun () => cs.curView - cs.commitEntries }

noncomputable def commitCertOf {P1 : Type} (pcall : AbstractChain.PrivateCall P1)
    (priv : P1) (w : View) (val : ViewValue) : Option (View × AbstractChain.QC) :=
  if h : ∃ c : ValueCertificate, c.view = w ∧ pcall.checkCommit priv c = some val
  then some (w, (Classical.choose h, val)) else none

noncomputable def committedAt {P1 : Type} (pcall : AbstractChain.PrivateCall P1)
    (extra : AbstractChain.ExtraState P1) (r : ChainAPI.Reads)
    (node : AbstractChain.Node) (id : NodeID) (evt : Event) :
    Option (View × AbstractChain.QC) :=
  match AbstractChain.msgViewOf pcall evt with
  | some w =>
    if AbstractChain.CommitStep pcall extra r (node.views w) id evt w then
      (AbstractChain.commitCert pcall extra.priv r id evt w).bind fun qc =>
        commitCertOf pcall extra.priv w qc.2
    else none
  | none => none

noncomputable def decisionOf {P1 : Type} (wf : Runtime.Message → Bool)
    (chpc : AbstractChain.PrivateCall P1)
    (chExtra : AbstractChain.ExtraState P1)
    (node : Node) (id : NodeID) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) : ExecutionLedger.Decision :=
  let r := readsAt wf chk node.first.second node.second
  if HotStuffLogServiceImplementation.run evt then
    (AbstractChainState.nowDecided node.first.second evt
        (committedAt chpc chExtra r node.first.first id evt)).map
      fun hb => (hb.1, HotStuffBlock.valueOf hb.2 reqValue)
  else none

noncomputable def decisionAt {M CS P1 P2 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (codec : Codec.Bytes (Message M CS CL)) (priv : Private P1 P2)
    (id : NodeID) (evt : Event) (chk : ReplicatedLogServiceAPI.CheckQ) :
    ExecutionLedger.Decision :=
  if h : id < priv.2.length ∧ priv.2[id]!.isSome = true then
    decisionOf wf (chainPC pcall0 codec) priv.1.first.first
      (priv.2[id]!.get h.2) id evt chk
  else none

noncomputable def interpretPrivateCall {M CS P1 P2 : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2) :
    APrivateCall M CS CL P1 P2 :=
  fun codec => { decision := decisionAt wf pcall0 codec }

def DecidedBlock {P1 : Type} (extra : AbstractChain.ExtraState P1) (n : Nat)
    (b : HotStuffBlock.Block) : Prop :=
  ∃ w bw u, extra.committed w = true ∧ extra.certified w = some bw ∧
    extra.certified u = some b ∧
    AbstractChain.Extends extra.certified w bw u ∧ b.height = n

noncomputable def decidedBlock {P1 : Type} (extra : AbstractChain.ExtraState P1)
    (n : Nat) : Option HotStuffBlock.Block :=
  if h : ∃ b, DecidedBlock extra n b then some (Classical.choose h) else none

def frontierMax (nodes : List (Option Node)) : Nat :=
  nodes.foldl (fun m o => match o with
    | some n => max m n.first.second.frontier
    | none => m) 0

noncomputable def logOf {P1 P2 : Type} (value : ViewProof → ProtocolDefinitions.Value)
    (st : State P1 P2) : SeqNum → Option ViewValue :=
  fun n =>
    if n ≤ frontierMax st.nodes then
      (decidedBlock st.extra.first.first n).map
        fun b => HotStuffBlock.valueOf b value
    else none

def interpretParams {P1 P2 : Type} (st : State P1 P2) :
    AbstractReplicatedLogService.Parameters :=
  st.extra.second.params.toLS

def interpretPrivate {P1 P2 : Type} (st : State P1 P2) :
    Private P1 P2 :=
  (st.extra, st.nodes)

def checkpointsOf {P1 P2 : Type} (st : State P1 P2) :
    Set (SeqNum × List ExecutionLedger.Counter × Runtime.Message) :=
  { x | ∃ h node, HonestNode st.nodes h node ∧ x ∈ node.second.casts }

def sendBlock {P1 : Type} (ch : AbstractChain.ExtraState P1) (w : View) :
    Option HotStuffBlock.Block :=
  (ch.send w).bind fun s => AbstractChain.blockOf s.1

def vouchedOf {P1 P2 : Type} (st : State P1 P2) :
    Set (ViewProof × ProtocolDefinitions.Value) :=
  { x | (∃ h node, HonestNode st.nodes h node ∧
          ∃ k, k ∈ node.second.held ∧
            x = ((node.second.held.get! k).2, (node.second.held.get! k).1)) ∨
        (∃ h node w b rq, HonestNode st.nodes h node ∧
          (node.first.first.views w).accepted = some b ∧
          b.request = some rq ∧
          RClientsImplementation.unpackRequest rq = some x) ∨
        (∃ w b rq, sendBlock st.extra.first.first w = some b ∧
          b.request = some rq ∧
          RClientsImplementation.unpackRequest rq = some x) ∨
        (∃ w b rq, st.extra.first.first.certified w = some b ∧
          b.request = some rq ∧
          RClientsImplementation.unpackRequest rq = some x) }

noncomputable def vouchedValsOf {P1 P2 : Type} (st : State P1 P2) :
    Set ProtocolDefinitions.Value :=
  { v | (∃ p, (p, v) ∈ vouchedOf st) ∨
      ∃ n, logOf reqValue st n = some (some v) }

noncomputable def interpretExtra {M CS P1 P2 : Type}
    (_pcall0 : PrePrivateCall M CS CL P1 P2)
    (_params : List (Option ImplParameters))
    (_codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2) :
    AExtraState P1 P2 :=
  { params := interpretParams st,
    priv := interpretPrivate st,
    log := logOf reqValue st,
    checkpoints := checkpointsOf st,
    vouched := vouchedOf st,
    vouchedVals := vouchedValsOf st }

def interpretNode {M CS P1 P2 : Type}
    (_codec : Codec.Bytes (Message M CS CL)) (_st : State P1 P2)
    (_id : NodeID) (node : Node) : HSLedgerLogService.Node :=
  { ledger := node.second.ledger, held := node.second.held.keys }

noncomputable def rTr {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL))
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2) :=
  let cvx := childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
    (Nonce := Nonce)
  { base := ProofBuilder.restrictTransition
      (HotStuffLogServiceImplementation.context wf) crypto codec cvx.ctx0 qy
      tr.base,
    abs := tr.abs }

noncomputable def nextState {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) : State P1 P2 :=
  let cvx := childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
    (Nonce := Nonce)
  ProofBuilder.next cvx.Tickp (cvx.extra' crypto codec pcall0)
    (cvx.node' crypto codec pcall0) st (rTr wf crypto codec tr qy)

noncomputable def newEntry {P1 P2 : Type}
    (value : ViewProof → ProtocolDefinitions.Value) (st st' : State P1 P2) :
    Option (SeqNum × ViewValue) :=
  if h : ∃ n, logOf value st n = none ∧ (logOf value st' n).isSome = true then
    some (Classical.choose h, (logOf value st' (Classical.choose h)).get!)
  else none

noncomputable def relayedOf {P1 P2 Nonce : Type} (st st' : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) : Option CoreAPI.Key :=
  match tr.base with
  | .local_ dest _ (.message _ _ _ _) =>
    if h : ∃ k, k ∈ st'.nodes[dest]!.get!.second.held ∧
        k ∉ st.nodes[dest]!.get!.second.held then
      some (Classical.choose h)
    else none
  | _ => none

noncomputable def interpretTransition {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) : AExtraTransition P1 P2 :=
  let st' := nextState wf pcall0 crypto codec st tr qy
  { priv := interpretPrivate st',
    entry := newEntry reqValue st st',
    vouched := vouchedOf st',
    vouchedVals := vouchedValsOf st',
    relayed := relayedOf st st' tr }

def CertP {P1 : Type} (pcall : AbstractChain.PrivateCall P1)
    (extra : AbstractChain.ExtraState P1) (cv : AbstractChainState.QC) : Prop :=
  pcall.checkAny extra.priv cv.1 = some cv.2 ∧
  (AbstractChain.blockOf cv.2).isSome = true ∧
  extra.certified cv.1.view = AbstractChain.blockOf cv.2

def CertPL {P1 : Type} (extra : AbstractChain.ExtraState P1)
    (cv : AbstractChainState.QC) : Prop :=
  extra.precommitted cv.1.view = true ∨ extra.committed cv.1.view = true

def CertPC {P1 : Type} (extra : AbstractChain.ExtraState P1)
    (cv : AbstractChainState.QC) : Prop :=
  extra.committed cv.1.view = true

def ChainSafe {P1 : Type} (extra : AbstractChain.ExtraState P1) : Prop :=
  AbstractChain.ChainWellFormed extra.certified ∧
  AbstractChain.CommitsExtended extra.certified extra.committed ∧
  AbstractChain.MajoritiesCertified extra.certified extra.precommitted
    extra.committed

def LockCoversInv (node : Node) : Prop :=
  ∀ w qc, (node.first.first.views w).locked = some qc →
    ∃ l, node.first.second.lockedQC = some l ∧ w ≤ l.1.view

def AcceptCoveredInv (node : Node) : Prop :=
  ∀ w, ((node.first.first.views w).accepted).isSome = true →
    w ≤ node.first.second.curView

def RequestOk (wf : Runtime.Message → Bool) (rq : ViewProof) : Prop :=
  ∃ p v, RClientsImplementation.unpackRequest rq = some (p, v) ∧
    wf (ClientValueCodec.decode v).pay = true ∧
    ClientValueCodec.isBatch p = false ∧ ClientValueCodec.isBatch v = false

def RequestsVerify {P1 : Type} (wf : Runtime.Message → Bool)
    (chExtra : AbstractChain.ExtraState P1) (node : Node) : Prop :=
  ∀ w b rq, ((node.first.first.views w).accepted = some b ∨
      sendBlock chExtra w = some b) →
    b.request = some rq → RequestOk wf rq

def EntryVerifies {P1 : Type} (chpc : AbstractChain.PrivateCall P1)
    (chExtra : AbstractChain.ExtraState P1) (node : Node) : Prop :=
  ∀ w p, w ≠ 0 → AbstractChainState.entryProof node.first.second w = some p →
    chpc.checkEntry chExtra.priv w p = true

def CertifiedAuthentic {P1 : Type} (wf : Runtime.Message → Bool)
    (chExtra : AbstractChain.ExtraState P1) : Prop :=
  (∀ w b rq, chExtra.certified w = some b → b.request = some rq →
    RequestOk wf rq) ∧
  (∀ w b rq, sendBlock chExtra w = some b → b.request = some rq →
    RequestOk wf rq)

def HeldOk (wf : Runtime.Message → Bool) (node : Node) : Prop :=
  ∀ k, k ∈ node.second.held →
    ReplicatedLogServiceAPI.keyOfVal (node.second.held.get! k).1 = k ∧
    ClientValueCodec.isBatch (node.second.held.get! k).2 = false ∧
    ClientValueCodec.isBatch (node.second.held.get! k).1 = false ∧
    wf (ClientValueCodec.decode (node.second.held.get! k).1).pay = true

def DecisionsLogged {P1 P2 : Type}
    (value : ViewProof → ProtocolDefinitions.Value) (st : State P1 P2)
    (node : Node) : Prop :=
  (∀ n, n < node.first.second.frontier →
    (decidedBlock st.extra.first.first n).isSome = true) ∧
  (∀ n v, node.second.ledger.log.get? n = some v →
    logOf value st n = some v)

def NodeInvar {P1 P2 : Type} (wf : Runtime.Message → Bool)
    (chpc : AbstractChain.PrivateCall P1) (st : State P1 P2)
    (node : Node) : Prop :=
  let ch := st.extra.first.first
  AbstractChainState.Inv (CertP chpc ch) (CertPL ch) (CertPC ch)
    node.first.second ∧
  LockCoversInv node ∧
  AcceptCoveredInv node ∧
  RequestsVerify wf ch node ∧
  EntryVerifies chpc ch node ∧
  DecisionsLogged reqValue st node ∧
  HeldOk wf node

def Invar {M CS P1 P2 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (_crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2) : Prop :=
  let chpc := chainPC pcall0 codec
  let ch := st.extra.first.first
  ChainSafe ch ∧
  (∀ n b b', DecidedBlock ch n b → DecidedBlock ch n b' → b = b') ∧
  CertifiedAuthentic wf ch ∧
  ∀ id node, HonestNode st.nodes id node → NodeInvar wf chpc st node

def measureAt {M CS P1 P2 : Type} (_codec : Codec.Bytes (Message M CS CL))
    (_task : Empty) (_st : State P1 P2) :
    Prefix × ProofBuilder.AbstractTask Task :=
  (0, .stabilizeF)

noncomputable def refinement {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce) :
    Edge M CS CL P1 P2 Nonce :=
  { pfx0 := 0,
    Less := Orders.Nat_,
    refst := interpretExtra pcall0 params,
    refn := interpretNode,
    reftr := fun crypto codec st tr qy =>
      interpretTransition wf pcall0 crypto codec st tr qy,
    measure := measureAt,
    Invar := fun crypto codec st => Invar wf pcall0 crypto codec st }

noncomputable def aVx {M CS P1 P2 Nonce : Type} (wf : Runtime.Message → Bool) :
    HSLedgerLogService.Vertex (APrivateCall M CS CL P1 P2)
      ReplicatedLogServiceImplementation.PrivateParameters (Private P1 P2)
      (Message M CS CL) Nonce :=
  HSLedgerLogService.spec wf

abbrev ImplParamsOk := HotStuffLogServiceImplementation.implParamsOk

end HotStuffLogServiceRestriction
