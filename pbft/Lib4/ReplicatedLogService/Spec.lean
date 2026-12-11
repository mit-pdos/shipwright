import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.ReplicatedLogServiceAPI
import Framework.Link.Spec

open Runtime (NodeID Event)
open ProtocolDefinitions (SeqNum ViewValue)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractReplicatedLogService

variable {Private Message Nonce : Type}

variable {PrivParams : Type}

abbrev Counter := ProtocolDefinitions.Counter

abbrev Parameters := ReplicatedLogServiceAPI.PublicParameters

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  log : SeqNum → Option ViewValue
  checkpoints : Set (SeqNum × List Counter × Runtime.Message)
  vouched : Set (ProtocolDefinitions.ViewProof × ProtocolDefinitions.Value)
  vouchedVals : Set ProtocolDefinitions.Value

abbrev StateOf (Private N : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) N

structure ExtraTransition (Private : Type) where
  priv : Private
  entry : Option (SeqNum × ViewValue)
  vouched : Set (ProtocolDefinitions.ViewProof × ProtocolDefinitions.Value)
  vouchedVals : Set ProtocolDefinitions.Value
  relayed : Option CoreAPI.Key

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
    (ExtraTransition Private)

inductive Task where
  | advanceF (h : NodeID) (src : NodeID)

def batchCheck (chk : ReplicatedLogServiceAPI.CheckQ)
    (P : ProtocolDefinitions.ViewProof) : Option ProtocolDefinitions.Value :=
  if ClientValueCodec.isBatch P then
    ((ClientValueCodec.unpackList P).mapM (fun q => chk q ())).map
      ClientValueCodec.encodeBatch
  else
    chk P ()

def AuthenticCV {N : Type} (st : StateOf Private N) (cv : ClientValueCodec.ClientValue) :
    Prop :=
  ∃ x ∈ st.extra.vouchedVals, cv ∈ ClientValueCodec.decodeBatch x

def Authentic {N : Type} (st : StateOf Private N) (v : ProtocolDefinitions.Value) : Prop :=
  ∀ cv ∈ ClientValueCodec.decodeBatch v, AuthenticCV st cv

def checkedAt {N : Type} (st : StateOf Private N) (tr : Transition Private Nonce) :
    Set (ProtocolDefinitions.ViewProof × ProtocolDefinitions.Value) :=
  match tr.base with
  | .local_ dest ctx _ =>
    if ∃ node, HonestNode st.nodes dest node then
      {x | ctx.checkRequest x.1 () = some x.2}
    else ∅
  | .global _ => ∅

noncomputable def nextVouched {N : Type} (st : StateOf Private N)
    (tr : Transition Private Nonce) :
    Set (ProtocolDefinitions.ViewProof × ProtocolDefinitions.Value) :=
  if tr.abs.vouched ⊆ st.extra.vouched ∪ checkedAt st tr then tr.abs.vouched
  else st.extra.vouched

def checkedValsAt {N : Type} (st : StateOf Private N) (tr : Transition Private Nonce) :
    Set ProtocolDefinitions.Value :=
  match tr.base with
  | .local_ dest ctx _ =>
    if ∃ node, HonestNode st.nodes dest node then
      {x | ∃ P, batchCheck ctx.checkRequest P = some x}
    else ∅
  | .global _ => ∅

noncomputable def nextVouchedVals {N : Type} (st : StateOf Private N)
    (tr : Transition Private Nonce) : Set ProtocolDefinitions.Value :=
  if tr.abs.vouchedVals ⊆ st.extra.vouchedVals ∪ checkedValsAt st tr then
    tr.abs.vouchedVals
  else st.extra.vouchedVals

noncomputable def nextLog {N : Type} (st : StateOf Private N) (tr : Transition Private Nonce) :
    SeqNum → Option ViewValue :=
  let e := tr.abs.entry
  match tr.base, e with
  | .local_ _ _ _, some ev =>
    if ¬ Dafny.IMap.Mem st.extra.log ev.1 ∧
        (∀ h : ev.2.isSome = true, ∀ cv ∈ ClientValueCodec.decodeBatch
          (ev.2.get h), ∃ x ∈ nextVouchedVals st tr,
            cv ∈ ClientValueCodec.decodeBatch x) then
      Dafny.IMap.update st.extra.log ev.1 ev.2
    else
      st.extra.log
  | _, _ => st.extra.log

structure Tally where
  done : List (List Runtime.Message)
  deriving Inhabited

def AppliesCV (wf : Runtime.Message → Bool) (size : Nat) (l : Tally)
    (cv : ClientValueCodec.ClientValue) : Prop :=
  cv.src < size ∧
  cv.src < l.done.length ∧
  cv.cnt = (l.done[cv.src]!).length ∧
  wf cv.pay = true

noncomputable def applyCV (wf : Runtime.Message → Bool)
    (size : Nat) (l : Tally) (cv : ClientValueCodec.ClientValue) : Tally :=
  if AppliesCV wf size l cv then
    { done := l.done.set cv.src (l.done[cv.src]! ++ [cv.pay]) }
  else
    l

noncomputable def applyValue (wf : Runtime.Message → Bool)
    (size : Nat) (l : Tally) (v : ViewValue) : Tally :=
  match v with
  | none => l
  | some x => (ClientValueCodec.decodeBatch x).foldl (applyCV wf size) l

def initLogged (size : Nat) : Tally :=
  let empty : List Runtime.Message := []
  { done := Dafny.Seq.gen size (fun _ : Fin size => empty) }

noncomputable def fold (wf : Runtime.Message → Bool)
    (log : SeqNum → Option ViewValue) (size : Nat) : SeqNum → Tally
  | 0 => initLogged size
  | k + 1 =>
    let l := fold wf log size k
    if Dafny.IMap.Mem log k then applyValue wf size l (log k).get! else l

noncomputable def cntsAt (wf : Runtime.Message → Bool)
    (log : SeqNum → Option ViewValue) (size : Nat) (n : SeqNum) :
    NodeID → Counter :=
  fun src => ((fold wf log size n).done[src]!).length

noncomputable def cmdCV (wf : Runtime.Message → Bool) (size : Nat) (l : Tally)
    (cv : ClientValueCodec.ClientValue) : List ExecutionLedger.Command :=
  if AppliesCV wf size l cv then [((cv.src, cv.cnt), cv.pay)] else []

noncomputable def batchCmds (wf : Runtime.Message → Bool) (size : Nat) :
    Tally → List ClientValueCodec.ClientValue → List ExecutionLedger.Command
  | _, [] => []
  | l, cv :: cvs => cmdCV wf size l cv ++ batchCmds wf size (applyCV wf size l cv) cvs

noncomputable def slotCmds (wf : Runtime.Message → Bool)
    (log : SeqNum → Option ViewValue) (size : Nat) (n : SeqNum) :
    List ExecutionLedger.Command :=
  if Dafny.IMap.Mem log n then
    match (log n).get! with
    | some x => batchCmds wf size (fold wf log size n) (ClientValueCodec.decodeBatch x)
    | none => []
  else []

noncomputable def cmdsOf (wf : Runtime.Message → Bool)
    (log : SeqNum → Option ViewValue) (size : Nat) (a b : SeqNum) :
    List ExecutionLedger.Command :=
  if h : b ≤ a then [] else slotCmds wf log size a ++ cmdsOf wf log size (a + 1) b
termination_by b - a
decreasing_by dsimp only [SeqNum] at *; omega

def counterList (c : NodeID → Counter) (size : Nat) : List Counter :=
  Dafny.Seq.gen size (fun i : Fin size => c i)

def ContextStep {N : Type} (st : StateOf Private N) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx l =>
    (∃ node : N, HonestNode st.nodes dest node) →
      ((∀ p v, (p, v) ∈ st.extra.vouched → ctx.checkRequest p () = some v) ∧
      (∀ x, x ∈ st.extra.vouchedVals →
        ∃ P, batchCheck ctx.checkRequest P = some x) ∧
      (∀ p c, ctx.readRequest p = some c →
        c.proof = p ∧ ReplicatedLogServiceAPI.keyOfVal c.val = c.key ∧
        (c.ok () = true ↔ ctx.checkRequest p () = some c.val)) ∧
      (∀ p v, ctx.checkRequest p () = some v →
        ∃ c, ctx.readRequest p = some c ∧ c.val = v) ∧
      (∀ c, ctx.incoming () = some c → c.ok () = true →
        ctx.checkRequest c.proof () = some c.val ∧ ReplicatedLogServiceAPI.keyOfVal c.val = c.key) ∧
      (∀ p v, ctx.checkRequest p () = some v →
        ClientValueCodec.isBatch p = false ∧ ClientValueCodec.isBatch v = false)) ∧
      (match l with
       | .message _ _ _ _ => ctx.incoming () = none
       | _ => True)
  | .global _ => True

def CastsAgree {N : Type} (st : StateOf Private N) : Prop :=
  ∀ c1 c2, c1 ∈ st.extra.checkpoints → c2 ∈ st.extra.checkpoints →
    c1.1 = c2.1 → c1 = c2

structure Node where
  exec : SeqNum
  held : Finset CoreAPI.Key

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

structure Advance where
  stepped : SeqNum
  install : Option (SeqNum × List Counter × Runtime.Message)

def Advance.reach (a : Advance) : SeqNum :=
  match a.install with
  | some c => c.1
  | none => a.stepped

structure PrivateCall (Private : Type) where
  advance : Private → NodeID → Event → ReplicatedLogServiceAPI.CheckQ →
    Option Advance

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig (ReplicatedLogServiceAPI.Parameters PrivParams) PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := ReplicatedLogServiceAPI.Context
  Query := ReplicatedLogServiceAPI.Query
  Task := Task
  Pub := Parameters
  toPublic := ReplicatedLogServiceAPI.Parameters.toPublicParameters
  paramsOf := (·.params)

abbrev Vertex (PC PrivParams Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig (PrivParams := PrivParams) PC Private Message) Nonce

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ id node, HonestNode nodes id node → node = { exec := 0, held := ∅ }

def Init (st : State Private) : Prop :=
  InitNodes st.nodes ∧
  st.extra.log = (fun _ => none) ∧
  st.extra.checkpoints = ∅ ∧
  st.extra.vouched = ∅ ∧
  st.extra.vouchedVals = ∅

noncomputable def frontierAt (wf : Runtime.Message → Bool) (st : State Private)
    (e : SeqNum) : NodeID → Counter :=
  cntsAt wf st.extra.log st.extra.params.issuers e

def AdvanceOk (st : State Private) (n : Node) (a : Advance) : Prop :=
  n.exec ≤ a.stepped ∧
  (∀ k : Nat, k < a.stepped → Dafny.IMap.Mem st.extra.log k) ∧
  ∀ c, a.install = some c → a.stepped < c.1 ∧ c ∈ st.extra.checkpoints ∧
    ∀ k : Nat, k < c.1 → Dafny.IMap.Mem st.extra.log k

noncomputable def advancedAt (pcall : PrivateCall Private) (st : State Private)
    (id : NodeID) (evt : Event) (chk : ReplicatedLogServiceAPI.CheckQ) (n : Node) :
    Option Advance :=
  match evt with
  | .message _ _ =>
    match pcall.advance st.extra.priv id evt chk with
    | some a => if AdvanceOk st n a then some a else none
    | none => none
  | _ => none

def steppedOf (a : Option Advance) (n : Node) : SeqNum :=
  match a with
  | some a => a.stepped
  | none => n.exec

def reachOf (a : Option Advance) (n : Node) : SeqNum :=
  match a with
  | some a => a.reach
  | none => n.exec

noncomputable def cast_ (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) :
    Option (SeqNum × List Counter × Runtime.Message) :=
  match tr.base with
  | .local_ dest ctx l =>
    if (match l with | .timeout _ => True | _ => False) then
      none
    else
      ifHonest st.nodes dest (fun node =>
        let s := steppedOf (advancedAt pcall st dest
          (EnumeratedNetwork.transitionEvent crypto tr.base) ctx.checkRequest node)
          node
        if 0 < st.extra.params.period ∧ node.exec < s ∧
            s % st.extra.params.period = 0 then
          some (s, counterList (frontierAt wf st s) st.extra.params.issuers,
              ctx.snapshot ())
        else
          none) none
  | .global _ => none

noncomputable def nextCheckpoints (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) :
    Set (SeqNum × List Counter × Runtime.Message) :=
  match tr.base with
  | .local_ _ _ _ =>
    match cast_ wf pcall crypto st tr with
    | some cv => st.extra.checkpoints ∪ {cv}
    | none => st.extra.checkpoints
  | .global _ => st.extra.checkpoints

noncomputable def nextBase (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  { st.extra with priv := tr.abs.priv, log := nextLog st tr,
                  checkpoints := nextCheckpoints wf pcall crypto st tr,
                  vouched := nextVouched st tr,
                  vouchedVals := nextVouchedVals st tr }

def RoomFor (st : State Private) (node : Node) (cnt : NodeID → Counter)
    (k : CoreAPI.Key) : Prop :=
  let kept := node.held.filter (fun k => k.2 ≥ cnt k.1)
  k.1 < st.extra.params.issuers ∧
  k ∉ node.held ∧
  k.2 ≥ cnt k.1 ∧
  kept.card < st.extra.params.capacity ∧
  ReplicatedLogServiceAPI.heldOf kept k.1 < st.extra.params.allotment

def AdmitOk (wf : Runtime.Message → Bool) (st : State Private) (node : Node)
    (cnt : NodeID → Counter) (c : CoreAPI.Candidate) : Prop :=
  RoomFor st node cnt c.key ∧
  wf (ClientValueCodec.decode c.val).pay = true ∧
  c.ok () = true

def RelayOk (st : State Private) (ctx : ReplicatedLogServiceAPI.Context)
    (node : Node) (cnt : NodeID → Counter) (k : CoreAPI.Key) : Prop :=
  RoomFor st node cnt k ∧
  ∃ p v, ctx.checkRequest p () = some v ∧ ReplicatedLogServiceAPI.keyOfVal v = k

noncomputable def nextNodeLocal (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) (node : Node) : Node :=
  match tr.base with
  | .local_ dest ctx l =>
    match l with
    | .timeout _ => node
    | _ =>
      let a := advancedAt pcall st dest
        (EnumeratedNetwork.transitionEvent crypto tr.base) ctx.checkRequest node
      let cs := frontierAt wf st (steppedOf a node)
      let e' := reachOf a node
      let handoff : Finset CoreAPI.Key :=
        match l, ctx.incoming () with
        | .interrupt, some c => if AdmitOk wf st node cs c then {c.key} else ∅
        | _, _ => ∅
      let relay : Finset CoreAPI.Key :=
        match l, tr.abs.relayed with
        | .message _ _ _ _, some k => if RelayOk st ctx node cs k then {k} else ∅
        | _, _ => ∅
      { exec := e',
        held := (node.held ∪ handoff ∪ relay).filter
          (fun k => k.2 ≥ frontierAt wf st e' k.1) }
  | .global _ => node

noncomputable def nextNode (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) (id : NodeID)
    (node : Node) : Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if dest = id then
      nextNodeLocal wf pcall crypto st tr node
    else
      node
  | .global _ => node

def contextStep : (sig (PrivParams := PrivParams)
      (Codec.Bytes Message → PrivateCall Private) Private
      Message).ContextStep Nonce :=
  some fun _ _ _ => ContextStep

def AdvanceEnabled (wf : Runtime.Message → Bool) (st : State Private)
    (h src : NodeID) : Prop :=
  (∃ node, HonestNode st.nodes h node ∧
    (∃ k, (src, k) ∈ node.held) ∧
    ((∃ m mnode, HonestNode st.nodes m mnode ∧
        frontierAt wf st node.exec src < frontierAt wf st mnode.exec src) ∨
      ∀ m mnode, HonestNode st.nodes m mnode →
        frontierAt wf st mnode.exec src = frontierAt wf st node.exec src ∧
        (src, frontierAt wf st node.exec src) ∈ mnode.held)) ∧
  ReplicatedLogServiceAPI.ServiceConfigured st.extra.params.issuers st.extra.params ∧
  CastsAgree st ∧
  st.stable = true

noncomputable def Fair (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (task : Task) (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match task with
  | .advanceF h src =>
    ∀ node, HonestNode st.nodes h node → AdvanceEnabled wf st h src →
      match tr.base with
      | .local_ dest _ (.message _ _ _ _) =>
        dest = h ∧
        frontierAt wf st node.exec src <
          frontierAt wf st (nextNodeLocal wf pcall crypto st tr node).exec src
      | _ => False

noncomputable def QueryValidHelper (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (st : State Private) (id : NodeID)
    (evt : Event) (query : ReplicatedLogServiceAPI.Query) (node : Node) : Prop :=
  (∀ chk, query.delivered chk =
    match advancedAt pcall st id evt chk node with
    | some a => cmdsOf wf st.extra.log st.extra.params.issuers node.exec a.stepped
    | none => []) ∧
  (∀ chk, query.install chk =
    match advancedAt pcall st id evt chk node with
    | some a => a.install
    | none => none)

noncomputable def QueryValid (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (st : State Private) (id : NodeID)
    (evt : Event) (query : ReplicatedLogServiceAPI.Query) : Prop :=
  ifHonest st.nodes id (QueryValidHelper wf pcall st id evt query) True

noncomputable def spec (wf : Runtime.Message → Bool) :
    Vertex (Codec.Bytes Message → PrivateCall Private) PrivParams Private
      Message Nonce :=
  ProofBuilder.Vertex.build
    { Init := fun _ _ => Init,
      Qyp := fun _ codec pcall0 => QueryValid wf (pcall0 codec),
      extra' := fun crypto codec pcall0 => nextBase wf (pcall0 codec) crypto,
      node' := fun crypto codec pcall0 => nextNode wf (pcall0 codec) crypto,
      Fair := fun crypto codec pcall0 => Fair wf (pcall0 codec) crypto }

noncomputable def proofSpec (wf : Runtime.Message → Bool) : ProofBuilder.Spec
      (sig (PrivParams := PrivParams)
        (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec wf }

end AbstractReplicatedLogService
