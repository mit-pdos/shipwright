import Mathlib.Data.Finset.Union
import Framework.Dafny.Core
import Framework.Dafny.Map
import Framework.Rank
import Framework.Runtime
import Framework.Directory
import Framework.Spec

open Runtime (NodeID Time Event Future)

namespace EnumeratedNetwork

abbrev Message := Runtime.Message

abbrev Signature := Runtime.Message

abbrev PreSignature (Nonce : Type) := NodeID × Message × Nonce

structure Cryptosystem (Nonce : Type) where
  members : Runtime.Members
  sig : PreSignature Nonce → Signature
  hash : Message → Message
  unhash : Message → Message
  unhash_hash : ∀ m, unhash (hash m) = m

theorem Cryptosystem.hash_injective {Nonce : Type} (crypto : Cryptosystem Nonce)
    {m m' : Message} (h : crypto.hash m = crypto.hash m') : m = m' := by
  rw [← crypto.unhash_hash m, ← crypto.unhash_hash m', h]

abbrev Addresses (m : Runtime.Members) :=
  {k // k ∈ m.keys} ↪ Runtime.Address

def Cryptosystem.directory {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Addresses crypto.members) : Runtime.Directory :=
  { toMembers := crypto.members, addr := addr }

@[simp] theorem Cryptosystem.directory_toMembers {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : Addresses crypto.members) :
    (crypto.directory addr).toMembers = crypto.members :=
  rfl

theorem Cryptosystem.members_eq_of_directory {Nonce : Type}
    {crypto : Cryptosystem Nonce} {addr : Addresses crypto.members}
    {d : Runtime.Directory} (h : crypto.directory addr = d) :
    crypto.members = d.toMembers := by
  rw [← h]; rfl

@[simp] theorem Cryptosystem.directory_keys {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : Addresses crypto.members) :
    (crypto.directory addr).keys = crypto.members.keys :=
  rfl

def ValidSig {Nonce : Type} (crypto : Cryptosystem Nonce) (src : NodeID)
    (msg : Message) (sig : Signature) : Prop :=
  ∃ nonce, sig = crypto.sig (src, msg, nonce)

structure Envelope where
  src : NodeID
  msg : Message
  deriving DecidableEq, Repr, Inhabited

abbrev LazySignature := Message

structure MessageEvent where
  created : Nat
  dest : Nat
  src : Nat
  msg : Message
  sigs : List LazySignature
  deriving DecidableEq, Repr, Inhabited

structure Schedule where
  stable : Bool
  delay : Time
  time : Time
  signed : Finset Envelope
  pendingm : Finset MessageEvent
  donet : Dafny.Map NodeID Time
  deriving DecidableEq, Inhabited

structure State (Node : Type) where
  sched : Schedule
  nodes : List (Option Node)
  deriving DecidableEq, Inhabited

def InitSched (size : Nat) (sched : Schedule) : Prop :=
  sched.time = 0 ∧
  sched.signed.card = 0 ∧
  sched.pendingm.card = 0 ∧
  sched.donet.size = 0

def initNodes {Parameters Node : Type}
    (init : Runtime.Initializer Parameters Node)
    (params : List (Option Parameters)) : List (Option Node) :=
  Dafny.Seq.gen params.length (fun id : Fin params.length =>
    match params[id] with
    | some p => some (init p)
    | none => none)

def Init {Parameters Node : Type} (init : Runtime.Initializer Parameters Node)
    (params : List (Option Parameters)) (st : State Node) : Prop :=
  InitSched params.length st.sched ∧
  st.nodes = initNodes init params

def honestNodes {Node : Type} (nodes : List (Option Node)) : List Bool :=
  nodes.map Option.isSome

theorem honestNodes_spec {Node : Type} (nodes : List (Option Node)) :
    nodes.length = (honestNodes nodes).length := by
  simp [honestNodes]

inductive GlobalTransition where
  | stabilize
  | tick
  | noop
  deriving DecidableEq, Repr, Inhabited

structure Transmission where
  dest : Runtime.Address
  msg : Message
  sigs : List LazySignature
  deriving DecidableEq, Repr, Inhabited

inductive LocalTransition (Nonce : Type) where
  | interrupt
  | timeout (time : Time)
  | message (created : Time) (src : NodeID) (msg : Message)
      (presigs : List (Message × Nonce))
  deriving DecidableEq, Repr, Inhabited

inductive Transition (Context Nonce : Type) where
  | global (g : GlobalTransition)
  | local_ (dest : Nat) (ctx : Context) (l : LocalTransition Nonce)
  deriving DecidableEq, Repr, Inhabited

def TimeoutDeliveryComplete (sched : Schedule) (size : Nat) (id : Nat) : Prop :=
  sched.stable = true ∧ id < size → id ∈ sched.donet ∧
    sched.time ≤ sched.donet.get! id + sched.delay

def TimeoutDeliveriesComplete (sched : Schedule) (size : Nat) : Prop :=
  ∀ id : Nat, TimeoutDeliveryComplete sched size id

def MessageDeliveriesComplete (sched : Schedule) (size : Nat) : Prop :=
  ∀ evt, evt ∈ sched.pendingm ∧ evt.dest < size →
    sched.time ≤ evt.created + sched.delay

def TickOk (sched : Schedule) (size : Nat) : Prop :=
  MessageDeliveriesComplete sched size ∧ TimeoutDeliveriesComplete sched size

def TransitionOk {Node Context Nonce : Type} (st : State Node)
    (trans : Transition Context Nonce) : Prop :=
  match trans with
  | .global g =>
    (match g with | .tick => True | _ => False) →
        TickOk st.sched st.nodes.length
  | .local_ dest _ l =>
    dest < st.nodes.length ∧
    st.nodes[dest]!.isSome = true ∧
    (match l with | .timeout time => time ≤ st.sched.time | _ => True)

abbrev Buffer := Finset Transmission

def sign (msg : Message) : LazySignature :=
  msg

open Classical in
noncomputable def verify {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool)
    (signed : Finset Envelope) (src : NodeID) (msg : Message)
    (sig : Signature) : Future :=
  { force := fun () =>
    decide (ValidSig crypto src msg sig ∧
      (src < honest.length ∧ honest[src]! = true →
          Envelope.mk src msg ∈ signed)) }

def transmit (buf : Buffer) (dest : Runtime.Address) (msg : Message)
    (sigs : List LazySignature) : Buffer :=
  buf ∪ {{ dest := dest, msg := msg, sigs := sigs }}

noncomputable def verifyKey {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (signed : Finset Envelope) (pk : Runtime.PublicKey)
    (msg : Message) (sig : Signature) : Future :=
  match crypto.members.rank? pk with
  | some src => verify crypto honest signed src msg sig
  | none => { force := fun () => false }

abbrev API (_Nonce : Type) := Runtime.Procedures Buffer LazySignature

def clock (time : Time) (_ : Unit) : Time :=
  time

open Classical in
noncomputable def procedures {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (signed : Finset Envelope) (time : Time) : API Nonce :=
  { sign := EnumeratedNetwork.sign, verify := EnumeratedNetwork.verifyKey crypto honest signed,
      hash := crypto.hash, transmit := EnumeratedNetwork.transmit, clock := EnumeratedNetwork.clock time }

abbrev Handler (Node Context _Nonce : Type) :=
    Runtime.Handler Node Buffer Context LazySignature

def signMessages {Nonce : Type} (crypto : Cryptosystem Nonce)
    (presigs : List (Message × Nonce)) (src : Nat) : List Signature :=
  Dafny.Seq.gen presigs.length (fun i : Fin presigs.length =>
    crypto.sig (src, presigs[i].1, presigs[i].2))

def presigsMessages {Nonce : Type} (presigs : List (Message × Nonce)) :
    List Message :=
  Dafny.Seq.gen presigs.length (fun i : Fin presigs.length => presigs[i].1)

theorem presigsMessages_spec {Nonce : Type} (presigs : List (Message × Nonce)) :
    (presigsMessages presigs).length = presigs.length := by
  simp [presigsMessages]

def sealMessages (transmits : Finset Transmission) (src : Nat) :
    Finset Envelope :=
  transmits.biUnion (fun transmit =>
    Dafny.Set.ofFn transmit.sigs.length
        (fun i => Envelope.mk src transmit.sigs[i]!))

def transmitMessages {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Addresses crypto.members) (transmits : Finset Transmission) (src : Nat) (time : Nat) :
    Finset MessageEvent :=
  transmits.biUnion (fun xmit =>
    match ((crypto.directory addr).keyOfAddress? xmit.dest).bind
        crypto.members.rank? with
    | some dest =>
      {{ created := time, dest := dest, src := src, msg := xmit.msg,
          sigs := xmit.sigs }}
    | none => ∅)

def schedTransmit {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Addresses crypto.members)
    (sched : Schedule) (transmits : Finset Transmission) (src : Nat) :
    Schedule :=
  let signing := sealMessages transmits src
  let signed := sched.signed ∪ signing
  if sched.stable then
    let mevts := transmitMessages crypto addr transmits src sched.time
    { sched with signed := signed, pendingm := sched.pendingm ∪ mevts }
  else
    { sched with signed := signed }

def schedHandle {Argument Nonce : Type} (sched : Schedule)
    (trans : Transition Argument Nonce) : Schedule :=
  match trans with
  | .local_ dest _ (.message created src msg presigs) =>
    let sigs := presigsMessages presigs
    let mevt : MessageEvent :=
      { created := created,
        dest := dest,
        src := src,
        msg := msg,
        sigs := sigs }
    { sched with pendingm := sched.pendingm \ {mevt} }
  | .local_ dest _ (.timeout time) =>
    if time ≤ sched.time then
      if dest ∉ sched.donet ∨ time > sched.donet.get! dest then
        { sched with donet := sched.donet.insert dest time }
      else
        sched
    else
      sched
  | _ => sched

def transitionEvent {Argument Nonce : Type} (crypto : Cryptosystem Nonce)
    (trans : Transition Argument Nonce) : Event :=
  match trans with
  | .local_ _ _ .interrupt => .interrupt
  | .local_ _ _ (.timeout time) => .timeout time
  | .local_ _ _ (.message _ src msg presigs) =>
    let sigs := signMessages crypto presigs src
    .message msg sigs
  | _ =>
    .interrupt

open Classical in
noncomputable def nextState {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : Addresses crypto.members)
    (handle : Handler Node Context Nonce) (st : State Node)
    (trans : Transition Context Nonce) : State Node :=
  if h : ¬ TransitionOk st trans then
    match trans with
    | .local_ _ _ (.message ..) | .local_ _ _ (.timeout _) =>
      { st with sched := schedHandle st.sched trans }
    | _ => st
  else
    match trans, of_not_not h with
    | .global g, _ =>
      match g with
      | .stabilize => { st with sched := { st.sched with stable := true } }
      | .tick =>
        { st with sched := { st.sched with time := st.sched.time + 1 } }
      | .noop => st
    | .local_ dest ctx l, hok =>
      let evt := transitionEvent crypto (Transition.local_ dest ctx l)
      let time := if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0
      let procs := procedures crypto (honestNodes st.nodes) st.sched.signed time
      let input : Runtime.Input Buffer Context LazySignature :=
        { sys := procs, env := ∅, ctx := ctx, evt := evt }
      let r := handle (st.nodes[dest]!.get hok.2.1) input
      let node := r.1
      let buf := r.2
      let nodes := st.nodes.set dest (some node)
      let sched :=
          schedTransmit crypto addr
          (schedHandle st.sched (Transition.local_ dest ctx l)) buf dest

      { st with sched := sched, nodes := nodes }

noncomputable def next {Node Context Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Addresses crypto.members)
    (handle : Handler Node Context Nonce) (st : State Node)
    (trans : Transition Context Nonce) : State Node :=
  nextState crypto addr handle st trans

inductive Task where
  | stabilizeF
  | tickF
  | timeoutF (dest : NodeID)
  | messageF (mevt : MessageEvent)
  deriving DecidableEq, Repr, Inhabited

def Fair {Node Argument Nonce : Type} (task : Task) (st : State Node)
    (trans : Transition Argument Nonce) : Prop :=
  match task with
  | .stabilizeF =>
    match trans with
    | .global .stabilize => True
    | _ => False
  | .tickF =>
    match trans with
    | .global .tick => True
    | _ => False
  | .timeoutF tdest =>
    match trans with
    | .local_ dest _ (.timeout time) =>
      dest = tdest ∧
      tdest < st.nodes.length ∧
      time ≤ st.sched.time
          ∧
      (tdest ∈ st.sched.donet → time > st.sched.donet.get! tdest)
    | _ => False
  | .messageF mevt =>
    match trans with
    | .local_ dest _ (.message created src msg presigs) =>
      mevt ∈ st.sched.pendingm ∧
      dest = mevt.dest ∧
      created = mevt.created ∧
      src = mevt.src ∧
      msg = mevt.msg ∧
      presigsMessages presigs = mevt.sigs
    | _ => False

abbrev Program (Parameters Node Context : Type) :=
  Runtime.Program Parameters Node Buffer Context LazySignature

noncomputable def spec {Parameters Node Context Nonce : Type}
    (prog : Program Parameters Node Context) (crypto : Cryptosystem Nonce)
    (addr : Addresses crypto.members) (params : List (Option Parameters)) :
    TerminalSpec.T (State Node) (Transition Context Nonce) Task :=
  { Init := Init prog.init params,
      next := EnumeratedNetwork.next crypto addr prog.handle,
      Fair := Fair }

end EnumeratedNetwork
