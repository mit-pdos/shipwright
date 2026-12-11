import Framework.EnumeratedNetwork

open Runtime (NodeID PublicKey Time Event Future)

namespace Network

abbrev Message := Runtime.Message

abbrev Signature := Runtime.Message

abbrev PreSignature (Nonce : Type) := PublicKey × Message × Nonce

structure Cryptosystem (Nonce : Type) where
  directory : Runtime.Directory
  sig : PreSignature Nonce → Signature
  hash : Message → Message
  unhash : Message → Message
  unhash_hash : ∀ m, unhash (hash m) = m

theorem Cryptosystem.hash_injective {Nonce : Type} (crypto : Cryptosystem Nonce)
    {m m' : Message} (h : crypto.hash m = crypto.hash m') : m = m' := by
  rw [← crypto.unhash_hash m, ← crypto.unhash_hash m', h]

def ValidSig {Nonce : Type} (crypto : Cryptosystem Nonce) (src : PublicKey)
    (msg : Message) (sig : Signature) : Prop :=
  ∃ nonce, sig = crypto.sig (src, msg, nonce)

structure Envelope where
  src : PublicKey
  msg : Message
  deriving DecidableEq, Repr, Inhabited

abbrev LazySignature := Message

structure MessageEvent where
  created : Nat
  dest : PublicKey
  src : PublicKey
  msg : Message
  sigs : List LazySignature
  deriving DecidableEq, Repr, Inhabited

structure Schedule where
  stable : Bool
  delay : Time
  time : Time
  signed : Finset Envelope
  pendingm : Finset MessageEvent
  donet : Dafny.Map PublicKey Time
  deriving DecidableEq, Inhabited

structure State (Node : Type) where
  sched : Schedule
  nodes : PublicKey → Option Node
  deriving Inhabited

def InitSched (sched : Schedule) : Prop :=
  sched.time = 0 ∧
  sched.signed.card = 0 ∧
  sched.pendingm.card = 0 ∧
  sched.donet.size = 0

def initNodes {Parameters Node : Type}
    (init : Runtime.Initializer Parameters Node)
    (params : PublicKey → Option Parameters) (dir : Runtime.Directory) :
    PublicKey → Option Node :=
  fun k => if k ∈ dir.keys then (params k).map init else none

def Init {Parameters Node Nonce : Type}
    (init : Runtime.Initializer Parameters Node) (crypto : Cryptosystem Nonce)
    (params : PublicKey → Option Parameters) (st : State Node) : Prop :=
  InitSched st.sched ∧
  st.nodes = initNodes init params crypto.directory

def honestNodes {Node : Type} (nodes : PublicKey → Option Node) :
    PublicKey → Bool :=
  fun k => (nodes k).isSome

abbrev GlobalTransition := EnumeratedNetwork.GlobalTransition

abbrev Transmission := EnumeratedNetwork.Transmission

inductive LocalTransition (Nonce : Type) where
  | interrupt
  | timeout (time : Time)
  | message (created : Time) (src : PublicKey) (msg : Message)
      (presigs : List (Message × Nonce))
  deriving DecidableEq, Repr, Inhabited

inductive Transition (Context Nonce : Type) where
  | global (g : GlobalTransition)
  | local_ (dest : PublicKey) (ctx : Context) (l : LocalTransition Nonce)
  deriving DecidableEq, Repr, Inhabited

def TimeoutDeliveryComplete (sched : Schedule) (dir : Runtime.Directory)
    (id : PublicKey) : Prop :=
  sched.stable = true ∧ id ∈ dir.keys → id ∈ sched.donet ∧
    sched.time ≤ sched.donet.get! id + sched.delay

def TimeoutDeliveriesComplete (sched : Schedule) (dir : Runtime.Directory) :
    Prop :=
  ∀ id : PublicKey, TimeoutDeliveryComplete sched dir id

def MessageDeliveriesComplete (sched : Schedule) (dir : Runtime.Directory) :
    Prop :=
  ∀ evt, evt ∈ sched.pendingm ∧ evt.dest ∈ dir.keys →
    sched.time ≤ evt.created + sched.delay

def TickOk (sched : Schedule) (dir : Runtime.Directory) : Prop :=
  MessageDeliveriesComplete sched dir ∧ TimeoutDeliveriesComplete sched dir

def TransitionOk {Node Context Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : State Node) (trans : Transition Context Nonce) : Prop :=
  match trans with
  | .global g =>
    (match g with | .tick => True | _ => False) →
        TickOk st.sched crypto.directory
  | .local_ dest _ l =>
    dest ∈ crypto.directory.keys ∧
    (st.nodes dest).isSome = true ∧
    (match l with
     | .timeout time => time ≤ st.sched.time
     | .message _ src _ _ => src ∈ crypto.directory.keys
     | _ => True)

abbrev Buffer := EnumeratedNetwork.Buffer

open Classical in
noncomputable def verify {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : PublicKey → Bool)
    (signed : Finset Envelope) (src : PublicKey) (msg : Message)
    (sig : Signature) : Future :=
  { force := fun () =>
    decide (src ∈ crypto.directory.keys ∧ ValidSig crypto src msg sig ∧
      (honest src = true → Envelope.mk src msg ∈ signed)) }

abbrev API (Nonce : Type) := EnumeratedNetwork.API Nonce

open Classical in
noncomputable def procedures {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : PublicKey → Bool) (signed : Finset Envelope) (time : Time) :
    API Nonce :=
  { sign := EnumeratedNetwork.sign, verify := verify crypto honest signed,
      hash := crypto.hash, transmit := EnumeratedNetwork.transmit, clock := EnumeratedNetwork.clock time }

abbrev Handler (Node Context Nonce : Type) := EnumeratedNetwork.Handler Node Context Nonce

def signMessages {Nonce : Type} (crypto : Cryptosystem Nonce)
    (presigs : List (Message × Nonce)) (src : PublicKey) : List Signature :=
  Dafny.Seq.gen presigs.length (fun i : Fin presigs.length =>
    crypto.sig (src, presigs[i].1, presigs[i].2))

abbrev presigsMessages {Nonce : Type} := @EnumeratedNetwork.presigsMessages Nonce

def sealMessages (transmits : Finset Transmission) (src : PublicKey) :
    Finset Envelope :=
  transmits.biUnion (fun transmit =>
    Dafny.Set.ofFn transmit.sigs.length
        (fun i => Envelope.mk src transmit.sigs[i]!))

def transmitMessages {Nonce : Type} (crypto : Cryptosystem Nonce)
    (transmits : Finset Transmission) (src : PublicKey) (time : Nat) :
    Finset MessageEvent :=
  transmits.biUnion (fun xmit =>
    match crypto.directory.keyOfAddress? xmit.dest with
    | some dest =>
      {{ created := time, dest := dest, src := src, msg := xmit.msg,
          sigs := xmit.sigs }}
    | none => ∅)

def schedTransmit {Nonce : Type} (crypto : Cryptosystem Nonce)
    (sched : Schedule) (transmits : Finset Transmission) (src : PublicKey) :
    Schedule :=
  let signing := sealMessages transmits src
  let signed := sched.signed ∪ signing
  if sched.stable then
    let mevts := transmitMessages crypto transmits src sched.time
    { sched with signed := signed, pendingm := sched.pendingm ∪ mevts }
  else
    { sched with signed := signed }

def schedHandle {Argument Nonce : Type} (dir : Runtime.Directory)
    (sched : Schedule) (trans : Transition Argument Nonce) : Schedule :=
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
    if dest ∈ dir.keys then
      if time ≤ sched.time then
        if dest ∉ sched.donet ∨ time > sched.donet.get! dest then
          { sched with donet := sched.donet.insert dest time }
        else
          sched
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
    (crypto : Cryptosystem Nonce)
    (handle : Handler Node Context Nonce) (st : State Node)
    (trans : Transition Context Nonce) : State Node :=
  if h : ¬ TransitionOk crypto st trans then
    match trans with
    | .local_ _ _ (.message ..) | .local_ _ _ (.timeout _) =>
      { st with sched := schedHandle crypto.directory st.sched trans }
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
      let r := handle ((st.nodes dest).get hok.2.1) input
      let node := r.1
      let buf := r.2
      let nodes := Function.update st.nodes dest (some node)
      let sched :=
          schedTransmit crypto
          (schedHandle crypto.directory st.sched (Transition.local_ dest ctx l))
          buf dest
      { st with sched := sched, nodes := nodes }

noncomputable def next {Node Context Nonce : Type} (crypto : Cryptosystem Nonce)
    (handle : Handler Node Context Nonce) (st : State Node)
    (trans : Transition Context Nonce) : State Node :=
  nextState crypto handle st trans

inductive Task where
  | stabilizeF
  | tickF
  | timeoutF (dest : PublicKey)
  | messageF (mevt : MessageEvent)
  deriving DecidableEq, Repr, Inhabited

def Fair {Node Argument Nonce : Type} (crypto : Cryptosystem Nonce)
    (task : Task) (st : State Node) (trans : Transition Argument Nonce) :
    Prop :=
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
      tdest ∈ crypto.directory.keys ∧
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
  EnumeratedNetwork.Program Parameters Node Context

noncomputable def spec {Parameters Node Context Nonce : Type}
    (prog : Program Parameters Node Context) (crypto : Cryptosystem Nonce)
    (params : PublicKey → Option Parameters) :
    TerminalSpec.T (State Node) (Transition Context Nonce) Task :=
  { Init := Init prog.init crypto params, next := next crypto prog.handle,
      Fair := Fair crypto }

def Cryptosystem.ranked {Nonce : Type} (crypto : Cryptosystem Nonce) :
    EnumeratedNetwork.Cryptosystem Nonce :=
  { members := crypto.directory.toMembers,
    sig := fun (i, m, n) =>
      crypto.sig ((crypto.directory.key? i).getD default, m, n),
    hash := crypto.hash, unhash := crypto.unhash,
    unhash_hash := crypto.unhash_hash }

def Cryptosystem.addresses {Nonce : Type} (crypto : Cryptosystem Nonce) :
    EnumeratedNetwork.Addresses crypto.ranked.members :=
  crypto.directory.addr

@[simp] theorem Cryptosystem.ranked_members {Nonce : Type}
    (crypto : Cryptosystem Nonce) :
    crypto.ranked.members = crypto.directory.toMembers :=
  rfl

@[simp] theorem Cryptosystem.ranked_directory {Nonce : Type}
    (crypto : Cryptosystem Nonce) :
    crypto.ranked.directory crypto.addresses = crypto.directory :=
  rfl

@[simp] theorem Cryptosystem.ranked_hash {Nonce : Type}
    (crypto : Cryptosystem Nonce) : crypto.ranked.hash = crypto.hash :=
  rfl

@[simp] theorem Cryptosystem.ranked_sig {Nonce : Type}
    (crypto : Cryptosystem Nonce) (i : NodeID) (m : Message) (n : Nonce) :
    crypto.ranked.sig (i, m, n) =
      crypto.sig ((crypto.directory.key? i).getD default, m, n) :=
  rfl

def LocalTransition.ranked {Nonce : Type} (dir : Runtime.Directory) :
    LocalTransition Nonce → EnumeratedNetwork.LocalTransition Nonce
  | .interrupt => .interrupt
  | .timeout time => .timeout time
  | .message created src msg presigs =>
    .message created ((dir.rank? src).getD dir.size) msg presigs

def LocalTransition.inert {Nonce : Type} (dir : Runtime.Directory)
    (dest : PublicKey) : LocalTransition Nonce → Bool
  | .interrupt => false
  | .timeout _ => decide (dest ∉ dir.keys)
  | .message _ src _ _ => decide (src ∉ dir.keys)

def Transition.ranked {Context Nonce : Type} (dir : Runtime.Directory) :
    Transition Context Nonce → EnumeratedNetwork.Transition Context Nonce
  | .global g => .global g
  | .local_ dest ctx l =>
    if l.inert dir dest then .global .noop
    else .local_ ((dir.rank? dest).getD dir.size) ctx (l.ranked dir)

@[simp] theorem Transition.ranked_global {Context Nonce : Type}
    (dir : Runtime.Directory) (g : GlobalTransition) :
    (Transition.global (Context := Context) (Nonce := Nonce) g).ranked dir =
      .global g :=
  rfl

theorem Transition.ranked_local_ {Context Nonce : Type}
    (dir : Runtime.Directory) (dest : PublicKey) (ctx : Context)
    (l : LocalTransition Nonce) :
    (Transition.local_ dest ctx l).ranked dir =
      if l.inert dir dest then .global .noop
      else .local_ ((dir.rank? dest).getD dir.size) ctx (l.ranked dir) :=
  rfl

def Params.ranked {Parameters : Type} (dir : Runtime.Directory)
    (params : PublicKey → Option Parameters) : List (Option Parameters) :=
  dir.ranked.map params

@[simp] theorem Params.length_ranked {Parameters : Type}
    (dir : Runtime.Directory) (params : PublicKey → Option Parameters) :
    (Params.ranked dir params).length = dir.size := by
  simp [Params.ranked]

def Params.mask {Parameters : Type} (honest : PublicKey → Bool)
    (records : PublicKey → Option Parameters) : PublicKey → Option Parameters :=
  fun k => if honest k then records k else none

theorem Params.ranked_mask {Parameters : Type} (dir : Runtime.Directory)
    (honest : PublicKey → Bool) (records : PublicKey → Option Parameters) :
    Params.ranked dir (Params.mask honest records) =
      dir.ranked.map fun k => if honest k then records k else none := rfl

end Network
