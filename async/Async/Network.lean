import Mathlib.Data.Finset.Union
import Framework.EnumeratedNetwork
import Async.Runtime

open Runtime (NodeID)
open Async.Runtime (Event Future)

namespace Async.Network

export EnumeratedNetwork (Message Signature PreSignature Addresses initNodes
  honestNodes honestNodes_spec)

open EnumeratedNetwork (Envelope)

structure Cryptosystem (Nonce : Type) extends EnumeratedNetwork.Cryptosystem
    Nonce
    where
  share : PreSignature Nonce → Signature
  combined : Message → Signature
  threshold : Nat

abbrev ValidSig {Nonce : Type} (crypto : Cryptosystem Nonce) (src : NodeID)
    (msg : Message) (sig : Signature) : Prop :=
  EnumeratedNetwork.ValidSig crypto.toCryptosystem src msg sig

def ValidShare {Nonce : Type} (crypto : Cryptosystem Nonce) (src : NodeID)
    (msg : Message) (s : Signature) : Prop :=
  ∃ nonce, s = crypto.share (src, msg, nonce)

inductive LazySignature where
  | sig (msg : Message)
  | share (msg : Message)
  deriving DecidableEq, Repr, Inhabited

def LazySignature.sigMessages (sigs : List LazySignature) : List Message :=
  sigs.filterMap fun | .sig msg => some msg | .share _ => none

def LazySignature.shareMessages (sigs : List LazySignature) : List Message :=
  sigs.filterMap fun | .sig _ => none | .share msg => some msg

structure MessageEvent where
  dest : Nat
  src : Nat
  msg : Message
  sigs : List LazySignature
  deriving DecidableEq, Repr, Inhabited

structure Schedule where
  signed : Finset Envelope
  shared : Finset Envelope
  pendingm : Finset MessageEvent
  deriving DecidableEq, Inhabited

structure State (Node : Type) where
  sched : Schedule
  nodes : List (Option Node)
  deriving DecidableEq, Inhabited

def InitSched (size : Nat) (sched : Schedule) : Prop :=
  sched.signed.card = 0 ∧
  sched.shared.card = 0 ∧
  sched.pendingm.card = 0

def Init {Parameters Node : Type}
    (init : Async.Runtime.Initializer Parameters Node)
    (params : List (Option Parameters)) (st : State Node) : Prop :=
  InitSched params.length st.sched ∧
  st.nodes = initNodes init params

inductive GlobalTransition where
  | noop
  deriving DecidableEq, Repr, Inhabited

structure Transmission where
  dest : Runtime.Address
  msg : Message
  sigs : List LazySignature
  deriving DecidableEq, Repr, Inhabited

inductive LocalTransition (Nonce : Type) where
  | interrupt
  | message (src : NodeID) (msg : Message)
      (presigs : List (LazySignature × Nonce))
  deriving DecidableEq, Repr, Inhabited

inductive Transition (Context Nonce : Type) where
  | global (g : GlobalTransition)
  | local_ (dest : Nat) (ctx : Context) (l : LocalTransition Nonce)
  deriving DecidableEq, Repr, Inhabited

def TransitionOk {Node Context Nonce : Type} (st : State Node)
    (trans : Transition Context Nonce) : Prop :=
  match trans with
  | .global _ => True
  | .local_ dest _ _ =>
    dest < st.nodes.length ∧
    st.nodes[dest]!.isSome = true

abbrev Buffer := Finset Transmission

def sign (msg : Message) : LazySignature :=
  .sig msg

def signShare (msg : Message) : LazySignature :=
  .share msg

noncomputable abbrev verify {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (signed : Finset Envelope) (src : NodeID)
    (msg : Message) (sig : Signature) : Future :=
  EnumeratedNetwork.verify crypto.toCryptosystem honest signed src msg sig

noncomputable abbrev verifyKey {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (signed : Finset Envelope) (pk : Runtime.PublicKey)
    (msg : Message) (sig : Signature) : Future :=
  EnumeratedNetwork.verifyKey crypto.toCryptosystem honest signed pk msg sig

open Classical in
noncomputable def verifyShare {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (shared : Finset Envelope) (src : NodeID)
    (msg : Message) (s : Signature) : Future :=
  { force := fun () =>
    decide (ValidShare crypto src msg s ∧
      (src < honest.length ∧ honest[src]! = true →
          Envelope.mk src msg ∈ shared)) }

noncomputable def verifyShareKey {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (shared : Finset Envelope) (pk : Runtime.PublicKey)
    (msg : Message) (s : Signature) : Future :=
  match crypto.members.rank? pk with
  | some src => verifyShare crypto honest shared src msg s
  | none => { force := fun () => false }

open Classical in
noncomputable def verifyThreshold {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (shared : Finset Envelope) (msg : Message)
    (ts : Signature) : Future :=
  { force := fun () =>
    decide (ts = crypto.combined msg ∧
      ∃ S : Finset NodeID, crypto.threshold ≤ S.card ∧
        ∀ i ∈ S, i < honest.length ∧
          (honest[i]! = true → Envelope.mk i msg ∈ shared)) }

open Classical in
noncomputable def combine {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (shared : Finset Envelope) (msg : Message)
    (shares : Dafny.Map NodeID Signature) : Option Signature :=
  let valid : Finset NodeID := shares.keys.filter fun i =>
    i < honest.length ∧ ∃ s, shares.get? i = some s ∧
      (verifyShare crypto honest shared i msg s).force () = true
  if crypto.threshold ≤ valid.card then some (crypto.combined msg) else none

theorem combine_verifyThreshold {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (shared : Finset Envelope) (msg : Message)
    (shares : Dafny.Map NodeID Signature) (ts : Signature)
    (h : combine crypto honest shared msg shares = some ts) :
    (verifyThreshold crypto honest shared msg ts).force () = true := by
  unfold combine at h
  dsimp only at h
  split at h
  · rename_i hcard
    obtain rfl := Option.some.inj h
    unfold verifyThreshold
    simp only [decide_eq_true_eq]
    refine ⟨trivial, _, hcard, fun i hi => ?_⟩
    obtain ⟨_, hlt, _, _, hv⟩ := Finset.mem_filter.1 hi
    unfold verifyShare at hv
    simp only [decide_eq_true_eq] at hv
    exact ⟨hlt, fun hh => hv.2 ⟨hlt, hh⟩⟩
  · cases h

theorem rank?_inj (m : Runtime.Members) :
    ∀ a b i, m.rank? a = some i → m.rank? b = some i → a = b := by
  intro a b i ha hb
  exact Option.some.inj ((Runtime.Members.key?_rank? ha).symm.trans
    (Runtime.Members.key?_rank? hb))

noncomputable def combineKey {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (shared : Finset Envelope) (msg : Message)
    (shares : Dafny.Map Runtime.PublicKey Signature) : Option Signature :=
  combine crypto honest shared msg
    (shares.rekey crypto.members.rank? (rank?_inj crypto.members))

theorem combineKey_verifyThreshold {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (shared : Finset Envelope) (msg : Message)
    (shares : Dafny.Map Runtime.PublicKey Signature) (ts : Signature)
    (h : combineKey crypto honest shared msg shares = some ts) :
    (verifyThreshold crypto honest shared msg ts).force () = true :=
  combine_verifyThreshold crypto honest shared msg _ ts h

def transmit (buf : Buffer) (dest : Runtime.Address) (msg : Message)
    (sigs : List LazySignature) : Buffer :=
  buf ∪ {{ dest := dest, msg := msg, sigs := sigs }}

abbrev API (_Nonce : Type) := Async.Runtime.Procedures Buffer LazySignature

open Classical in
noncomputable def procedures {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (signed shared : Finset Envelope) : API Nonce :=
  { sign := Async.Network.sign,
    verify := Async.Network.verifyKey crypto honest signed,
    hash := crypto.hash,
    transmit := Async.Network.transmit,
    threshold :=
      { signShare := Async.Network.signShare,
        verifyShare := Async.Network.verifyShareKey crypto honest shared,
        combine := Async.Network.combineKey crypto honest shared,
        verifyThreshold :=
          Async.Network.verifyThreshold crypto honest shared } }

abbrev Handler (Node Context _Nonce : Type) :=
    Async.Runtime.Handler Node Buffer Context LazySignature

def signMessages {Nonce : Type} (crypto : Cryptosystem Nonce)
    (presigs : List (LazySignature × Nonce)) (src : Nat) : List Signature :=
  Dafny.Seq.gen presigs.length (fun i : Fin presigs.length =>
    match presigs[i].1 with
    | .sig msg => crypto.sig (src, msg, presigs[i].2)
    | .share msg => crypto.share (src, msg, presigs[i].2))

def presigsMessages {Nonce : Type} (presigs : List (LazySignature × Nonce)) :
    List LazySignature :=
  Dafny.Seq.gen presigs.length (fun i : Fin presigs.length => presigs[i].1)

theorem presigsMessages_spec {Nonce : Type}
    (presigs : List (LazySignature × Nonce)) :
    (presigsMessages presigs).length = presigs.length := by
  simp [presigsMessages]

def sealMessages (transmits : Finset Transmission) (src : Nat) :
    Finset Envelope :=
  transmits.biUnion (fun transmit =>
    let msgs := LazySignature.sigMessages transmit.sigs
    Dafny.Set.ofFn msgs.length (fun i => Envelope.mk src msgs[i]!))

def sealShares (transmits : Finset Transmission) (src : Nat) :
    Finset Envelope :=
  transmits.biUnion (fun transmit =>
    let msgs := LazySignature.shareMessages transmit.sigs
    Dafny.Set.ofFn msgs.length (fun i => Envelope.mk src msgs[i]!))

def transmitMessages {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Addresses crypto.members) (transmits : Finset Transmission)
    (src : Nat) : Finset MessageEvent :=
  transmits.biUnion (fun xmit =>
    match ((crypto.directory addr).keyOfAddress? xmit.dest).bind
        crypto.members.rank? with
    | some dest =>
      {{ dest := dest, src := src, msg := xmit.msg, sigs := xmit.sigs }}
    | none => ∅)

def schedTransmit {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Addresses crypto.members)
    (sched : Schedule) (transmits : Finset Transmission) (src : Nat) :
    Schedule :=
  let signing := sealMessages transmits src
  let signed := sched.signed ∪ signing
  let sharing := sealShares transmits src
  let shared := sched.shared ∪ sharing
  let mevts := transmitMessages crypto addr transmits src
  { signed := signed, shared := shared, pendingm := sched.pendingm ∪ mevts }

def schedHandle {Argument Nonce : Type} (sched : Schedule)
    (trans : Transition Argument Nonce) : Schedule :=
  match trans with
  | .local_ dest _ (.message src msg presigs) =>
    let sigs := presigsMessages presigs
    let mevt : MessageEvent :=
      { dest := dest,
        src := src,
        msg := msg,
        sigs := sigs }
    { sched with pendingm := sched.pendingm \ {mevt} }
  | _ => sched

def transitionEvent {Argument Nonce : Type} (crypto : Cryptosystem Nonce)
    (trans : Transition Argument Nonce) : Event :=
  match trans with
  | .local_ _ _ .interrupt => .interrupt
  | .local_ _ _ (.message src msg presigs) =>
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
    | .local_ _ _ (.message ..) =>
      { st with sched := schedHandle st.sched trans }
    | _ => st
  else
    match trans, of_not_not h with
    | .global g, _ =>
      match g with
      | .noop => st
    | .local_ dest ctx l, hok =>
      let evt := transitionEvent crypto (Transition.local_ dest ctx l)
      let procs := procedures crypto (honestNodes st.nodes) st.sched.signed
          st.sched.shared
      let input : Async.Runtime.Input Buffer Context LazySignature :=
        { sys := procs, env := ∅, ctx := ctx, evt := evt }
      let r := handle (st.nodes[dest]!.get hok.2) input
      let node := r.1
      let buf := r.2
      let nodes := st.nodes.set dest (some node)
      let sched := schedTransmit crypto addr
          (schedHandle st.sched (Transition.local_ dest ctx l)) buf dest
      { st with sched := sched, nodes := nodes }

noncomputable def next {Node Context Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Addresses crypto.members)
    (handle : Handler Node Context Nonce) (st : State Node)
    (trans : Transition Context Nonce) : State Node :=
  nextState crypto addr handle st trans

inductive Task where
  | messageF (mevt : MessageEvent)
  deriving DecidableEq, Repr, Inhabited

def Fair {Node Argument Nonce : Type} (task : Task) (st : State Node)
    (trans : Transition Argument Nonce) : Prop :=
  match task with
  | .messageF mevt =>
    match trans with
    | .local_ dest _ (.message src msg presigs) =>
      mevt ∈ st.sched.pendingm ∧
      dest = mevt.dest ∧
      src = mevt.src ∧
      msg = mevt.msg ∧
      presigsMessages presigs = mevt.sigs
    | _ => False

abbrev Program (Parameters Node Context : Type) :=
  Async.Runtime.Program Parameters Node Buffer Context LazySignature

noncomputable def spec {Parameters Node Context Nonce : Type}
    (prog : Program Parameters Node Context) (crypto : Cryptosystem Nonce)
    (addr : Addresses crypto.members) (params : List (Option Parameters)) :
    TerminalSpec.T (State Node) (Transition Context Nonce) Task :=
  { Init := Init prog.init params,
    next := Async.Network.next crypto addr prog.handle,
    Fair := Fair }

end Async.Network
