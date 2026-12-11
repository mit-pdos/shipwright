import Lib4.OptionalBroadcast.Simplify
import Lib4.ReplicationService.Fold
import Lib4.Replica.Step
import Lib4.Replica.SpecStep
import Framework.HonestNodeProof
import Framework.Linkaux.ZeroExtensionLift

open Runtime (NodeID Event Signature)
open ProtocolDefinitions (SeqNum ViewValue Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ReplicationServiceRestriction

def feCodec {LM : Type} (codec : Codec.Bytes (MessageL LM)) :
    Codec.Bytes FrontendAPI.Message :=
  AbstractProtocol2OptionalBroadcast.codec1 codec

def IsFEMsg {LM : Type} (codec : Codec.Bytes (MessageL LM))
    (msg : Runtime.Message) : Prop :=
  let u := codec.dec msg
  match u with
  | some (.view _) => True
  | _ => False

def IsLSMsg {LM : Type} (codec : Codec.Bytes (MessageL LM))
    (msg : Runtime.Message) : Prop :=
  let u := codec.dec msg
  match u with
  | some (.client (.view _)) => True
  | _ => False

def rpCall {LM P1 P5 : Type} (pcall0 : PrePrivateCall LM P1 P5)
    (codec : Codec.Bytes (MessageL LM)) (R : Runtime.Directory) :
    AbstractReplica.PrivateCall P1 :=
  (pcall0.second.2 R) (AbstractProtocol2OptionalBroadcast.codec2 codec)

def fepCall {LM P1 P5 : Type} (pcall0 : PrePrivateCall LM P1 P5)
    (codec : Codec.Bytes (MessageL LM)) : AbstractFrontend.PrivateCall P5 :=
  pcall0.first (feCodec codec)

noncomputable def notifyAt {LM P1 P3 P5 : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5) (codec : Codec.Bytes (MessageL LM))
    (priv : Private P1 P3 P5 A.Machine A.Result) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) : Counter :=
  if h : id < priv.2.length ∧ priv.2[id]!.isSome = true ∧ IsFEMsg codec msg
  then
    let fn := (priv.2[id]!.get h.2.1).first
    (FrontendAPI.collect priv.1.first.params.replicas id fn.notified fn.submitted
      fn.replies ((fepCall pcall0 codec).reply priv.1.first.priv msg
        sigs)).2.2.length
  else
    0

noncomputable def notify {LM P1 P3 P5 : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5) (codec : Codec.Bytes (MessageL LM))
    (priv : Private P1 P3 P5 A.Machine A.Result) (k : Runtime.PublicKey)
    (msg : Runtime.Message) (sigs : List Signature) : Counter :=
  match priv.1.second.dir.rank? k with
  | some id => notifyAt A pcall0 codec priv id msg sigs
  | none => 0

noncomputable def interpretPrivateCall {LM P1 P3 P5 : Type}
    (A : ReplicationServiceAPI.App) (pcall0 : PrePrivateCall LM P1 P5)
    (codec : Codec.Bytes (MessageL LM)) :
    AbstractReplicationService.PrivateCall (Private P1 P3 P5 A.Machine A.Result) :=
  { notify := ReplicationServiceRestriction.notify A pcall0 codec }

def interpretParams {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) :
    ReplicationServiceAPI.PublicParameters Machine :=
  { init := st.extra.second.a.second.params.init }

noncomputable def interpretExtraAt {LM P1 P3 P5 : Type}
    (A : ReplicationServiceAPI.App)
    (codec : Codec.Bytes (MessageL LM)) (st : State P1 P3 P5 A.Machine A.Result) :
    AbstractReplicationService.ExtraState (Private P1 P3 P5 A.Machine A.Result)
      A.toServiceType :=
  { params := interpretParams st,
    priv := interpretPrivate st,
    lmach := AbstractReplica.LogState.logged (T := A.toServiceType)
      st.extra.second.a.first }

noncomputable def interpretExtra {LM P1 P3 P5 : Type}
    (A : ReplicationServiceAPI.App) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) :
    AbstractReplicationService.ExtraState (Private P1 P3 P5 A.Machine A.Result)
      A.toServiceType :=
  interpretExtraAt A codec st

def decodeAll {Operation : Type} (opcodec : Codec.Bytes Operation)
    (pays : List Runtime.Message) : Option (List Operation) :=
  if h : pays.length = 0 then
    some []
  else
    let o := opcodec.dec (pays[0]'(by omega))
    let rest := decodeAll opcodec (pays.drop 1)
    if ho : o.isSome = true ∧
        rest.isSome = true then some ([o.get ho.1] ++ rest.get ho.2)
    else none
termination_by pays.length
decreasing_by simp only [List.length_drop]; omega

theorem decodeAll_nil {Operation : Type} (opcodec : Codec.Bytes Operation) :
    decodeAll opcodec [] = some [] := by
  rw [decodeAll]; simp

theorem decodeAll_cons {Operation : Type} (opcodec : Codec.Bytes Operation)
    (p : Runtime.Message) (ps : List Runtime.Message) :
    decodeAll opcodec (p :: ps) =
      if h : (opcodec.dec p).isSome = true ∧
        (decodeAll opcodec ps).isSome = true then
        some ((opcodec.dec p).get h.1 :: (decodeAll opcodec ps).get h.2)
      else none := by
  rw [decodeAll]
  simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
    List.getElem_cons_zero,
    List.drop_succ_cons, List.drop_zero, List.singleton_append]

theorem decodeAll_ok {Operation : Type} (opcodec : Codec.Bytes Operation)
    (pays : List Runtime.Message)
    (h : ∀ i : Nat, i < pays.length → (opcodec.dec pays[i]!).isSome = true) :
    (decodeAll opcodec pays).isSome = true ∧
    (∀ hs : (decodeAll opcodec pays).isSome = true,
      ((decodeAll opcodec pays).get hs).length = pays.length) ∧
    (∀ hs : (decodeAll opcodec pays).isSome = true,
      ∀ i : Nat, ∀ hi : i < pays.length, ∀ hi' : i <
        ((decodeAll opcodec pays).get hs).length,
        ((decodeAll opcodec pays).get hs)[i] = (opcodec.dec pays[i]).get (by
          have := h i hi
          simp only [getElem!_pos pays i hi] at this
          exact this)) := by
  induction pays with
  | nil => simp [decodeAll_nil]
  | cons p ps ih =>
    have hp : (opcodec.dec p).isSome = true := by simpa using h 0 (by simp)
    have ih := ih (fun i hi => by simpa using h (i + 1) (by simp; omega))
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have hd : decodeAll opcodec (p :: ps) =
        some ((opcodec.dec p).get hp :: (decodeAll opcodec ps).get ih1) := by
      rw [decodeAll_cons, dite_of_pos ⟨hp, ih1⟩]
    have hs : (decodeAll opcodec (p :: ps)).isSome = true := by rw [hd]; rfl
    refine ⟨hs, ?_, ?_⟩
    · intro hs'
      simp only [hd, Option.get_some, List.length_cons, ih2 ih1]
    · intro hs' i hi hi'
      simp only [hd, Option.get_some]
      cases i with
      | zero => simp
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact ih3 ih1 j (by simpa using hi) (by rw [ih2 ih1]; simpa using hi)

theorem decodeAll_append {Operation : Type} (opcodec : Codec.Bytes Operation)
    (pays : List Runtime.Message) (op : Operation)
    (h1 : ∀ i : Nat, i < pays.length → (opcodec.dec pays[i]!).isSome = true)
    (h2 : opcodec.dec (opcodec.enc op) = some op) :
    (∀ i : Nat, i < (pays ++ [opcodec.enc op]).length →
      (opcodec.dec (pays ++ [opcodec.enc op])[i]!).isSome = true) ∧
    (decodeAll opcodec pays).isSome = true ∧
    (∀ hs : (decodeAll opcodec pays).isSome = true,
      decodeAll opcodec (pays ++ [opcodec.enc op]) =
        some ((decodeAll opcodec pays).get hs ++ [op])) := by
  have hall : ∀ i : Nat, i < (pays ++ [opcodec.enc op]).length →
      (opcodec.dec (pays ++ [opcodec.enc op])[i]!).isSome = true := by
    intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < pays.length
    · rw [getElem!_pos _ i (by simp; omega), List.getElem_append_left hlt]
      have := h1 i hlt
      rwa [getElem!_pos pays i hlt] at this
    · have : i = pays.length := by omega
      subst this
      rw [getElem!_pos _ _ (by simp), List.getElem_append_right (le_refl _)]
      simp [h2]
  refine ⟨hall, (decodeAll_ok opcodec pays h1).1, ?_⟩
  intro hs
  clear hall
  induction pays with
  | nil =>
    rw [List.nil_append, decodeAll_cons]
    simp [decodeAll_nil, h2]
  | cons p ps ih =>
    have hp : (opcodec.dec p).isSome = true := by simpa using h1 0 (by simp)
    have h1' : ∀ i : Nat, i < ps.length → (opcodec.dec ps[i]!).isSome = true :=
      fun i hi => by simpa using h1 (i + 1) (by simp; omega)
    have hps := (decodeAll_ok opcodec ps h1').1
    have ih := ih h1' hps
    have hd : decodeAll opcodec (p :: ps) =
        some ((opcodec.dec p).get hp :: (decodeAll opcodec ps).get hps) := by
      rw [decodeAll_cons, dite_of_pos ⟨hp, hps⟩]
    rw [List.cons_append, decodeAll_cons, dite_of_pos ⟨hp, by rw [ih]; rfl⟩]
    simp only [hd, ih, Option.get_some, List.cons_append]

def interpretNodeAt {LM P1 P3 P5 : Type} {T : ReplicationServiceAPI.ServiceType}
    (opcodec : Codec.Bytes T.Operation) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 T.Machine T.Result) (id : NodeID)
    (node : Node T.Machine T.Result) : AbstractReplicationService.Node T :=
  let issued := decodeAll opcodec node.first.issued
  { issued := (match issued with | some v => v | none => []),
    notified := node.first.notified }

def interpretNode {LM P1 P3 P5 : Type} {T : ReplicationServiceAPI.ServiceType}
    (opcodec : Codec.Bytes T.Operation) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 T.Machine T.Result) (id : NodeID)
    (node : Node T.Machine T.Result) : AbstractReplicationService.Node T :=
  interpretNodeAt opcodec codec st id node

noncomputable def stackSpec {LM P1 P3 Nonce : Type}
    (A : ReplicationServiceAPI.App) : ProofBuilder.Vertex
      (AbstractReplica.sig (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters)
        (Codec.Bytes (AbstractReplica.MessageL LM) → AbstractReplica.PrivateCall P1)
        P1 P3 A.Machine A.Result (AbstractReplica.MessageL LM)) Nonce :=
  AbstractReplica.spec (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters) (P1 := P1) (P3 := P3)
    (LM := LM) (Nonce := Nonce) A (wf A.opcodec)

noncomputable def childSpec {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App) : ProofBuilder.Vertex
      (sig (PrePrivateCall LM P1 P5) P1 P3 P5 A.Machine A.Result (MessageL LM))
        Nonce :=
  AbstractProtocol2OptionalBroadcast.spec
    (AbstractFrontend.spec (Private := P5) (Nonce := Nonce))
    (ZeroExtensionSpec.vertex (stackSpec (LM := LM) (P1 := P1) (P3 := P3) A))

def ChildParamsOk {Machine : Type} : List (Option (Parameters2 Machine)) →
    Prop :=
  ProofBuilder.TreeFrom2ParamsOk
    (ProofBuilder.Params.Agree
      (fun p : FrontendAPI.Parameters => p.toPublicParameters))
    (ProofBuilder.Params.Agree
      (ZeroExtensionSpec.toPublic
        (fun _ : RSMImplementation.StackParameters Machine => ())))

noncomputable def cVx {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App) :
    ProofBuilder.Vertex
      (sig (PrePrivateCall LM P1 P5) P1 P3 P5 A.Machine A.Result (MessageL LM))
        Nonce :=
  childSpec (P3 := P3) (P5 := P5) (Nonce := Nonce) A

noncomputable def rTr {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (tr : Transition P1 P3 P5 A.Operation Nonce)
    (qy : Option (Query A.Result)) :
    AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P3 P5) :=
  let cvx := cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A
  { base := ProofBuilder.restrictTransition
      (RSMImplementation.context A.opcodec) crypto codec cvx.ctx0 qy tr.base,
    abs := tr.abs }

noncomputable def nextState {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App) (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce)
    (qy : Option (Query A.Result)) : State P1 P3 P5 A.Machine A.Result :=
  let cvx := cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A
  ProofBuilder.next cvx.Tickp (cvx.extra' crypto codec pcall0)
    (cvx.node' crypto codec pcall0) st (rTr A pcall0 cparams crypto codec tr qy)

def fSt {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) : AbstractFrontend.State P5 :=
  AbstractProtocol2OptionalBroadcast.state1 st

abbrev lSt {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) :
    AbstractReplicatedLogService.State P1 :=
  AbstractReplica.lsState (sSt st)

def sCrypto {P1 P3 P5 Machine Result Nonce : Type}
    (crypto : Cryptosystem Nonce) (st : State P1 P3 P5 Machine Result) :
    Cryptosystem Nonce :=
  ZeroExtensionRanks.memberCryptoAt (nDir st) crypto (rDir st)

noncomputable def fTr {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce)
    (qy : Option (Query A.Result)) : AbstractFrontend.Transition P5 Nonce :=
  let cvx := cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A
  AbstractProtocol2OptionalBroadcast.transition1 codec cvx.ctx0 st
    (rTr A pcall0 cparams crypto codec tr qy)

noncomputable def zTr {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce)
    (qy : Option (Query A.Result)) :
    AbstractNetwork.Transition ReplicaAPI.Context Nonce
      (AbstractReplica.ExtraTransition P1 P3) :=
  let cvx := cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A
  AbstractProtocol2OptionalBroadcast.transition2 codec cvx.ctx0 st
    (rTr A pcall0 cparams crypto codec tr qy)

noncomputable def pTr {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce)
    (qy : Option (Query A.Result)) :
    AbstractNetwork.Transition ReplicaAPI.Context Nonce
      (AbstractReplica.ExtraTransition P1 P3) :=
  ZeroExtensionSpec.projAtr (S := StackSig P1 P3 A.Machine A.Result)
    (AbstractProtocol2OptionalBroadcast.state2 st)
    (zTr A pcall0 cparams crypto codec st tr qy)

noncomputable def lTr {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce)
    (qy : Option (Query A.Result)) :
    AbstractReplicatedLogService.Transition P1 Nonce :=
  AbstractReplica.lsTr (AbstractProtocol2OptionalBroadcast.codec2 codec)
    (pTr A pcall0 cparams crypto codec st tr qy)

noncomputable def interpretTransition {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App) (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result)) :
    AbstractReplicationService.ExtraTransition
      (Private P1 P3 P5 A.Machine A.Result) A.toServiceType :=
  let st' := nextState A pcall0 cparams crypto codec st tr qy
  let ptr := pTr A pcall0 cparams crypto codec st tr qy
  { priv := interpretPrivate st',
    ops :=
      if (match ptr.base with | .local_ _ _ _ => True | .global _ => False) ∧
          ∀ cv ∈ ptr.abs.first.ops, cv ∈ st'.extra.second.a.first.logReqs then
        cvsOps A st.extra.second.a.second.params.dir.dir st.nodes.length
          (AbstractReplica.LogState.logged (T := A.toServiceType) st.extra.second.a.first)
          ptr.abs.first.ops
      else [] }

noncomputable def relabel {Nonce : Type} (l : EnumeratedNetwork.LocalTransition Nonce)
    (keep : Prop) : EnumeratedNetwork.LocalTransition Nonce :=
  if (match l with | .message .. => True | _ => False) ∧
    ¬ keep then .interrupt else l

noncomputable def cCtx {LM P1 P3 P5 Operation Result Nonce : Type}
    (opcodec : Codec.Bytes Operation) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) (tr : Transition P1 P3 P5 Operation Nonce)
    (qy : Query Result) : Context :=
  match tr.base with
  | .local_ _ ctx _ =>
    RSMImplementation.contextHelper opcodec codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) qy ctx
  | .global _ =>
    RSMImplementation.contextHelper opcodec codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) qy (ProofBuilder.Sig.ctx0
        (AbstractReplicationService.sig (PrivParams := Unit) Unit Unit
            ⟨Unit, Operation, Result⟩ Unit))

theorem logMessage_is {LM Operation Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) (l : EnumeratedNetwork.LocalTransition Nonce)
    (dest : NodeID) (ctx : ReplicationServiceAPI.Context Operation) :
    (RSMImplementation.logMessage codec
      (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ dest ctx l)) =
        true) ↔
      (match l with | .message _ _ msg _ => IsLSMsg codec msg
                     | _ => False) := by
  cases l with
  | message created src msg presigs =>
    simp only [EnumeratedNetwork.transitionEvent, RSMImplementation.logMessage, IsLSMsg]
    rcases codec.dec msg with _ | (_ | (_ | _)) <;> simp
  | interrupt => simp [EnumeratedNetwork.transitionEvent, RSMImplementation.logMessage]
  | timeout t => simp [EnumeratedNetwork.transitionEvent, RSMImplementation.logMessage]

theorem relabel_not_msg {NN : Type} (l : EnumeratedNetwork.LocalTransition NN)
    (keep : Prop)
    (h : ¬ (match l with | .message _ _ _ _ => True | _ => False)) :
      relabel l keep = l := by
  unfold relabel
  rw [ite_eq_right_iff]
  intro h'; exact absurd h'.1 h

theorem relabel_keep {NN : Type} (l : EnumeratedNetwork.LocalTransition NN)
    (keep : Prop) (h : keep) : relabel l keep = l := by
  unfold relabel
  rw [ite_eq_right_iff]
  intro h'; exact absurd h h'.2

theorem relabel_drop {NN : Type} (created : Runtime.Time) (src : NodeID)
    (msg : EnumeratedNetwork.Message)
    (presigs : List (EnumeratedNetwork.Message × NN))
    (keep : Prop) (h : ¬ keep) :
    relabel (.message created src msg presigs :
      EnumeratedNetwork.LocalTransition NN) keep = .interrupt := by
  unfold relabel
  exact ite_eq_left_of_eq_true _ _ (eq_true ⟨trivial, h⟩)

theorem wrap_honest {Nonce C S N : Type} (c0 : C)
    (st : ProofBuilder.AbstractState S N)
    (dest : Nat) (c : C) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :
    AbstractProtocol2OptionalBroadcast.wrapTransition c0 st (.local_ dest c l) =
      .local_ dest c l := by
  unfold AbstractProtocol2OptionalBroadcast.wrapTransition
  simp only [h, and_self, ↓reduceIte]

theorem lockstep1_local {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (dest : Nat) (c : JoinToExample.X2 C1 C2)
    (l : EnumeratedNetwork.LocalTransition NN) :
    AbstractProtocol2OptionalBroadcast.lockstep1 codec (.local_ dest c l) =
      .local_ dest c.first (relabel l (match l with
        | .message _ _ msg _ => ∃ x, codec.dec msg = some (.view x)
        | _ => True)) := by
  cases l with
  | interrupt => rw [relabel_not_msg _ _ (fun h => h)]; rfl
  | timeout t => rw [relabel_not_msg _ _ (fun h => h)]; rfl
  | message created src msg presigs =>
    simp only [AbstractProtocol2OptionalBroadcast.lockstep1]
    rcases h : codec.dec msg with _ | (x | x)
    · rw [relabel_drop _ _ _ _ _ (by simp)]
    · rw [relabel_keep _ _ ⟨x, rfl⟩]
    · rw [relabel_drop _ _ _ _ _ (by simp)]

theorem lockstep2_local {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (dest : Nat) (c : JoinToExample.X2 C1 C2)
    (l : EnumeratedNetwork.LocalTransition NN) :
    AbstractProtocol2OptionalBroadcast.lockstep2 codec (.local_ dest c l) =
      .local_ dest c.second (relabel l (match l with
        | .message _ _ msg _ => ∃ x, codec.dec msg = some (.client x)
        | _ => True)) := by
  cases l with
  | interrupt => rw [relabel_not_msg _ _ (fun h => h)]; rfl
  | timeout t => rw [relabel_not_msg _ _ (fun h => h)]; rfl
  | message created src msg presigs =>
    simp only [AbstractProtocol2OptionalBroadcast.lockstep2]
    rcases h : codec.dec msg with _ | (x | x)
    · rw [relabel_drop _ _ _ _ _ (by simp)]
    · rw [relabel_drop _ _ _ _ _ (by simp)]
    · rw [relabel_keep _ _ ⟨x, rfl⟩]

theorem relabel_interrupt {NN : Type} (keep : Prop) :
    relabel (.interrupt : EnumeratedNetwork.LocalTransition NN) keep =
      .interrupt :=
  relabel_not_msg _ _ (fun h => h)

theorem relabel_timeout {NN : Type} (t : Runtime.Time) (keep : Prop) :
    relabel (.timeout t : EnumeratedNetwork.LocalTransition NN) keep =
      .timeout t :=
  relabel_not_msg _ _ (fun h => h)

def Seated {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) : Prop :=
  ZeroExtensionSpec.SeatsOk (nDir st) (rDir st)
    (AbstractProtocol2OptionalBroadcast.nodes2 st.nodes)

def ZShape {P1 P3 P5 Machine Result Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : State P1 P3 P5 Machine Result) : Prop :=
  ZeroExtensionRanks.Sub (rDir st) (nDir st) ∧ nDir st = crypto.members ∧
    Seated st

theorem nodes2_getElem? {N1 N2 : Type}
    (nodes : List (Option (JoinToExample.X2 N1 N2))) (j : Nat) :
    (AbstractProtocol2OptionalBroadcast.nodes2 nodes)[j]? =
      (nodes[j]?).map (Option.map (·.second)) := by
  by_cases h : j < nodes.length
  · rw [List.getElem?_eq_getElem (by simpa using h), List.getElem?_eq_getElem h]
    simp only [AbstractProtocol2OptionalBroadcast.nodes2, Dafny.Seq.getElem_gen,
      Option.map_some]
    split <;> simp_all
  · rw [List.getElem?_eq_none (by simpa using h),
      List.getElem?_eq_none (by omega)]
    rfl

theorem honestNode_of_map {T U : Type} {l : List (Option T)}
    {l' : List (Option U)} {f : T → U} {j : Nat}
    (h : l'[j]? = (l[j]?).map (Option.map f)) (n' : U) :
    HonestNode l' j n' ↔ ∃ n, HonestNode l j n ∧ f n = n' := by
  unfold HonestNode
  rw [h]
  rcases l[j]? with _ | _ | n <;> simp

theorem honestNode_nodes2 {N1 N2 : Type}
    {nodes : List (Option (JoinToExample.X2 N1 N2))} {j : Nat} {b : N2} :
    HonestNode (AbstractProtocol2OptionalBroadcast.nodes2 nodes) j b ↔
      ∃ n, HonestNode nodes j n ∧ n.second = b :=
  honestNode_of_map (nodes2_getElem? nodes j) b

theorem honest_sSt {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) (i : NodeID)
    (s : StackNode Machine Result) :
    HonestNode (sSt st).nodes i s ↔
      i < (rDir st).size ∧
        ∃ f, HonestNode st.nodes (toF st i) ⟨f, .member s⟩ := by
  unfold sSt
  rw [ZeroExtensionLift.honestNode_projAbs]
  change i < (rDir st).size ∧
      HonestNode (AbstractProtocol2OptionalBroadcast.nodes2 st.nodes)
        (toF st i) (.member s) ↔ _
  rw [honestNode_nodes2]
  constructor
  · rintro ⟨hi, ⟨f, g⟩, hn, rfl⟩
    exact ⟨hi, f, hn⟩
  · rintro ⟨hi, f, hn⟩
    exact ⟨hi, _, hn, rfl⟩

theorem seat_member {P1 P3 P5 Machine Result : Type}
    {st : State P1 P3 P5 Machine Result} (hs : Seated st) {j : NodeID}
    {n : Node Machine Result} (hj : HonestNode st.nodes j n) {i : NodeID}
    (hv : toM st j = some i) :
    ∃ s, n.second = .member s ∧ HonestNode (sSt st).nodes i s := by
  have h2 : HonestNode (AbstractProtocol2OptionalBroadcast.nodes2 st.nodes) j
      n.second := honestNode_nodes2.2 ⟨n, hj, rfl⟩
  obtain ⟨s, hsm⟩ := (hs.2 j n.second h2).2 (by
    change (toM st j).isSome = true
    rw [hv]; rfl)
  obtain ⟨hi, -, he⟩ := ZeroExtensionRanks.toMember_some hv
  refine ⟨s, hsm, (honest_sSt st i s).2 ⟨hi, n.first, ?_⟩⟩
  rw [show toF st i = j from he]
  rcases n with ⟨f, g⟩
  simp only at hsm
  subst hsm
  exact hj

theorem toM_toF {P1 P3 P5 Machine Result : Type}
    {st : State P1 P3 P5 Machine Result}
    (hsub : ZeroExtensionRanks.Sub (rDir st) (nDir st)) {i : NodeID}
    (hi : i < (rDir st).size) : toM st (toF st i) = some i :=
  ZeroExtensionRanks.toMember_toFull hsub hi

def KeepStack {LM NN : Type} (codec : Codec.Bytes (MessageL LM))
    (l : EnumeratedNetwork.LocalTransition NN) : Prop :=
  match l with
  | .message _ _ msg _ => ∃ x, codec.dec msg = some (.client x)
  | _ => True

theorem zTr_local {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) (dest : NodeID)
    (ctx : ReplicationServiceAPI.Context A.Operation)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P1 P3 P5) (q : Query A.Result)
    (h2 : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :
    zTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ (some q) =
      { base := .local_ dest
          (cCtx A.opcodec crypto codec ⟨.local_ dest ctx l, abs⟩ q).second
          (relabel l (KeepStack codec l)),
        abs := abs.second } := by
  simp only [zTr, AbstractProtocol2OptionalBroadcast.transition2]
  rw [show (rTr A pcall0 cparams crypto codec ⟨.local_ dest ctx l, abs⟩
    (some q)).base =
    .local_ dest (cCtx A.opcodec crypto codec ⟨.local_ dest ctx l, abs⟩ q) l
    from rfl, wrap_honest _ _ _ _ _ h2, lockstep2_local]
  rfl

theorem child_labels {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h1 : match tr.base with | .local_ .. => True | .global _ => False)
    (h2 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => True)
    (h3 : qy.isSome = true) (hs : Seated st) :
    let ltr := lTr A pcall0 cparams crypto codec st tr qy
    let ftr := fTr A pcall0 cparams crypto codec st tr qy
    match tr.base, qy with
    | .local_ dest _ l, some q =>
      let ctx := cCtx A.opcodec crypto codec tr q
      (∀ i, toM st dest = some i → ∀ s, HonestNode (sSt st).nodes i s →
        ltr = { base := .local_ i (AbstractReplica.lsCtxOf ctx.second)
                  (relabel (ZeroExtensionSpec.projLocal (nDir st) (rDir st) l)
                    (match l with | .message _ _ msg _ => IsLSMsg codec msg
                                   | _ => True)),
                abs := AbstractReplica.lsWitness tr.abs.second.first }) ∧
      (toM st dest = none →
        ltr = { base := .global .noop,
                abs := AbstractReplica.lsWitness tr.abs.second.first }) ∧
      ftr = { base := .local_ dest ctx.first (relabel l
                    (match l with | .message _ _ msg _ => IsFEMsg codec msg
                                   | _ => True)),
              abs := tr.abs.first }
    | _, _ => True := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h3
  simp only at h2
  clear h1
  have hz := zTr_local A pcall0 cparams crypto codec st dest ctx l abs q h2
  have hR : (rTr A pcall0 cparams crypto codec ⟨.local_ dest ctx l, abs⟩
      (some q)).base =
      .local_ dest (cCtx A.opcodec crypto codec ⟨.local_ dest ctx l, abs⟩ q) l
      := rfl
  intro ltr ftr
  refine ⟨fun i hv s hsi => ?_, fun hv => ?_, ?_⟩
  · have hp : pTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        (some q) =
        { base := .local_ i
            (cCtx A.opcodec crypto codec ⟨.local_ dest ctx l, abs⟩ q).second
            (ZeroExtensionSpec.projLocal (nDir st) (rDir st)
              (relabel l (KeepStack codec l))),
          abs := abs.second } := by
      unfold pTr
      rw [hz]
      exact ZeroExtensionLift.projAtr_member
        (S := StackSig P1 P3 A.Machine A.Result)
        (st := AbstractProtocol2OptionalBroadcast.state2 st) hv _ _ _
    simp only [ltr, lTr]
    rw [hp]
    simp only [AbstractReplica.lsTr, AbstractReplica.lsBase]
    clear hp hz hR
    congr 2
    cases l with
    | interrupt =>
      simp only [relabel_interrupt, ZeroExtensionSpec.projLocal, AbstractReplica.lsLabel]
    | timeout t =>
      simp only [relabel_timeout, ZeroExtensionSpec.projLocal, AbstractReplica.lsLabel]
    | message created src msg presigs =>
      simp only [IsLSMsg, ZeroExtensionSpec.projLocal,
        AbstractProtocol2OptionalBroadcast.codec2,
        AbstractProtocol2OptionalBroadcast.decode2]
      obtain ⟨u, hu⟩ : ∃ u, codec.dec msg = u := ⟨_, rfl⟩
      rcases u with _ | (y | (y | y)) <;>
        simp [hu, relabel_keep, relabel_drop, KeepStack, AbstractReplica.lsLabel,
          SumCodec2.decode2]
  · have hp : pTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        (some q) = { base := .global .noop, abs := abs.second } := by
      unfold pTr
      rw [hz]
      exact ZeroExtensionLift.projAtr_nonmember
        (S := StackSig P1 P3 A.Machine A.Result)
        (st := AbstractProtocol2OptionalBroadcast.state2 st) hv _ _ _
    simp only [ltr, lTr]
    rw [hp]
    rfl
  · simp only [ftr, fTr, AbstractProtocol2OptionalBroadcast.transition1]
    rw [hR, wrap_honest _ _ _ _ _ h2, lockstep1_local]
    clear hz hR
    congr 2
    cases l with
    | interrupt => simp only [relabel_interrupt]
    | timeout t => simp only [relabel_timeout]
    | message created src msg presigs =>
      simp only [IsFEMsg]
      obtain ⟨u, hu⟩ : ∃ u, codec.dec msg = u := ⟨_, rfl⟩
      rcases u with _ | (y | (y | y)) <;>
        simp [hu, relabel_keep, relabel_drop]

theorem nodes_honest {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) :
    (lSt st).nodes.length = (rDir st).size ∧
    (∀ i a, HonestNode (sSt st).nodes i a →
      HonestNode (lSt st).nodes i (AbstractReplica.toLS a)) ∧
    (∀ i x, HonestNode (lSt st).nodes i x →
      ∃ a, HonestNode (sSt st).nodes i a ∧ x = AbstractReplica.toLS a) := by
  refine ⟨?_, fun i a h => honestNode_map.2 ⟨a, h, rfl⟩, fun i x h => ?_⟩
  · simp [lSt, AbstractReplica.lsState]
  · obtain ⟨b, hb, e⟩ := honestNode_map.1 h
    exact ⟨b, hb, e.symm⟩

theorem nodes_honest_fe {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) :
    (fSt st).nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length →
      (fSt st).nodes[i]!.isSome = st.nodes[i]!.isSome) ∧
    (∀ i : Nat, ∀ h : i < st.nodes.length ∧ st.nodes[i]!.isSome = true,
      ∀ h0 : (fSt st).nodes[i]!.isSome = true,
        (fSt st).nodes[i]!.get h0 = (st.nodes[i]!.get h.2).first) := by
  refine ⟨by simp [fSt, AbstractProtocol2OptionalBroadcast.state1], ?_, ?_⟩
  · intro i _
    simp only [fSt, AbstractProtocol2OptionalBroadcast.state1,
      AbstractProtocol2OptionalBroadcast.nodes1_getElem!, Option.isSome_map]
  · intro i h h0
    simp only [fSt, AbstractProtocol2OptionalBroadcast.state1,
      AbstractProtocol2OptionalBroadcast.nodes1_getElem!, Option.get_map]

theorem nextState_nodes {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App) (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) (dest : NodeID)
    (ctx : ReplicationServiceAPI.Context A.Operation)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P1 P3 P5)
    (qy : Option (Query A.Result)) :
    (nextState A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy).nodes.length = st.nodes.length ∧
    ∀ i : Nat, i < st.nodes.length →
      (nextState A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy).nodes[i]! =
        (st.nodes[i]!).map (fun n =>
          ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce)
            A).node' crypto codec pcall0) st
            (rTr A pcall0 cparams crypto codec ⟨.local_ dest ctx l, abs⟩ qy) i
              n) := by
  refine ⟨by simp [nextState, ProofBuilder.next, rTr,
      ProofBuilder.restrictTransition, ProofBuilder.nextNodes], ?_⟩
  intro i hi
  simp only [nextState, ProofBuilder.next, rTr,
      ProofBuilder.restrictTransition]
  simp only [Bool.false_eq_true, false_and, ↓reduceIte]
  rw [getElem!_pos _ i (by simp [ProofBuilder.nextNodes]; exact hi),
      getElem!_pos _ i hi]
  simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen]
  split <;> simp_all

theorem zTr_base_local {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) (dest : NodeID)
    (ctx : ReplicationServiceAPI.Context A.Operation)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P1 P3 P5) (qy : Option (Query A.Result)) :
    ∃ c l', (zTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy).base = .local_ dest c l' := by
  simp only [zTr, AbstractProtocol2OptionalBroadcast.transition2, rTr,
    ProofBuilder.restrictTransition,
    AbstractProtocol2OptionalBroadcast.wrapTransition]
  split_ifs
  · rw [lockstep2_local]; exact ⟨_, _, rfl⟩
  · rw [lockstep2_local]; exact ⟨_, _, rfl⟩

theorem pTr_member {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) (dest : NodeID)
    (ctx : ReplicationServiceAPI.Context A.Operation)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P1 P3 P5) (qy : Option (Query A.Result)) {i : NodeID}
    (hv : toM st dest = some i) :
    ∃ c l', (pTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy).base = .local_ i c l' := by
  obtain ⟨c, l', hz⟩ := zTr_base_local A pcall0 cparams crypto codec st dest ctx
    l abs qy
  refine ⟨c, ZeroExtensionSpec.projLocal (nDir st) (rDir st) l', ?_⟩
  simp only [pTr, ZeroExtensionSpec.projAtr, hz]
  exact ZeroExtensionLift.projBase_member
    (S := StackSig P1 P3 A.Machine A.Result)
    (st := AbstractProtocol2OptionalBroadcast.state2 st) hv _ _

theorem pTr_nonmember {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) (dest : NodeID)
    (ctx : ReplicationServiceAPI.Context A.Operation)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P1 P3 P5) (qy : Option (Query A.Result))
    (hv : toM st dest = none) :
    (pTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy).base =
      .global .noop := by
  obtain ⟨c, l', hz⟩ := zTr_base_local A pcall0 cparams crypto codec st dest ctx
    l abs qy
  simp only [pTr, ZeroExtensionSpec.projAtr, hz]
  exact ZeroExtensionLift.projBase_nonmember
    (S := StackSig P1 P3 A.Machine A.Result)
    (st := AbstractProtocol2OptionalBroadcast.state2 st) hv _ _

theorem nextState_zextra_local {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App) (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) (dest : NodeID)
    (ctx : ReplicationServiceAPI.Context A.Operation)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P1 P3 P5) (qy : Option (Query A.Result)) :
    (nextState A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy).extra.second =
      ZeroExtensionSpec.extra'
        (stackSpec (LM := LM) (P1 := P1) (P3 := P3) (Nonce := Nonce) A) crypto
        (AbstractProtocol2OptionalBroadcast.codec2 codec) pcall0.second
        (AbstractProtocol2OptionalBroadcast.state2 st)
        (zTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy) := by
  simp only [nextState, ProofBuilder.next, rTr, ProofBuilder.restrictTransition,
    Bool.false_eq_true, false_and, ↓reduceIte]
  rfl

theorem nextState_seats_local {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App) (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) (dest : NodeID)
    (ctx : ReplicationServiceAPI.Context A.Operation)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P1 P3 P5) (qy : Option (Query A.Result)) (k : Nat) :
    (AbstractProtocol2OptionalBroadcast.nodes2
        (nextState A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
          qy).nodes)[k]? =
      ((AbstractProtocol2OptionalBroadcast.nodes2 st.nodes)[k]?).map
        (Option.map (ZeroExtensionSpec.node'
          (stackSpec (LM := LM) (P1 := P1) (P3 := P3) (Nonce := Nonce) A) crypto
          (AbstractProtocol2OptionalBroadcast.codec2 codec) pcall0.second
          (AbstractProtocol2OptionalBroadcast.state2 st)
          (zTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy)
          k)) := by
  rw [nodes2_getElem?, nodes2_getElem?]
  have e : (nextState A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy).nodes = ProofBuilder.nextNodes
        ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce)
          A).node' crypto codec pcall0) st
        (rTr A pcall0 cparams crypto codec ⟨.local_ dest ctx l, abs⟩ qy) := by
    simp only [nextState, ProofBuilder.next, rTr, ProofBuilder.restrictTransition,
      Bool.false_eq_true, false_and, ↓reduceIte]
  rw [e, AbstractProtocolImplementation.nextNodes_getElem?]
  rcases st.nodes[k]? with _ | _ | n <;> rfl

theorem nextState_zdirs {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App) (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result)) :
    let st' := nextState A pcall0 cparams crypto codec st tr qy
    st'.extra.second.dir = st.extra.second.dir ∧
    st'.extra.second.pub = st.extra.second.pub ∧
    nDir st' = nDir st ∧ rDir st' = rDir st ∧ toM st' = toM st ∧
    toF st' = toF st := by
  intro st'
  have key : st'.extra.second.dir = st.extra.second.dir ∧
      st'.extra.second.pub = st.extra.second.pub := by
    have hx : st'.extra = st.extra ∨
        st'.extra = (cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5)
          (Nonce := Nonce) A).extra' crypto codec pcall0 st
          (rTr A pcall0 cparams crypto codec tr qy) := by
      simp only [st', nextState, ProofBuilder.next]
      split_ifs
      · exact Or.inl rfl
      · rcases tr with ⟨base, abs⟩
        rcases base with g | ⟨dest, ctx, l⟩
        · rcases g <;> simp [rTr, ProofBuilder.restrictTransition]
        · simp [rTr, ProofBuilder.restrictTransition]
    rcases hx with hx | hx
    · rw [hx]; exact ⟨rfl, rfl⟩
    · rw [hx]
      exact ⟨ZeroExtensionLift.extra'_dir _ _ _ _ _,
        ZeroExtensionLift.extra'_pub _ _ _ _ _⟩
  have hn : nDir st' = nDir st := key.1
  have hr : rDir st' = rDir st := by
    show st'.extra.second.pub.2 = st.extra.second.pub.2
    rw [key.2]
  refine ⟨key.1, key.2, hn, hr, ?_, ?_⟩
  · funext j; simp only [toM, hn, hr]
  · funext j; simp only [toF, hn, hr]

theorem seated_next {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App) (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (hs : Seated st) :
    Seated (nextState A pcall0 cparams crypto codec st tr qy) := by
  obtain ⟨-, -, hn, hr, -, -⟩ :=
    nextState_zdirs A pcall0 cparams crypto codec st tr qy
  unfold Seated
  rw [hn, hr]
  rcases tr with ⟨base, abs⟩
  rcases base with g | ⟨dest, ctx, l⟩
  · have e : (nextState A pcall0 cparams crypto codec st ⟨.global g, abs⟩
        qy).nodes = st.nodes := by
      simp only [nextState, ProofBuilder.next]
      split_ifs
      · rfl
      · rcases g <;> simp [rTr, ProofBuilder.restrictTransition]
    rw [e]; exact hs
  · refine ⟨?_, fun j s hj => ?_⟩
    · simp only [AbstractProtocol2OptionalBroadcast.nodes2_length]
      rw [(nextState_nodes A pcall0 cparams crypto codec st dest ctx l abs
        qy).1]
      simpa using hs.1
    · rw [nextState_seats_local] at hj
      rcases hj' : (AbstractProtocol2OptionalBroadcast.nodes2 st.nodes)[j]? with
        _ | _ | s0
      · simp [hj'] at hj
      · simp [hj'] at hj
      · simp only [hj', Option.map_some, Option.some.injEq] at hj
        subst hj
        refine Iff.trans ?_ (hs.2 j s0 hj')
        rcases s0 with n | _
        · refine ⟨fun _ => ⟨n, rfl⟩, fun _ => ?_⟩
          simp only [ZeroExtensionSpec.node']
          split
          · exact ⟨_, rfl⟩
          · split <;> exact ⟨_, rfl⟩
        · simp [ZeroExtensionSpec.node']

theorem child_step_local {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h : match tr.base with | .local_ .. => True | .global _ => False)
    (hsub : ZeroExtensionRanks.Sub (rDir st) (nDir st)) :
    let st' := nextState A pcall0 cparams crypto codec st tr qy
    let ptr := pTr A pcall0 cparams crypto codec st tr qy
    st'.stable = st.stable ∧ st'.time = st.time ∧ st'.delay = st.delay ∧
    (match tr.base with
     | .local_ dest _ _ =>
       (∀ i, toM st dest = some i →
         (sSt st').extra = AbstractReplica.nextExtra A
           (AbstractProtocol2OptionalBroadcast.codec2 codec) (sSt st) ptr ∧
         ∀ j n', HonestNode (sSt st').nodes j n' ↔
           ∃ n, HonestNode (sSt st).nodes j n ∧
             AbstractReplica.nextNode (wf A.opcodec) (rpCall pcall0 codec (rDir st))
               (sCrypto crypto st) (AbstractProtocol2OptionalBroadcast.codec2 codec)
               (sSt st) ptr j n = n') ∧
       (toM st dest = none →
         (sSt st').extra = (sSt st).extra ∧ (sSt st').nodes = (sSt st).nodes)
     | .global _ => True) ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h.elim
  obtain ⟨hlen, hn⟩ := nextState_nodes A pcall0 cparams crypto codec st dest
    ctx l abs qy
  obtain ⟨-, -, hnd, hrd, -, -⟩ := nextState_zdirs A pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ qy
  have hex := nextState_zextra_local A pcall0 cparams crypto codec st dest ctx l
    abs qy
  have hseat := nextState_seats_local A pcall0 cparams crypto codec st dest ctx l
    abs qy
  intro st' ptr
  refine ⟨?_, ?_, ?_, ?_, hlen, ?_⟩
  · simp [st', nextState, ProofBuilder.next, rTr,
        ProofBuilder.restrictTransition]
  · simp [st', nextState, ProofBuilder.next, rTr,
        ProofBuilder.restrictTransition]
  · simp [st', nextState, ProofBuilder.next, rTr,
        ProofBuilder.restrictTransition]
  · simp only
    refine ⟨fun i hv => ?_, fun hv => ?_⟩
    · obtain ⟨c, l', hp⟩ := pTr_member A pcall0 cparams crypto codec st dest ctx
        l abs qy hv
      have hnoop : ¬ ZeroExtensionSpec.isNoop
          (pTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
            qy).base = true := by
        rw [hp]; simp [ZeroExtensionSpec.isNoop]
      have hea : (sSt st').extra =
          (stackSpec (LM := LM) (P1 := P1) (P3 := P3) (Nonce := Nonce) A).extra'
            (sCrypto crypto st) (AbstractProtocol2OptionalBroadcast.codec2 codec)
            (pcall0.second.2 (rDir st)) (sSt st)
            (pTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
              qy) := by
        rw [sSt_extra]
        simp only [st']
        rw [hex]
        unfold ZeroExtensionSpec.extra'
        rw [ite_of_neg]
        · rfl
        · exact hnoop
      refine ⟨by rw [hea]; rfl, fun j n' => ?_⟩
      apply honestNode_of_map
      rw [sSt_nodes, sSt_nodes, ZeroExtensionSpec.projSeats_getElem?,
        ZeroExtensionSpec.projSeats_getElem?, hnd, hrd]
      split_ifs with hj
      · rw [hseat]
        have hm : ZeroExtensionRanks.toMember
            (AbstractProtocol2OptionalBroadcast.state2 st).extra.dir
            (AbstractProtocol2OptionalBroadcast.state2 st).extra.pub.2
            (ZeroExtensionRanks.toFull (nDir st) (rDir st) j) = some j :=
          ZeroExtensionRanks.toMember_toFull hsub hj
        rcases (AbstractProtocol2OptionalBroadcast.nodes2 st.nodes)[
            ZeroExtensionRanks.toFull (nDir st) (rDir st) j]? with _ | _ | s0
        · rfl
        · rfl
        · rcases s0 with n | _
          · simp only [Option.map_some, ZeroExtensionSpec.node']
            rw [ite_of_neg]
            · rw [hm]
              rfl
            · exact hnoop
          · rfl
      · rfl
    · have hp := pTr_nonmember A pcall0 cparams crypto codec st dest ctx l abs qy
        hv
      have hnoop : ZeroExtensionSpec.isNoop
          (pTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
            qy).base = true := by
        rw [hp]; rfl
      refine ⟨?_, ?_⟩
      · rw [sSt_extra, sSt_extra]
        simp only [st']
        rw [hex]
        unfold ZeroExtensionSpec.extra'
        rw [ite_of_pos]
        · rfl
        · exact hnoop
      · apply List.ext_getElem?
        intro j
        rw [sSt_nodes, sSt_nodes, ZeroExtensionSpec.projSeats_getElem?,
          ZeroExtensionSpec.projSeats_getElem?, hnd, hrd]
        split_ifs with hj
        · rw [hseat]
          rcases (AbstractProtocol2OptionalBroadcast.nodes2 st.nodes)[
              ZeroExtensionRanks.toFull (nDir st) (rDir st) j]? with _ | _ | s0
          · rfl
          · rfl
          · rcases s0 with n | _
            · simp only [Option.map_some, ZeroExtensionSpec.node']
              rw [ite_of_pos]
              exact hnoop
            · rfl
        · rfl
  · intro i hi
    rw [hn i hi, Option.isSome_map]

theorem child_step_local_fe {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h : match tr.base with | .local_ .. => True | .global _ => False) :
    let st' := nextState A pcall0 cparams crypto codec st tr qy
    let ftr := fTr A pcall0 cparams crypto codec st tr qy
    st'.extra.first = AbstractFrontend.nextBase (fepCall pcall0 codec) crypto
        (fSt st) ftr ∧
    (∀ i : Nat, ∀ hi : i < st.nodes.length ∧ st.nodes[i]!.isSome = true,
      ∀ hi' : st'.nodes[i]!.isSome = true, (st'.nodes[i]!.get hi').first =
          AbstractFrontend.nextNode (fepCall pcall0 codec) crypto
            (fSt st) ftr i (st.nodes[i]!.get hi.2).first) := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h.elim
  obtain ⟨-, hn⟩ := nextState_nodes A pcall0 cparams crypto codec st dest
    ctx l abs qy
  intro st' ftr
  refine ⟨?_, ?_⟩
  · simp only [st', ftr, nextState, ProofBuilder.next, rTr,
      ProofBuilder.restrictTransition, Bool.false_eq_true, false_and,
        ↓reduceIte, fTr, cVx,
      childSpec, AbstractProtocol2OptionalBroadcast.spec,
        AbstractProtocol2OptionalBroadcast.extra,
      AbstractFrontend.spec, feCodec, fepCall, fSt]
  · intro i hi hi'
    have e := hn i hi.1
    have hget : (st'.nodes[i]!).get hi' =
        ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce)
          A).node' crypto codec pcall0) st
          (rTr A pcall0 cparams crypto codec ⟨.local_ dest ctx l, abs⟩ qy) i
          (st.nodes[i]!.get hi.2) := by
      simp only [st', e, Option.get_map]
    rw [hget]
    simp only [cVx, childSpec, AbstractProtocol2OptionalBroadcast.spec,
      AbstractProtocol2OptionalBroadcast.node, AbstractFrontend.spec, ftr,
      fTr, feCodec, fepCall, fSt]

theorem ite_subset_union_empty {α : Type} {c : Prop} {_ : Decidable c}
    (a b : Set α) (h : c → a ⊆ b ∪ ∅) : (if c then a else b) ⊆ b := by
  by_cases hc : c
  · rw [ite_of_pos hc]; simpa using h hc
  · rw [ite_of_neg hc]

theorem child_step_global {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h : match tr.base with | .global _ => True | .local_ .. => False) :
    let st' := nextState A pcall0 cparams crypto codec st tr qy
    st'.nodes = st.nodes ∧
    (st'.extra.second.a.first.mach, st'.extra.second.a.first.done,
      st'.extra.second.a.first.logReqs) =
      (st.extra.second.a.first.mach, st.extra.second.a.first.done,
        st.extra.second.a.first.logReqs) ∧
    st'.extra.second.a.first.params = st.extra.second.a.first.params ∧
    st'.extra.second.a.second.params = st.extra.second.a.second.params ∧
    st'.extra.first = st.extra.first ∧
    st'.extra.second.a.first.vouched ⊆ st.extra.second.a.first.vouched ∧
    st'.extra.second.a.first.vouchedReqs ⊆ st.extra.second.a.first.vouchedReqs := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · intro st'
    have key : st'.nodes = st.nodes ∧
        (st'.extra =
            ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce)
            A).extra' crypto codec pcall0) st
            (rTr A pcall0 cparams crypto codec ⟨.global g, abs⟩ qy) ∨
        st'.extra = st.extra) := by
      cases g <;> simp only [st', nextState, ProofBuilder.next, rTr,
        ProofBuilder.restrictTransition] <;> split_ifs <;> simp
    obtain ⟨hnodes, hx⟩ := key
    refine ⟨hnodes, ?_⟩
    rcases hx with hx | hx
    · rw [hx]
      simp only [cVx, childSpec, AbstractProtocol2OptionalBroadcast.spec,
        AbstractProtocol2OptionalBroadcast.extra, ZeroExtensionSpec.vertex,
        ZeroExtensionSpec.extra', ZeroExtensionSpec.projAtr,
        ZeroExtensionSpec.projBase, stackSpec,
          AbstractFrontend.spec,
        AbstractFrontend.nextBase,
          AbstractProtocol2OptionalBroadcast.state1,
        AbstractProtocol2OptionalBroadcast.state2,
          AbstractProtocol2OptionalBroadcast.transition1,
          AbstractProtocol2OptionalBroadcast.transition2,
        AbstractProtocol2OptionalBroadcast.wrapTransition,
        AbstractProtocol2OptionalBroadcast.lockstep1,
        AbstractProtocol2OptionalBroadcast.lockstep2,
        rTr, ProofBuilder.restrictTransition, AbstractReplica.spec,
        ProofBuilder.Vertex.build]
      cases g <;>
        simp only [ZeroExtensionSpec.isNoop, ↓reduceIte, Bool.false_eq_true,
          ZeroExtensionSpec.projAbs, AbstractReplica.nextExtra_global,
          AbstractReplica.nextVouchedReqs, AbstractReplica.checkedReqsOf,
          AbstractReplica.lsTr] <;>
        first
        | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try trivial
           all_goals exact ite_subset_union_empty _ _ id)
    · rw [hx]; exact ⟨rfl, rfl, rfl, rfl, subset_refl _, subset_refl _⟩
  · exact h.elim

theorem query_parts {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) (id : NodeID)
    (evt : Event) (qy : Query A.Result)
    (h1 : ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce)
      A).Qyp crypto codec pcall0) st id evt qy)
    (hs : Seated st) {n : Node A.Machine A.Result}
    (h2 : HonestNode st.nodes id n) {i : NodeID} (hv : toM st id = some i) :
    ∃ q s, qy.second = some q ∧ n.second = .member s ∧
      HonestNode (sSt st).nodes i s ∧
      AbstractReplica.QueryValidHelper A
        (rpCall pcall0 codec (rDir st))
        (AbstractProtocol2OptionalBroadcast.codec2 codec) (sSt st) i evt q s := by
  obtain ⟨s, hsm, hsi⟩ := seat_member hs h2 hv
  obtain ⟨-, hz⟩ := h1
  have hv' : ZeroExtensionRanks.toMember
      (AbstractProtocol2OptionalBroadcast.state2 st).extra.dir
      (AbstractProtocol2OptionalBroadcast.state2 st).extra.pub.2 id = some i := hv
  rcases hq : qy.second with _ | q
  · simp only [ZeroExtensionSpec.vertex, ZeroExtensionSpec.Qyp, hq, hv'] at hz
  simp only [ZeroExtensionSpec.vertex, ZeroExtensionSpec.Qyp, hq, hv'] at hz
  obtain ⟨hr, -⟩ := hz
  simp only [stackSpec, AbstractReplica.spec, AbstractReplica.QueryValid] at hr
  change ifHonest (sSt st).nodes i _ True at hr
  rw [ifHonest_of_honestNode hsi] at hr
  exact ⟨q, s, rfl, hsm, hsi, hr⟩

theorem query_parts_zero {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App) (pcall0 : PrePrivateCall LM P1 P5)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) (id : NodeID)
    (evt : Event) (qy : Query A.Result)
    (h1 : ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce)
      A).Qyp crypto codec pcall0) st id evt qy)
    (hv : toM st id = none) : qy.second = none := by
  obtain ⟨-, hz⟩ := h1
  have hv' : ZeroExtensionRanks.toMember
      (AbstractProtocol2OptionalBroadcast.state2 st).extra.dir
      (AbstractProtocol2OptionalBroadcast.state2 st).extra.pub.2 id = none := hv
  rcases hq : qy.second with _ | q
  · rfl
  · simp only [ZeroExtensionSpec.vertex, ZeroExtensionSpec.Qyp, hq, hv'] at hz

theorem query_parts_fe {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) (id : NodeID)
    (evt : Event) (qy : Query A.Result)
    (h1 : ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce)
      A).Qyp crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    AbstractFrontend.QueryValidHelper (feCodec codec) (fepCall pcall0 codec)
      (fSt st) id evt qy.first (st.nodes[id]!.get h2.2).first := by
  obtain ⟨hf, -⟩ := h1
  obtain ⟨hlen, hsome, hget⟩ := nodes_honest_fe st
  have h0 : id < (fSt st).nodes.length ∧ (fSt st).nodes[id]!.isSome = true :=
    ⟨by rw [hlen]; exact h2.1, by rw [hsome id h2.1]; exact h2.2⟩
  simp only [AbstractFrontend.spec, AbstractFrontend.QueryValid] at hf
  change ifHonest (fSt st).nodes id _ True at hf
  rw [ifHonest_eq_dite, dite_of_pos h0, hget id h2 h0.2] at hf
  exact hf

end ReplicationServiceRestriction
