import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.ReplicaImplementation
import Lib4.Pbft3.ProgramBuilderSum2Example
import Lib4.Pbft3.FrontendImplementation
import Framework.Std.Program.ZeroExtensionProgram

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum)

namespace RSMImplementation

@[ext]
structure PrivateParameters where
  leader : NodeID
  cduration : Time
  vduration : Time
  capacity : SeqNum
  allotment : SeqNum
  period : SeqNum
  window : SeqNum
  ppspeculate : Nat
  maxBatch : Nat := 0
  replicas : Runtime.Directory.Indexed
  deriving DecidableEq, Repr, Inhabited

abbrev Private := PrivateParameters

abbrev ImplParameters := ReplicationServiceAPI.Parameters Private

def ServiceConfigured (size : NodeID) (p : PrivateParameters) : Prop :=
  p.capacity > 0 ∧
  p.allotment > 0 ∧
  p.allotment * size < p.capacity ∧
  0 < p.period ∧
  p.period < p.window

def rsConfigured {Machine : Type}
    (params : List (Option (ImplParameters Machine))) : Prop :=
  ∀ (i : Nat) (p : ImplParameters Machine), HonestNode params i p →
    ServiceConfigured p.size p.priv

def rsImplParamsOk {Machine : Type}
    (params : List (Option (ImplParameters Machine))) : Prop :=
  rsConfigured params ∧
    ProofBuilder.Params.Identities ReplicationServiceAPI.Parameters.size
      ReplicationServiceAPI.Parameters.id params ∧
    ProofBuilder.Params.ExistsHonest params ∧
    ProofBuilder.Params.Agree ReplicationServiceAPI.Parameters.priv params

def replicaIds {Machine : Type} (p : ImplParameters Machine) : List NodeID :=
  (List.range p.size).filter
    (fun i => (p.priv.replicas.idOfKey? (p.dir.key! i)).isSome)

def memberRank? {Machine : Type} (p : ImplParameters Machine) : Option NodeID :=
  p.priv.replicas.idOfKey? (p.dir.key! p.id)

abbrev StackParameters (Machine : Type) :=
  ReplicatedLogServiceImplementation.ImplParameters ×
    ExecutorAPI.Parameters Machine

abbrev Parameters2 (Machine : Type) :=
  FrontendAPI.Parameters ×
    ZeroExtensionProgram.Record (StackParameters Machine) Unit

abbrev Query2S :=
  JoinToExample.X2 FrontendAPI.Query ReplicaAPI.Query

abbrev Query2 :=
  JoinToExample.X2 FrontendAPI.Query (Option ReplicaAPI.Query)

abbrev Context2 :=
  JoinToExample.X2 FrontendAPI.Context ReplicaAPI.Context

abbrev Message2L (LM : Type) :=
  JoinToExample.U2 FrontendAPI.Message (ReplicaAPI.MessageL LM)

abbrev Message2 (M : Type) := Message2L (ReplicatedLogServiceAPI.Message3 M)

def wellformed {Operation : Type} (opcodec : Codec.Bytes Operation)
    (pay : Runtime.Message) : Bool :=
  (opcodec.dec pay).isSome

def logMessage {LM : Type} (codec : Codec.Bytes (Message2L LM))
    (evt : Event) : Bool :=
  match evt with
  | .message msg _ =>
    let u := codec.dec msg
    match u with
    | some (.client (.view _)) => true
    | _ => false
  | _ => false

theorem logMessage_codec2 {LM : Type}
    (codec : Codec.Bytes (RSMImplementation.Message2L LM)) (evt : Event) :
    ReplicaAPI.logMessage (SumCodec2Example.codec2 codec) evt =
      logMessage codec evt := by
  cases evt with
  | timeout t => rfl
  | interrupt => rfl
  | message msg sigs =>
    simp only [ReplicaAPI.logMessage, logMessage,
      SumCodec2Example.codec2, SumCodec2.codec2, SumCodec2.decode2]
    cases codec.dec msg with
    | none => rfl
    | some u =>
      rcases u with v | c
      · rfl
      · rcases c <;> rfl

theorem logMessage_eventFor {LM : Type}
    (codec : Codec.Bytes (RSMImplementation.Message2L LM)) (evt : Event) :
    ReplicaAPI.logMessage (SumCodec2Example.codec2 codec)
        (ProgramBuilderSum2Example.eventFor codec.dec 2 evt) =
      logMessage codec evt := by
  cases evt with
  | timeout t => rfl
  | interrupt => rfl
  | message msg sigs =>
    simp only [ProgramBuilderSum2Example.eventFor, ProgramBuilderSum2.eventFor,
      logMessage]
    cases h : codec.dec msg with
    | none => rfl
    | some u =>
      cases u with
      | first v => rfl
      | second c =>
        simp only [ProgramBuilderSum2.tagOf, ↓reduceIte,
          ReplicaAPI.logMessage, SumCodec2Example.codec2,
          SumCodec2.codec2, SumCodec2.decode2, h]
        rcases c <;> rfl

theorem eventFor_run {LM : Type}
    (codec : Codec.Bytes (RSMImplementation.Message2L LM)) (evt : Event)
    (h : logMessage codec evt = true) :
    ProgramBuilderSum2Example.eventFor codec.dec 2 evt = evt := by
  cases evt with
  | timeout t => rfl
  | interrupt => rfl
  | message msg sigs =>
    simp only [logMessage] at h
    simp only [ProgramBuilderSum2Example.eventFor, ProgramBuilderSum2.eventFor]
    cases hd : codec.dec msg with
    | none => simp [hd] at h
    | some u =>
      cases u with
      | first v => simp [hd] at h
      | second c => rfl

def frontendMessage {LM : Type} (codec : Codec.Bytes (Message2L LM))
    (evt : Event) : Bool :=
  match evt with
  | .message msg _ =>
    let u := codec.dec msg
    match u with
    | some (.view _) => true
    | _ => false
  | _ => false

def issue {Operation : Type} (opcodec : Codec.Bytes Operation) (evt : Event)
    (ctx : ReplicationServiceAPI.Context Operation) : FrontendAPI.InterruptQ :=
  fun () =>
    match evt with
    | .interrupt =>
      let op := ctx.issue ()
      match op with
      | some o => FrontendAPI.InterruptR.sendRequest (opcodec.enc o)
      | none => FrontendAPI.InterruptR.noop
    | _ => FrontendAPI.InterruptR.noop

@[inline]
def contextHelperS {LM Operation : Type} (opcodec : Codec.Bytes Operation)
    (codec : Codec.Bytes (Message2L LM)) (evt : Event)
    (qy : Query2S) (ctx : ReplicationServiceAPI.Context Operation) :
    Context2 :=
  let fe := qy.first
  let rp := qy.second
  { first :=
      { interrupt := RSMImplementation.issue opcodec evt ctx,
        results := fun _ => rp.results fe.checkRequest,
        epoch := rp.epoch },
    second :=
      { incoming := fe.ingress, readRequest := fe.readRequest,
        checkRequest := fe.checkRequest } }

@[inline]
def contextZero {Operation : Type} (opcodec : Codec.Bytes Operation)
    (evt : Event) (ctx : ReplicationServiceAPI.Context Operation) : Context2 :=
  { first :=
      { interrupt := RSMImplementation.issue opcodec evt ctx,
        results := fun _ => [], epoch := fun _ => 0 },
    second :=
      { incoming := fun _ => none, readRequest := fun _ => none,
        checkRequest := fun _ => RuntimeLibrary.futureNone } }

@[inline]
def contextHelper {LM Operation : Type} (opcodec : Codec.Bytes Operation)
    (codec : Codec.Bytes (Message2L LM)) (evt : Event)
    (qy : Query2) (ctx : ReplicationServiceAPI.Context Operation) :
    Context2 :=
  match qy.second with
  | some s => contextHelperS opcodec codec evt ⟨qy.first, s⟩ ctx
  | none => contextZero opcodec evt ctx

def context {LM Operation : Type} (opcodec : Codec.Bytes Operation)
    (codec : Codec.Bytes (Message2L LM)) (evt : Event)
    (qy : Query2) (ctx : ReplicationServiceAPI.Context Operation) :
    Context2 :=
  contextHelper opcodec codec evt qy ctx

def notifications {Result : Type} (fe : FrontendAPI.Query)
    (rcodec : Codec.Bytes Result) (femsg : Bool) (_ : Unit) : List Result :=
  if femsg then
    ((fe.accepted ()).map (·.2)).filterMap rcodec.dec
  else
    []

def interface {LM Operation Result : Type} (rcodec : Codec.Bytes Result)
    (codec : Codec.Bytes (Message2L LM))
    (evt : Event) (qy : Query2) :
    ReplicationServiceAPI.Query Operation Result :=
  { unused := qy.first.freshCounter,
    notifications := RSMImplementation.notifications qy.first rcodec
      (frontendMessage codec evt) }

def pp0 {Machine : Type} (init0 : Machine) : ImplParameters Machine :=
  { dir := default,
    priv := { leader := 0, cduration := 0, vduration := 0, capacity := 0,
               allotment := 0,
              period := 0, window := 0, ppspeculate := 0, replicas := default },
    init := init0, id := 0 }

def stackAt {Machine : Type} (params : ImplParameters Machine) (r : NodeID) :
    StackParameters Machine :=
  let ls : ReplicatedLogServiceImplementation.ImplParameters :=
    { dir := params.priv.replicas,
      priv := { leader := params.priv.leader, cduration :=
                 params.priv.cduration,
                vduration := params.priv.vduration,
                ppspeculate := params.priv.ppspeculate, maxBatch := params.priv.maxBatch },
      capacity := params.priv.capacity, allotment := params.priv.allotment,
      period := params.priv.period, window :=
        params.priv.window, issuers := params.size, id := r }
  let xc : ExecutorAPI.Parameters Machine :=
    { size := params.priv.replicas.size, init := params.init, id := r,
      allotment := params.priv.allotment, dir := params.dir }
  (ls, xc)

def pp {Machine : Type} (params : ImplParameters Machine) :
    Parameters2 Machine :=
  let fe : FrontendAPI.Parameters :=
    { dir := params.dir, duration := params.priv.cduration,
      allotment := params.priv.allotment, replicas := replicaIds params,
      id := params.id, leader0 := params.priv.leader }
  let st : ZeroExtensionProgram.Record (StackParameters Machine) Unit :=
    { members := params.priv.replicas.dir,
      role := match memberRank? params with
        | some r => .inl (stackAt params r)
        | none => .inr () }
  (fe, st)

@[inline]
def edge {LM Machine Operation Result : Type} (init0 : Machine)
    (opcodec : Codec.Bytes Operation) (rcodec : Codec.Bytes Result) :
    ProgramBuilder.Edge (Message2L LM) (Parameters2 Machine)
      (ImplParameters Machine)
      Context2 Query2 (ReplicationServiceAPI.Context Operation)
      (ReplicationServiceAPI.Query Operation Result) :=
  ⟨pp0 init0, pp, context opcodec, interface rcodec⟩

instance instIds {Machine : Type} :
    ProofBuilder.Params.Ids (ImplParameters Machine) :=
  ⟨ReplicationServiceAPI.Parameters.dir, ReplicationServiceAPI.Parameters.id⟩

end RSMImplementation
