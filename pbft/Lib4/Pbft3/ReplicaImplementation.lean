import Lib4.Pbft3.ReplicaAPI
import Lib4.Pbft3.ExecutorImplementation
import Lib4.Pbft3.ReplicatedLogServiceImplementation

open Runtime (NodeID Event)

namespace ReplicaImplementation

abbrev Parameters (Machine : Type) :=
  ReplicaAPI.Parameters ReplicatedLogServiceImplementation.PrivateParameters Machine

abbrev Query2 (Result : Type) :=
  JoinToExample.X2 ReplicatedLogServiceAPI.Query (ExecutorAPI.Query Result)

abbrev Context2 :=
  JoinToExample.X2 ReplicatedLogServiceAPI.Context ExecutorAPI.Context

def cmds (ls : ReplicatedLogServiceAPI.Query)
    (chk : ReplicatedLogServiceAPI.CheckQ) (run : Bool) (_ : Unit) :
    List ExecutorAPI.Command :=
  if run then ls.delivered chk else []

def install (ls : ReplicatedLogServiceAPI.Query)
    (chk : ReplicatedLogServiceAPI.CheckQ) (run : Bool) (_ : Unit) :
    ExecutorAPI.Install :=
  if run then ls.install chk else none

def snapshot {Result : Type} (ls : ReplicatedLogServiceAPI.Query)
    (chk : ReplicatedLogServiceAPI.CheckQ) (xc : ExecutorAPI.Query Result)
    (run : Bool) (_ : Unit) : Runtime.Message :=
  xc.snapshotAfter none (cmds ls chk run ())

def results {Result : Type} (ls : ReplicatedLogServiceAPI.Query)
    (xc : ExecutorAPI.Query Result) (run : Bool)
    (chk : ReplicatedLogServiceAPI.CheckQ) :
    List (ExecutorAPI.Key × Runtime.Message) :=
  if run then xc.allResults (ls.install chk) (ls.delivered chk) else []

@[inline]
def contextHelper {LM Result : Type} (codec : Codec.Bytes (ReplicaAPI.MessageL LM))
    (evt : Event) (qy : Query2 Result) (ctx : ReplicaAPI.Context) : Context2 :=
  let ls := qy.first
  let xc := qy.second
  let run := ReplicaAPI.logMessage codec evt
  { first :=
      { incoming := ctx.incoming, readRequest := ctx.readRequest,
        checkRequest := ctx.checkRequest,
        snapshot := ReplicaImplementation.snapshot ls ctx.checkRequest xc run },
    second :=
      { cmds := ReplicaImplementation.cmds ls ctx.checkRequest run,
        install := ReplicaImplementation.install ls ctx.checkRequest run } }

def context {LM Result : Type} (codec : Codec.Bytes (ReplicaAPI.MessageL LM)) (evt : Event)
    (qy : Query2 Result) (ctx : ReplicaAPI.Context) : Context2 :=
  contextHelper codec evt qy ctx

def interface {LM Result : Type} (codec : Codec.Bytes (ReplicaAPI.MessageL LM))
    (evt : Event) (qy : Query2 Result) : ReplicaAPI.Query :=
  { results := ReplicaImplementation.results qy.first qy.second
      (ReplicaAPI.logMessage codec evt),
    epoch := qy.first.epoch }

def pp0 {Machine : Type} (init0 : Machine) : Parameters Machine :=
  (ReplicatedLogServiceImplementation.pp0, ExecutorImplementation.pp0 init0)

def pp {Machine : Type} (params : Parameters Machine) : Parameters Machine :=
  params

@[inline]
def edge {LM Machine Result : Type} (init0 : Machine) :
    ProgramBuilder.Edge (ReplicaAPI.MessageL LM) (Parameters Machine) (Parameters Machine)
      Context2 (Query2 Result) ReplicaAPI.Context ReplicaAPI.Query :=
  ⟨pp0 init0, pp, context, interface⟩

end ReplicaImplementation
