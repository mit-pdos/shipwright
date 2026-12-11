import Lib4.Pbft3.ParamsQuorum
import Framework.Std.Program.JoinProgram2Sum
import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.ClientImplementation
import Lib4.Pbft3.MultiviewAPI
import Lib4.Pbft3.OptionalBroadcastAPI
import Lib4.Pbft3.JoinToExample
import Lib4.Pbft3.MultiviewImplementation

open Runtime (NodeID Time Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)

namespace OptionalBroadcastImplementation

@[ext]
structure PrivateParameters where
  leader : NodeID
  cduration : Time
  vduration : Time
  deriving DecidableEq, Repr, Inhabited

abbrev Private := PrivateParameters

abbrev ImplParameters := OptionalBroadcastAPI.Parameters Private

def implParamsOk {PrivParams : Type}
    (params : List (Option (OptionalBroadcastAPI.Parameters PrivParams))) :
      Prop :=
  ProofBuilder.Params.Identities OptionalBroadcastAPI.Parameters.size
      OptionalBroadcastAPI.Parameters.id params ∧
    ProofBuilder.Params.ExistsHonest params ∧
    ProofBuilder.Params.Agree OptionalBroadcastAPI.Parameters.priv params

abbrev Parameters2 :=
    MultiviewAPI.Parameters × ClientImplementation.ImplParameters

abbrev Query2 := JoinToExample.X2 MultiviewAPI.Query ClientAPI.Query

abbrev Context2 := JoinToExample.X2 MultiviewAPI.Context ClientAPI.Context

def preprepareInterrupt (checkSendableMessage : RuntimeLibrary.FutureOption
      (ProtocolDefinitions.Value × ViewProof)) : MultiviewAPI.InterruptQ :=
  fun () =>
    let res := checkSendableMessage ()
    if res.isSome then
      MultiviewAPI.InterruptR.send (some res.get!.1) res.get!.2
    else
      MultiviewAPI.InterruptR.noop

def preprepareUnseal (checkReceivedMessage : ViewProof →
      RuntimeLibrary.FutureOption ProtocolDefinitions.Value) :
    MultiviewAPI.UnsealQ :=
  fun (proof : ViewProof) =>
    let fok := checkReceivedMessage proof
    fun () =>
      let res := fok ()
      if res.isSome then
        some (some res.get!)
      else
        none

def viewContext (qy : Query2) (_ctx : OptionalBroadcastAPI.Context) :
    MultiviewAPI.Context :=
  ⟨preprepareInterrupt qy.second.nowSendableMessage,
      preprepareUnseal qy.second.checkReceivedMessage⟩

def clientInterrupt (evt : Event) (qy : Query2)
    (ctx : OptionalBroadcastAPI.Context) : ClientAPI.InterruptQ :=
  fun () =>
    let commit :=
        qy.first.nowCommit (preprepareUnseal qy.second.checkReceivedMessage)
    let ctrl := ctx.interrupt ()

    if commit.isSome then
      ClientAPI.InterruptR.sendResponse commit.get!
    else
      match evt, ctrl with
      | .interrupt, .send val _ => ClientAPI.InterruptR.sendRequest val
      | _, _ => ClientAPI.InterruptR.noop

def nowCommitViewImpl (_evt : Event) (qy : Query2)
    (_ctx : OptionalBroadcastAPI.Context) (view : View) : Bool :=
  qy.first.nowCommitView view (preprepareUnseal qy.second.checkReceivedMessage)

def clientContext (evt : Event) (qy : Query2)
    (ctx : OptionalBroadcastAPI.Context) : ClientAPI.Context :=
  ⟨clientInterrupt evt qy ctx, nowCommitViewImpl evt qy ctx⟩

def context {Message : Type} (_codec : Codec.Bytes Message)
    (evt : Event) (qy : Query2) (ctx : OptionalBroadcastAPI.Context) :
    Context2 :=
  { first := viewContext qy ctx,
    second := clientContext evt qy ctx }

def interface {Message : Type} (_codec : Codec.Bytes Message)
    (_evt : Event) (qy : Query2) : OptionalBroadcastAPI.Query :=
  { nowTerminate := qy.second.nowTerminate }

def pp0 : ImplParameters :=
  { dir := default, client := 0, priv :=
      { leader := 0, cduration := 0, vduration := 0 }, id := 0 }

def pp (params : ImplParameters) : Parameters2 :=
  let v : MultiviewAPI.Parameters :=
    { dir := params.dir, leader0 := params.priv.leader, duration0 :=
        params.priv.vduration,
      id := params.id }
  let c : ClientImplementation.ImplParameters :=
    { dir := params.dir, priv := { leader0 := params.priv.leader },
        client := params.client,
      duration := params.priv.cduration, id := params.id }
  (v, c)

def edge {Message : Type} :
    ProgramBuilder.Edge Message Parameters2 ImplParameters Context2 Query2
      OptionalBroadcastAPI.Context OptionalBroadcastAPI.Query :=
  ⟨pp0, pp, context, interface⟩

instance instIds : ProofBuilder.Params.Ids ImplParameters :=
  ⟨OptionalBroadcastAPI.Parameters.dir, OptionalBroadcastAPI.Parameters.id⟩

def NamedNodes (params : List (Option ImplParameters)) : Prop :=
  ∀ (i : Nat) (p : ImplParameters), HonestNode params i p →
    p.priv.leader < p.size ∧ p.client < p.size

theorem pp_implParamsOk {dir : Runtime.Directory}
    {params : List (Option ImplParameters)}
    (h : implParamsOk params) (hq : ProofBuilder.Params.HonestQuorum params)
    (hd : ProofBuilder.Params.DirectoryAt OptionalBroadcastAPI.Parameters.dir
        dir params) (hn : NamedNodes params) :
    ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.UI dir)
      (fun p => ProofBuilder.Params.UI dir p ∧ ProofBuilder.Params.Agree
          ClientAPI.Parameters.priv p ∧ ClientImplementation.NamedNodes p)
      (ProofBuilder.mapParams pp params) :=
  ⟨(ProofBuilder.Params.UI.pair pp (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) ⟨⟨h.1, hq⟩, hd⟩).1,
    (ProofBuilder.Params.UI.pair pp (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) ⟨⟨h.1, hq⟩, hd⟩).2,
    ClientImplementation.agree_priv_map pp _ (fun pr => ⟨pr.leader⟩)
      (fun _ => rfl) h.2.2, by
      rw [ProofBuilder.Params.computeParams1_map,
        ProofBuilder.Params.mapParams_map, List.map_map, Option.map_comp_map]
      intro i q hq
      obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq
      exact hn i a ha⟩

end OptionalBroadcastImplementation
