import Framework.Std.Program.JoinProgram2Sum
import Lib4.Pbft3.PaymentLatchImplementation
import Lib4.Pbft3.RSMImplementation
import Lib4.Pbft3.SimplePaymentsAPI
import Lib4.Pbft3.JoinToExample

open Runtime (PublicKey Event)

namespace SimplePaymentsDirectImplementation

abbrev ImplParameters :=
    SimplePaymentsAPI.Parameters RSMImplementation.Private

abbrev ServiceParameters :=
    ReplicationServiceAPI.Parameters RSMImplementation.Private
      PaymentsAPI.Balances

abbrev Parameters2 := ServiceParameters × PaymentLatchAPI.Parameters

def implParamsOk (params : List (Option ImplParameters)) : Prop :=
  ProofBuilder.Params.Identities (fun p => p.pay.size)
    (fun p => p.pay.id) params

abbrev ServiceContext := ReplicationServiceAPI.Context PaymentsAPI.Transaction

abbrev ServiceQuery :=
  ReplicationServiceAPI.Query PaymentsAPI.Transaction PaymentsAPI.Receipt

abbrev Context2 := JoinToExample.X2 ServiceContext PaymentLatchAPI.Context

abbrev Query2 := JoinToExample.X2 ServiceQuery PaymentLatchAPI.Query

abbrev Message2 (M : Type) :=
    JoinToExample.U2 M PaymentLatchImplementation.Message

def paymentsEvent {M : Type} (codec : Codec.Bytes (Message2 M))
    (evt : Event) : Bool :=
  match evt with
  | .message msg _ =>
    let u := codec.dec msg
    match u with
    | some (.view _) => true
    | _ => false
  | _ => false

def start (evt : Event) (qy : Query2) (ctx : SimplePaymentsAPI.Context) :
    Option (PublicKey × PaymentsAPI.Amount) :=
  let pay := ctx.pay ()
  if (match evt with | .interrupt => true | _ => false) && qy.second.owner () &&
      !qy.second.busy () && pay.isSome then
    pay
  else
    none

def outcome {M : Type} (codec : Codec.Bytes (Message2 M)) (evt : Event)
    (qy : Query2) : Option Bool :=
  let receipts := qy.first.notifications ()
  if paymentsEvent codec evt && qy.second.owner () && receipts.length > 0 then
    some (match receipts[0]! with | .processed ok => ok | _ => false)
  else
    none

def issue (evt : Event) (qy : Query2)
    (ctx : SimplePaymentsAPI.Context) (_ : Unit) :
    Option PaymentsAPI.Transaction :=
  let start := SimplePaymentsDirectImplementation.start evt qy ctx
  if start.isSome then
    some (PaymentsAPI.Transaction.pay start.get!.1 start.get!.2) else none

def write {M : Type} (codec : Codec.Bytes (Message2 M))
    (evt : Event) (qy : Query2)
    (ctx : SimplePaymentsAPI.Context) (_ : Unit) : Option Bool :=
  if (start evt qy ctx).isSome then
    some true
  else if (outcome codec evt qy).isSome then
    some false
  else
    none

def context {M : Type} (codec : Codec.Bytes (Message2 M))
    (evt : Event) (qy : Query2) (ctx : SimplePaymentsAPI.Context) : Context2 :=
  { first := { issue := SimplePaymentsDirectImplementation.issue evt qy ctx },
    second :=
      { write := SimplePaymentsDirectImplementation.write codec evt qy ctx } }

def interface {M : Type} (codec : Codec.Bytes (Message2 M))
    (evt : Event) (qy : Query2) : SimplePaymentsAPI.Query :=
  { check := fun () => outcome codec evt qy }

def pp0 : ImplParameters :=
  { pay := { dir := default,
             priv := { leader := 0, cduration := 0, vduration :=
                        0, capacity := 0,
                       allotment := 0, period := 0, window :=
                         0, ppspeculate := 0,
                       replicas := default },
             init := Dafny.Map.empty, id := 0 },
    user := default }

def pp (params : ImplParameters) : Parameters2 :=
  (params.pay,
    { user := (params.pay.dir.idOfKey? params.user).getD params.pay.size,
      id := params.pay.id })

def edge {M : Type} :
    ProgramBuilder.Edge (Message2 M) Parameters2 ImplParameters Context2 Query2
      SimplePaymentsAPI.Context SimplePaymentsAPI.Query :=
  ⟨pp0, pp, context, interface⟩

end SimplePaymentsDirectImplementation
