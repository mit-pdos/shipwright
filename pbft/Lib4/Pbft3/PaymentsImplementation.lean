import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.PaymentsAPI
import Lib4.Pbft3.RSMImplementation

open Runtime (Event)

namespace PaymentsImplementation

abbrev ImplParameters :=
    PaymentsAPI.Parameters RSMImplementation.Private

abbrev ServiceContext := ReplicationServiceAPI.Context PaymentsAPI.Transaction

abbrev ServiceQuery :=
    ReplicationServiceAPI.Query PaymentsAPI.Transaction PaymentsAPI.Receipt

def context {Message : Type} (_codec : Codec.Bytes Message) (_evt : Event)
    (_qy : ServiceQuery) (ctx : PaymentsAPI.Context) : ServiceContext :=
  { issue := ctx.issue }

def interface {Message : Type} (_codec : Codec.Bytes Message)
    (_evt : Event) (qy : ServiceQuery) : PaymentsAPI.Query :=
  { receipts := qy.notifications }

def pp0 : ImplParameters :=
  { dir := default,
    priv := { leader := 0, cduration := 0, vduration := 0, capacity := 0,
               allotment := 0,
              period := 0, window := 0, ppspeculate := 0, replicas := default },
    init := Dafny.Map.empty, id := 0 }

def pp (params : ImplParameters) : ImplParameters :=
  params

def edge {Message : Type} :
    ProgramBuilder.Edge Message ImplParameters ImplParameters ServiceContext
      ServiceQuery PaymentsAPI.Context PaymentsAPI.Query :=
  { pp0 := PaymentsImplementation.pp0, pp := PaymentsImplementation.pp, ctx :=
      context, qy := interface }

end PaymentsImplementation
