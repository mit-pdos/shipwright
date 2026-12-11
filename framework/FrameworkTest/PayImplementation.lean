import Framework.Std.Program.ProgramBuilder
import FrameworkTest.PayAPI

open Runtime (Event)

namespace PayImplementation

abbrev ServiceContext := ServiceAPI.Context PayAPI.Transaction

abbrev ServiceQuery := ServiceAPI.Query PayAPI.Transaction PayAPI.Receipt

def context {Message : Type} (_codec : Codec.Bytes Message) (_evt : Event)
    (_qy : ServiceQuery) (ctx : PayAPI.Context) : ServiceContext :=
  { issue := ctx.issue }

def interface {Message : Type} (_codec : Codec.Bytes Message)
    (_evt : Event) (qy : ServiceQuery) : PayAPI.Query :=
  { receipts := qy.notifications }

def pp0 : PayAPI.Parameters :=
  { size := 0, leader := 0, cduration := 0, vduration := 0, capacity := 0,
      allotment := 0,
    period := 0, window := 0, init := Dafny.Map.empty, id := 0 }

def pp (params : PayAPI.Parameters) : PayAPI.Parameters :=
  params

def edge {Message : Type} : ProgramBuilder.Edge Message PayAPI.Parameters
      PayAPI.Parameters ServiceContext
      ServiceQuery PayAPI.Context PayAPI.Query :=
  { pp0 := PayImplementation.pp0, pp := PayImplementation.pp, ctx := context,
      qy := interface }

end PayImplementation
