import Lib4.Pbft3.RSMGen
import Lib4.Pbft3.PaymentsMain
import Lib4.Pbft3.PaymentsImplementation
import Lib4.Pbft3.PaymentLatchImplementation
import Lib4.Pbft3.SimplePaymentsImplementation
import Lib4.Pbft3.SimplePaymentsDirectImplementation

open EnumeratedNetwork (LazySignature Buffer)

namespace TopLevel

abbrev PaymentsServiceLeaf (N M : Type) (Env : Type := Buffer)
    (LazySig : Type := LazySignature) :=
  ProgramBuilder.Leaf SimplePaymentsDirectImplementation.ServiceParameters N Env
    M SimplePaymentsDirectImplementation.ServiceContext LazySig
      SimplePaymentsDirectImplementation.ServiceQuery

def paymentsProgram {N M Env LazySig : Type}
    (l : PaymentsServiceLeaf N M Env LazySig) :=
  ProgramBuilder.fold1
    { leaf := ProgramBuilderSum2.fold2 ⟨ProgramBuilder.fold1
         { leaf := l, edge := PaymentsImplementation.edge },
         PaymentLatchImplementation.leaf⟩,
      edge := SimplePaymentsImplementation.edge }

def simplePaymentsProgram {N M Env LazySig : Type}
    (l : PaymentsServiceLeaf N M Env LazySig) :=
  ProgramBuilder.fold1
    { leaf := ProgramBuilderSum2.fold2 ⟨l, PaymentLatchImplementation.leaf⟩,
      edge := SimplePaymentsDirectImplementation.edge }

end TopLevel

namespace PaymentsMain

abbrev Node :=
  RSMMain.Node LazySignature PaymentsAPI.Balances PaymentsAPI.Receipt ×
    PaymentLatchImplementation.Node

def build {Env LazySig : Type} (opcodec : Codec.Bytes PaymentsAPI.Transaction)
    (mcodec : Codec.Bytes PaymentsAPI.Balances)
    (rcodec : Codec.Bytes PaymentsAPI.Receipt) (init0 : PaymentsAPI.Balances) :
    Runtime.Program (SimplePaymentsAPI.Parameters RSMImplementation.Private)
      (RSMMain.Node LazySig PaymentsAPI.Balances PaymentsAPI.Receipt ×
        PaymentLatchImplementation.Node) Env SimplePaymentsAPI.Context LazySig ×
    Runtime.QueryHandler
      (RSMMain.Node LazySig PaymentsAPI.Balances PaymentsAPI.Receipt ×
        PaymentLatchImplementation.Node) LazySig SimplePaymentsAPI.Query :=
  ProgramBuilder.build (TopLevel.simplePaymentsProgram
    (RSMMain.buildKG (Env := Env) (LazySig := LazySig)
      (PaymentsAPI.app opcodec mcodec rcodec) init0).leaf)

end PaymentsMain
