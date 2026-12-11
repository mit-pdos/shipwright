import Framework.Netaux.SimpleNetwork
import Lib4.Pbft3.ViewChangeVoteImplementation

open EnumeratedNetwork (Cryptosystem LazySignature)
open Classical

namespace ViewChangeNetwork

abbrev State :=
    EnumeratedNetwork.State (ViewChangeVoteImplementation.Node LazySignature)

abbrev Transition (Nonce : Type) :=
    EnumeratedNetwork.Transition ViewChangeVoteAPI.Context Nonce

abbrev Task := EnumeratedNetwork.Task

noncomputable def spec {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ViewChangeVoteImplementation.Message)
    (params : List (Option ViewChangeVoteAPI.Parameters)) :
    SimpleSpec.T State (Transition Nonce) Task :=
  let prog : EnumeratedNetwork.Program ViewChangeVoteAPI.Parameters
      (ViewChangeVoteImplementation.Node LazySignature)
        ViewChangeVoteAPI.Context :=
    ProgramCodec.program ViewChangeVoteImplementation.program codec
  SimpleNetwork.spec prog crypto addr params

end ViewChangeNetwork
