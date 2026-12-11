import Framework.Netaux.SimpleNetwork
import Lib4H.HotStuff.HSViewChangeVoteImplementation

open EnumeratedNetwork (Cryptosystem LazySignature)
open Classical

namespace HSViewChangeNetwork

abbrev State :=
    EnumeratedNetwork.State (HSViewChangeVoteImplementation.Node LazySignature)

abbrev Transition (Nonce : Type) :=
    EnumeratedNetwork.Transition HSViewChangeVoteAPI.Context Nonce

abbrev Task := EnumeratedNetwork.Task

noncomputable def spec {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (params : List (Option HSViewChangeVoteAPI.Parameters)) :
    SimpleSpec.T State (Transition Nonce) Task :=
  let prog : EnumeratedNetwork.Program HSViewChangeVoteAPI.Parameters
      (HSViewChangeVoteImplementation.Node LazySignature)
        HSViewChangeVoteAPI.Context :=
    ProgramCodec.program HSViewChangeVoteImplementation.program codec
  SimpleNetwork.spec prog crypto addr params

end HSViewChangeNetwork
