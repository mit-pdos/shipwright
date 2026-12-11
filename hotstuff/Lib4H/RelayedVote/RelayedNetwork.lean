import Framework.Netaux.SimpleNetwork
import Lib4H.HotStuff.RelayedVoteImplementation

open EnumeratedNetwork (Cryptosystem LazySignature)
open Classical

namespace RelayedNetwork

abbrev State :=
    EnumeratedNetwork.State (RelayedVoteImplementation.Node LazySignature)

abbrev Transition (Nonce : Type) :=
    EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce

abbrev Task := EnumeratedNetwork.Task

noncomputable def spec {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (params : List (Option RelayedVoteAPI.Parameters)) :
    SimpleSpec.T State (Transition Nonce) Task :=
  let prog := ProgramCodec.program RelayedVoteImplementation.program codec
  SimpleNetwork.spec prog crypto addr params

end RelayedNetwork
