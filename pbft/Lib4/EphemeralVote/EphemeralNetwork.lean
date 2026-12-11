import Framework.Netaux.SimpleNetwork
import Lib4.Pbft3.EphemeralVoteImplementation

open EnumeratedNetwork (Cryptosystem LazySignature)
open Classical

namespace EphemeralNetwork

abbrev State :=
    EnumeratedNetwork.State (EphemeralVoteImplementation.Node LazySignature)

abbrev Transition (Nonce : Type) :=
    EnumeratedNetwork.Transition EphemeralVoteAPI.Context Nonce

abbrev Task := EnumeratedNetwork.Task

noncomputable def spec {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (params : List (Option EphemeralVoteAPI.Parameters)) :
    SimpleSpec.T State (Transition Nonce) Task :=
  let prog := ProgramCodec.program EphemeralVoteImplementation.program codec
  SimpleNetwork.spec prog crypto addr params

end EphemeralNetwork
