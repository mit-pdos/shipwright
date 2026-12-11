import Framework.Netaux.SimpleNetwork
import Lib4.Pbft3.ClientImplementation

open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ClientNetwork

abbrev State := EnumeratedNetwork.State ClientImplementation.Node

abbrev Transition (Nonce : Type) := EnumeratedNetwork.Transition ClientAPI.Context Nonce

abbrev Task := EnumeratedNetwork.Task

noncomputable def spec {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ClientImplementation.Message)
    (params : List (Option ClientImplementation.ImplParameters)) :
    SimpleSpec.T State (Transition Nonce) Task :=
  let prog := ProgramCodec.program ClientImplementation.program codec
  SimpleNetwork.spec prog crypto addr params

end ClientNetwork
