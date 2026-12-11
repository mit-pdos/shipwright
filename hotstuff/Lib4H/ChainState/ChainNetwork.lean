import Framework.Netaux.SimpleNetwork
import Lib4H.HotStuff.ChainStateImplementation

open EnumeratedNetwork (Cryptosystem LazySignature)
open Classical

namespace ChainNetwork

abbrev State :=
  EnumeratedNetwork.State ChainStateImplementation.Node

abbrev Transition (Nonce : Type) :=
  EnumeratedNetwork.Transition ChainStateAPI.Context Nonce

abbrev Task := EnumeratedNetwork.Task

noncomputable def spec {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes ChainStateImplementation.Message)
    (params : List (Option ChainStateAPI.Parameters)) :
    SimpleSpec.T State (Transition Nonce) Task :=
  let prog := ProgramCodec.program ChainStateImplementation.program codec
  SimpleNetwork.spec prog crypto addr params

end ChainNetwork
