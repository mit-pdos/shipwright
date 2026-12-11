import Framework.Netaux.SimpleNetwork
import Lib4.Pbft3.FrontendImplementation

open EnumeratedNetwork (Cryptosystem)
open Classical

namespace FrontendNetwork

abbrev State := EnumeratedNetwork.State FrontendImplementation.Node

abbrev Transition (Nonce : Type) :=
    EnumeratedNetwork.Transition FrontendAPI.Context Nonce

abbrev Task := EnumeratedNetwork.Task

noncomputable def spec {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes FrontendAPI.Message)
    (params : List (Option FrontendAPI.Parameters)) :
    SimpleSpec.T State (Transition Nonce) Task :=
  let prog := ProgramCodec.program FrontendImplementation.program codec
  SimpleNetwork.spec prog crypto addr params

end FrontendNetwork
