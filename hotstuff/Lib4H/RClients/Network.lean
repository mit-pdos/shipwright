import Framework.Netaux.SimpleNetwork
import Lib4H.HotStuff.RClientsImplementation

open EnumeratedNetwork (Cryptosystem LazySignature)
open Classical

namespace RClientsNetwork

abbrev State :=
  EnumeratedNetwork.State RClientsImplementation.Node

abbrev Transition (Nonce : Type) :=
  EnumeratedNetwork.Transition RClientsAPI.Context Nonce

end RClientsNetwork
