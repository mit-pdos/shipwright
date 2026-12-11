import Lib4.Pbft3.SumCodec2Example
import Framework.Pbftaux.Spec.AbstractProtocol2Sum

namespace AbstractProtocol2OptionalBroadcast

export AbstractProtocol2Sum
  (Equivalence nodes1 nodes1_spec nodes1_length nodes1_getElem!
  nodes2 nodes2_spec
  nodes2_length nodes2_getElem! nodes1_set nodes2_set state1 state2 And
    encode1 encode2
  decode1 decode2 codec1 codec2 QueryOk wrapTransition lockstep1
    lockstep2 transition1 transition2 extra node Fair spec)

end AbstractProtocol2OptionalBroadcast
