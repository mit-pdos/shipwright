import Framework.EnumeratedNetwork
import Lib4H.HotStuff.HSViewChangeVoteImplementation

open Runtime (NodeID)
open EnumeratedNetwork (LazySignature)
open Classical

namespace HSViewChangeRemoveNetwork

def ValidContextAt (node : HSViewChangeVoteImplementation.Node LazySignature)
    (ctx : HSViewChangeVoteAPI.Context) : Prop :=
  (node.vproof.isSome → ctx.checkViewProof node.vproof.get!.1 ()) ∧
  (node.send.isSome ∧ node.send.get!.isSome →
    (ctx.checkPrepareCertificate node.send.get!.get!.1 ()).isSome)

def ValidContext (nodes : List
    (Option (HSViewChangeVoteImplementation.Node LazySignature)))
    (ctx : HSViewChangeVoteAPI.Context) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
    ValidContextAt nodes[id]!.get! ctx

end HSViewChangeRemoveNetwork
