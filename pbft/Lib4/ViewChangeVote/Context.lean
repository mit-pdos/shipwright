import Framework.EnumeratedNetwork
import Lib4.Pbft3.ViewChangeVoteImplementation

open Runtime (NodeID)
open EnumeratedNetwork (LazySignature)
open Classical

namespace ViewChangeRemoveNetwork

def ValidContextAt (node : ViewChangeVoteImplementation.Node LazySignature)
    (ctx : ViewChangeVoteAPI.Context) : Prop :=
  (node.vproof.isSome → ctx.checkViewProof node.vproof.get!.1 ()) ∧
  (node.send.isSome ∧ node.send.get!.isSome →
    (ctx.checkPrepareCertificate node.send.get!.get!.1 ()).isSome)

def ValidContext (nodes : List
    (Option (ViewChangeVoteImplementation.Node LazySignature)))
    (ctx : ViewChangeVoteAPI.Context) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
    ValidContextAt nodes[id]!.get! ctx

end ViewChangeRemoveNetwork
