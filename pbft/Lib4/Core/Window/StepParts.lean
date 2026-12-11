import Lib4.Core.Spec

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace CoreStep

def mcNow {P2 Nonce : Type} (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) : Time :=
  let dest := match mtr.base with | .local_ dest _ _ => dest | .global _ => 0
  let c := AbstractCore.clockAt mst dest
  let t0 := if c > node.time then c else node.time
  if t0 > mst.time then mst.time else t0

def mcNode2 {P2 Nonce : Type} (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) : AbstractCore.Node :=
  match mtr.base with
  | .local_ _ ctx _ =>
    let node0 := AbstractCore.store
      (AbstractCore.adopt node (ctx.newCertificate)
          (mcNow mst mtr node))
      (ctx.fetched)
    let node1 := AbstractCore.release node0 (ctx.executed)
    let d := ctx.decided
    if d.isSome then AbstractCore.unflight node1 d.get!.1
                      d.get!.2 else node1
  | .global _ => node

noncomputable def mcNode3 {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) : AbstractCore.Node :=
  match mtr.base with
  | .local_ _ ctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto mtr.base
    let now := mcNow mst mtr node
    let node2 := mcNode2 mst mtr node
    let node2a := AbstractCore.admit_ mst.extra.params node2 mst.extra.params.issuers
      ctx.expected ctx.wellformed (AbstractCore.offered pcall ctx evt) now
    match l with
    | .interrupt => node2a
    | _ =>
      AbstractCore.count pcall mst.extra.priv mst.extra.params
        mst.nodes.length
        (AbstractCore.keepAnswer pcall (AbstractCore.learn pcall node2a
            mtr evt now)
          mst.nodes.length mtr evt)
        evt
  | .global _ => node

noncomputable def mcNode4 {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) : AbstractCore.Node :=
  match mtr.base with
  | .local_ _ ctx _ =>
    AbstractCore.track
      (AbstractCore.mark (mcNode3 pcall crypto mst mtr node)
          (ctx.proposed))
      (ctx.entered) (ctx.voting)
  | .global _ => node

noncomputable def mcNode5 {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) : AbstractCore.Node :=
  match mtr.base with
  | .local_ _ ctx _ =>
    let node4 := mcNode4 pcall crypto mst mtr node
    let params := mst.extra.params
    let ledger := (ExecutionLedger.step ctx.wellformed mst.extra.params.issuers
      params.period node.ledger (ctx.record) (ctx.run)).1
    { AbstractCore.raise node4 (ctx.certified) with ledger := ledger }
  | .global _ => node

def MCStabilizes {P2 : Type} (mpcall : AbstractCore.PrivateCall P2)
    (mpriv : P2) (low : SeqNum) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message)) : Prop :=
  stable.isSome = true ∧ stable.get!.1 > low ∧
  mpcall.ckcheck mpriv stable.get!.1 stable.get!.2.1 = some stable.get!.2.2

noncomputable def ledgerAfter {P2 : Type}
    (mpcall : AbstractCore.PrivateCall P2)
    (mpriv : P2) (l : ExecutionLedger.Ledger) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message)) :
    ExecutionLedger.Ledger :=
  if MCStabilizes mpcall mpriv l.low stable then
    ExecutionLedger.install l stable.get!.1
        (CheckpointCodec.decodeState stable.get!.2.2).cnts
  else l

noncomputable def mcAnswered {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) : Dafny.Map NodeID (SeqNum × Time) :=
  match mtr.base with
  | .local_ dest _ _ =>
    AbstractCore.answered pcall mst.extra.priv mst.extra.params
      mst.nodes.length node dest
      (EnumeratedNetwork.transitionEvent crypto mtr.base) (mcNow mst mtr node)
  | .global _ => node.answered

end CoreStep
