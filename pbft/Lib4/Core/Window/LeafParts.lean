import Lib4.LogManager.Spec
import Lib4.CoreReq.Spec

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LeafStep

section LM

variable {P2 Nonce : Type}

def lmNow (st : AbstractLogManager.State P2)
    (tr : AbstractLogManager.Transition P2 Nonce)
    (node : AbstractLogManager.Node) : Time :=
  match tr.base with
  | .local_ dest _ _ => AbstractLogManager.stepNow st dest node.time
  | .global _ => 0

def lmNode2 (tr : AbstractLogManager.Transition P2 Nonce)
    (node : AbstractLogManager.Node) : AbstractLogManager.Node :=
  match tr.base with
  | .local_ _ ctx _ => AbstractLogManager.store node (ctx.fetched)
  | .global _ => node

def lmNode3 (pcall : AbstractLogManager.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (st : AbstractLogManager.State P2)
    (tr : AbstractLogManager.Transition P2 Nonce)
    (node : AbstractLogManager.Node) : AbstractLogManager.Node :=
  match tr.base with
  | .local_ _ _ l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    match l with
    | .interrupt => lmNode2 tr node
    | _ =>
      AbstractLogManager.count pcall st.extra.priv st.extra.params
        st.nodes.length
        (AbstractLogManager.keepAnswer pcall (lmNode2 tr node)
          st.nodes.length tr evt) evt
  | .global _ => node

def lmNode5 (pcall : AbstractLogManager.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (st : AbstractLogManager.State P2)
    (tr : AbstractLogManager.Transition P2 Nonce)
    (node : AbstractLogManager.Node) : AbstractLogManager.Node :=
  match tr.base with
  | .local_ _ ctx _ =>
    { lmNode3 pcall crypto st tr node with
      ledger := (ExecutionLedger.step ctx.wellformed st.extra.params.issuers
        st.extra.params.period node.ledger (ctx.record) (ctx.run)).1 }
  | .global _ => node

noncomputable def lmAnswered (pcall : AbstractLogManager.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (st : AbstractLogManager.State P2)
    (tr : AbstractLogManager.Transition P2 Nonce)
    (node : AbstractLogManager.Node) : Dafny.Map NodeID (SeqNum × Time) :=
  match tr.base with
  | .local_ dest _ _ =>
    AbstractLogManager.answered pcall st.extra.priv st.extra.params
      st.nodes.length node dest
      (EnumeratedNetwork.transitionEvent crypto tr.base) (lmNow st tr node)
  | .global _ => node.answered

theorem lm_step (pcall : AbstractLogManager.PrivateCall P2)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes AbstractLogManager.Message)
    (st : AbstractLogManager.State P2)
    (tr : AbstractLogManager.Transition P2 Nonce)
    (node : AbstractLogManager.Node)
    (h1 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    match tr.base with
    | .local_ _ ctx _ =>
      AbstractLogManager.nextNodeLocal pcall crypto codec st tr node =
        { AbstractLogManager.stabilize pcall st.extra.priv
            (AbstractLogManager.snapshot st.extra.params
              st.extra.params.issuers node.ledger
              (lmNode5 pcall crypto st tr node) tr)
            (ctx.stable) with
          answered := lmAnswered pcall crypto st tr node,
          awake := true }
    | .global _ => True := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  rcases l with _ | ⟨t⟩ | ⟨c, s, m, p⟩
  · rfl
  · exact (h1 trivial).elim
  · rfl

theorem lm_timeout (pcall : AbstractLogManager.PrivateCall P2)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes AbstractLogManager.Message)
    (st : AbstractLogManager.State P2) (dest : NodeID)
    (ctx : LogManagerAPI.Context) (t : Time)
    (abs : AbstractLogManager.ExtraTransition P2)
    (node : AbstractLogManager.Node) :
    ∃ a b, AbstractLogManager.nextNodeLocal pcall crypto codec st
      ⟨.local_ dest ctx (.timeout t), abs⟩ node = { node with time := a, sent := b } := by
  simp only [AbstractLogManager.nextNodeLocal]
  split
  · exact ⟨node.time, node.sent, rfl⟩
  · exact ⟨_, _, rfl⟩

end LM

section CR

variable {Nonce : Type}

def crNow (st : AbstractCoreReq.State) (tr : AbstractCoreReq.Transition Nonce)
    (node : AbstractCoreReq.Node) : Time :=
  match tr.base with
  | .local_ dest _ _ => AbstractCoreReq.stepNow st dest node
  | .global _ => 0

def crNode2 (st : AbstractCoreReq.State) (tr : AbstractCoreReq.Transition Nonce)
    (node : AbstractCoreReq.Node) : AbstractCoreReq.Node :=
  match tr.base with
  | .local_ _ ctx _ =>
    let node1 := AbstractCoreReq.release
      (AbstractCoreReq.adopt node (ctx.newCertificate) (crNow st tr node))
      (ctx.executed)
    match ctx.decided with
    | some dv => AbstractCoreReq.unflight node1 dv.1 dv.2
    | none => node1
  | .global _ => node

noncomputable def crNode3 (pcall : AbstractCoreReq.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractCoreReq.State)
    (tr : AbstractCoreReq.Transition Nonce)
    (node : AbstractCoreReq.Node) : AbstractCoreReq.Node :=
  match tr.base with
  | .local_ _ ctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let now := crNow st tr node
    let node2a := AbstractCoreReq.admit_ st.extra.params (crNode2 st tr node)
      st.extra.params.issuers ctx.expected ctx.wellformed
      (AbstractCoreReq.offered pcall ctx evt) now
    match l with
    | .interrupt => node2a
    | _ => AbstractCoreReq.learn pcall node2a tr evt now
  | .global _ => node

noncomputable def crNode4 (pcall : AbstractCoreReq.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractCoreReq.State)
    (tr : AbstractCoreReq.Transition Nonce)
    (node : AbstractCoreReq.Node) : AbstractCoreReq.Node :=
  match tr.base with
  | .local_ _ ctx _ =>
    AbstractCoreReq.track
      (AbstractCoreReq.mark (crNode3 pcall crypto st tr node) (ctx.proposed))
      (ctx.entered) (ctx.voting)
  | .global _ => node

theorem cr_step (pcall : AbstractCoreReq.PrivateCall)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes AbstractCoreReq.Message)
    (st : AbstractCoreReq.State) (tr : AbstractCoreReq.Transition Nonce)
    (node : AbstractCoreReq.Node)
    (h1 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    match tr.base with
    | .local_ _ ctx _ =>
      AbstractCoreReq.nextNodeLocal pcall crypto codec st tr node =
        { AbstractCoreReq.install (AbstractCoreReq.raise (crNode4 pcall crypto st tr node)
            (ctx.certified)) (ctx.installed ()) with awake := true }
    | .global _ => True := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  rcases l with _ | ⟨t⟩ | ⟨c, s, m, p⟩
  · simp only [AbstractCoreReq.nextNodeLocal, crNode4, crNode3, crNode2, crNow]
    cases ctx.decided <;> rfl
  · exact (h1 trivial).elim
  · simp only [AbstractCoreReq.nextNodeLocal, crNode4, crNode3, crNode2, crNow]
    cases ctx.decided <;> rfl

end CR

end LeafStep
