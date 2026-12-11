import Framework.Linkaux.Spec2
import Framework.Pbftaux.Spec.AbstractProtocol2Sum
import Async.Pbftaux.Spec.JoinNetwork2

open Runtime (NodeID)
open Async.Runtime (Event)
open Classical

namespace Async.AbstractProtocol2Sum

export _root_.AbstractProtocol2Sum (Equivalence codec1 codec2 decode1 decode2
  encode1 encode2 nodes1 nodes1_getElem! nodes1_length nodes1_set nodes1_spec
  nodes2 nodes2_getElem! nodes2_length nodes2_set nodes2_spec)

def state1 {S1 S2 N1 N2 : Type}
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2)
        (JoinProgram2Sum.X2 N1 N2)) : ProofBuilder.AbstractState S1 N1 :=
  { extra := st.extra.first,
    nodes := nodes1 st.nodes }

def state2 {S1 S2 N1 N2 : Type}
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2)
        (JoinProgram2Sum.X2 N1 N2)) : ProofBuilder.AbstractState S2 N2 :=
  { extra := st.extra.second,
    nodes := nodes2 st.nodes }

def And {S1 S2 N1 N2 : Type} (pred1 : ProofBuilder.AbstractState S1 N1 → Prop)
    (pred2 : ProofBuilder.AbstractState S2 N2 → Prop)
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2)
        (JoinProgram2Sum.X2 N1 N2)) : Prop :=
  pred1 (state1 st) ∧ pred2 (state2 st)

def QueryOk {S1 S2 N1 N2 Q1 Q2 : Type}
    (qyp1 : ProofBuilder.AbstractState S1 N1 → NodeID → Event → Q1 → Prop)
    (qyp2 : ProofBuilder.AbstractState S2 N2 → NodeID → Event → Q2 → Prop)
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2)
        (JoinProgram2Sum.X2 N1 N2)) (id : NodeID) (evt : Event)
    (qy : JoinProgram2Sum.X2 Q1 Q2) : Prop :=
  qyp1 (state1 st) id evt qy.first ∧
  qyp2 (state2 st) id evt qy.second

def wrapTransition {Nonce C S N : Type} (ctx0 : C)
    (st : ProofBuilder.AbstractState S N)
    (tr : Network.Transition C Nonce) : Network.Transition C Nonce :=
  match tr with
  | .global g => .global g
  | .local_ dest ctx l =>
    if dest < st.nodes.length ∧ st.nodes[dest]!.isSome then
      .local_ dest ctx l
    else
      .local_ dest ctx0 l

def lockstep1 {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (tr : Network.Transition (JoinProgram2Sum.X2 C1 C2) NN) :
    Network.Transition C1 NN :=
  match tr with
  | .global g => .global g
  | .local_ dest ctx l =>
    let ctx1 := ctx.first
    match l with
    | .interrupt => .local_ dest ctx1 .interrupt
    | .message src msg presigs =>
      match codec.dec msg with
      | some (.first _) => .local_ dest ctx1 (.message src msg presigs)
      | _ => .local_ dest ctx1 .interrupt

def lockstep2 {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (tr : Network.Transition (JoinProgram2Sum.X2 C1 C2) NN) :
    Network.Transition C2 NN :=
  match tr with
  | .global g => .global g
  | .local_ dest ctx l =>
    let ctx2 := ctx.second
    match l with
    | .interrupt => .local_ dest ctx2 .interrupt
    | .message src msg presigs =>
      match codec.dec msg with
      | some (.second _) => .local_ dest ctx2 (.message src msg presigs)
      | _ => .local_ dest ctx2 .interrupt

def transition1 {Nonce M1 M2 C1 C2 S1 S2 N1 N2 T1 T2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctx0 : JoinProgram2Sum.X2 C1 C2)
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2)
        (JoinProgram2Sum.X2 N1 N2))
    (tr : AbstractNetwork.Transition (JoinProgram2Sum.X2 C1 C2) Nonce
        (JoinProgram2Sum.X2 T1 T2)) : AbstractNetwork.Transition C1 Nonce T1 :=
  let atr := wrapTransition ctx0 st tr.base
  let rtr : AbstractNetwork.Transition (JoinProgram2Sum.X2 C1 C2) Nonce
    (JoinProgram2Sum.X2 T1 T2) := { base := atr, abs := tr.abs }
  { base := lockstep1 codec rtr.base, abs := tr.abs.first }

def transition2 {Nonce M1 M2 C1 C2 S1 S2 N1 N2 T1 T2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctx0 : JoinProgram2Sum.X2 C1 C2)
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2)
        (JoinProgram2Sum.X2 N1 N2))
    (tr : AbstractNetwork.Transition (JoinProgram2Sum.X2 C1 C2) Nonce
        (JoinProgram2Sum.X2 T1 T2)) : AbstractNetwork.Transition C2 Nonce T2 :=
  let atr := wrapTransition ctx0 st tr.base
  let rtr : AbstractNetwork.Transition (JoinProgram2Sum.X2 C1 C2) Nonce
    (JoinProgram2Sum.X2 T1 T2) := { base := atr, abs := tr.abs }
  { base := lockstep2 codec rtr.base, abs := tr.abs.second }

def extra {Nonce M1 M2 C1 C2 S1 S2 N1 N2 T1 T2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctx0 : JoinProgram2Sum.X2 C1 C2)
    (extra1' : ProofBuilder.AbstractState S1 N1 →
      AbstractNetwork.Transition C1 Nonce T1 → S1)
    (extra2' : ProofBuilder.AbstractState S2 N2 →
      AbstractNetwork.Transition C2 Nonce T2 → S2)
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2)
        (JoinProgram2Sum.X2 N1 N2))
    (tr : AbstractNetwork.Transition (JoinProgram2Sum.X2 C1 C2) Nonce
        (JoinProgram2Sum.X2 T1 T2)) : JoinProgram2Sum.X2 S1 S2 :=
  let st1 := extra1' (state1 st) (transition1 codec ctx0 st tr)
  let st2 := extra2' (state2 st) (transition2 codec ctx0 st tr)
  { first := st1, second := st2 }

def node {Nonce M1 M2 C1 C2 S1 S2 N1 N2 T1 T2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctx0 : JoinProgram2Sum.X2 C1 C2)
    (node1' : ProofBuilder.AbstractState S1 N1 →
      AbstractNetwork.Transition C1 Nonce T1 → NodeID → N1 → N1)
    (node2' : ProofBuilder.AbstractState S2 N2 →
      AbstractNetwork.Transition C2 Nonce T2 → NodeID → N2 → N2)
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2)
    (JoinProgram2Sum.X2 N1 N2))
    (tr : AbstractNetwork.Transition (JoinProgram2Sum.X2 C1 C2) Nonce
        (JoinProgram2Sum.X2 T1 T2))
    (id : NodeID) (node : JoinProgram2Sum.X2 N1 N2) :
    JoinProgram2Sum.X2 N1 N2 :=
  let st1 := node1' (state1 st) (transition1 codec ctx0 st tr) id node.first
  let st2 := node2' (state2 st) (transition2 codec ctx0 st tr) id node.second
  { first := st1, second := st2 }

def Fair {Nonce M1 M2 C1 C2 S1 S2 N1 N2 T1 T2 F1 F2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctx0 : JoinProgram2Sum.X2 C1 C2) (fair1 : F1 →
      ProofBuilder.AbstractState S1 N1 →
        AbstractNetwork.Transition C1 Nonce T1 → Prop)
    (fair2 : F2 → ProofBuilder.AbstractState S2 N2 →
        AbstractNetwork.Transition C2 Nonce T2 → Prop)
    (task : JoinProgram2Sum.U2 F1 F2)
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2)
        (JoinProgram2Sum.X2 N1 N2))
    (tr : AbstractNetwork.Transition (JoinProgram2Sum.X2 C1 C2) Nonce
        (JoinProgram2Sum.X2 T1 T2)) : Prop :=
  match task with
  | .first v => fair1 v (state1 st) (transition1 codec ctx0 st tr)
  | .second c => fair2 c (state2 st) (transition2 codec ctx0 st tr)

abbrev sig {PP1 PC1 M1 PP2 PC2 M2 : Type} (S1 : ProofBuilder.Sig PP1 PC1 M1)
    (S2 : ProofBuilder.Sig PP2 PC2 M2) :
    ProofBuilder.Sig (PP1 × PP2) (JoinProgram2Sum.X2 PC1 PC2)
      (JoinProgram2Sum.U2 M1 M2) where
  ExtraState := JoinProgram2Sum.X2 S1.ExtraState S2.ExtraState
  ExtraTransition := JoinProgram2Sum.X2 S1.ExtraTransition S2.ExtraTransition
  Node := JoinProgram2Sum.X2 S1.Node S2.Node
  Context := JoinProgram2Sum.X2 S1.Context S2.Context
  Query := JoinProgram2Sum.X2 S1.Query S2.Query
  Task := JoinProgram2Sum.U2 S1.Task S2.Task

def spec {PP1 M1 PC1 PP2 M2 PC2 NN : Type} {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} (vx1 : ProofBuilder.Vertex S1 NN)
    (vx2 : ProofBuilder.Vertex S2 NN) : ProofBuilder.Vertex (sig S1 S2) NN :=
  let ctx0 : JoinProgram2Sum.X2 S1.Context S2.Context :=
      { first := vx1.ctx0, second := vx2.ctx0 }

  { ctx0 := ctx0,
    Eqvctx := Equivalence vx1.Eqvctx vx2.Eqvctx,
    Eqvqy := Equivalence vx1.Eqvqy vx2.Eqvqy,

    Init := fun (pcall : JoinProgram2Sum.X2 PC1 PC2)
        (params : List (Option (PP1 × PP2))) => And
      (ProofBuilder.PublicInit (JoinNetwork2.computeParams0 params)
        (vx1.Init pcall.first (JoinNetwork2.computeParams0 params)))
      (ProofBuilder.PublicInit (JoinNetwork2.computeParams1 params)
        (vx2.Init pcall.second (JoinNetwork2.computeParams1 params))),

    Qyp := fun crypto codec pcall =>
      QueryOk (vx1.Qyp crypto (codec1 codec) pcall.first)
        (vx2.Qyp crypto (codec2 codec) pcall.second),

    extra' := fun crypto codec pcall =>
      extra codec ctx0 (vx1.extra' crypto (codec1 codec) pcall.first)
        (vx2.extra' crypto (codec2 codec) pcall.second),
    node' := fun crypto codec pcall =>
      node codec ctx0 (vx1.node' crypto (codec1 codec) pcall.first)
        (vx2.node' crypto (codec2 codec) pcall.second),

    Fair := fun crypto codec pcall =>
      Fair codec ctx0 (vx1.Fair crypto (codec1 codec) pcall.first)
        (vx2.Fair crypto (codec2 codec) pcall.second) }

def ContextStepAt {PP1 M1 PC1 PP2 M2 PC2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    (vx1 : ProofBuilder.Vertex S1 NN) (vx2 : ProofBuilder.Vertex S2 NN)
    (cs1 : S1.ContextStep NN) (cs2 : S2.ContextStep NN) :
    (sig S1 S2).ContextStepP NN :=
  let ctx0 : JoinProgram2Sum.X2 S1.Context S2.Context :=
      { first := vx1.ctx0, second := vx2.ctx0 }
  fun crypto codec pcall st tr =>
    ProofBuilder.ContextStepAt cs1 crypto (codec1 codec) pcall.first (state1 st)
      (transition1 codec ctx0 st tr) ∧
    ProofBuilder.ContextStepAt cs2 crypto (codec2 codec) pcall.second
      (state2 st) (transition2 codec ctx0 st tr)

def contextStep {PP1 M1 PC1 PP2 M2 PC2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    (vx1 : ProofBuilder.Vertex S1 NN) (vx2 : ProofBuilder.Vertex S2 NN)
    (cs1 : S1.ContextStep NN) (cs2 : S2.ContextStep NN) :
    (sig S1 S2).ContextStep NN :=
  match cs1, cs2 with
  | none, none => none
  | _, _ => some (ContextStepAt vx1 vx2 cs1 cs2)

theorem contextStep_parts {PP1 M1 PC1 PP2 M2 PC2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    (vx1 : ProofBuilder.Vertex S1 NN) (vx2 : ProofBuilder.Vertex S2 NN)
    (cs1 : S1.ContextStep NN) (cs2 : S2.ContextStep NN)
    (crypto : Network.Cryptosystem NN)
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (pcall : JoinProgram2Sum.X2 PC1 PC2) (st : (sig S1 S2).State)
    (tr : (sig S1 S2).Transition NN)
    (h : ProofBuilder.ContextStepAt (contextStep vx1 vx2 cs1 cs2) crypto codec
      pcall st tr) :
    let ctx0 : JoinProgram2Sum.X2 S1.Context S2.Context :=
      { first := vx1.ctx0, second := vx2.ctx0 }
    ProofBuilder.ContextStepAt cs1 crypto (codec1 codec) pcall.first (state1 st)
      (transition1 codec ctx0 st tr) ∧
    ProofBuilder.ContextStepAt cs2 crypto (codec2 codec) pcall.second
      (state2 st) (transition2 codec ctx0 st tr) := by
  intro ctx0
  cases cs1 <;> cases cs2 <;> first
    | exact ⟨trivial, trivial⟩
    | exact h

end Async.AbstractProtocol2Sum
