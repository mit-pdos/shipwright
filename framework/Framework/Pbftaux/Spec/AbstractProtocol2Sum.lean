import Framework.Linkaux.Spec2

open Runtime (NodeID Event)
open Classical

namespace AbstractProtocol2Sum

def Equivalence {Q1 Q2 : Type} (eqv1 : Q1 → Q1 → Prop) (eqv2 : Q2 → Q2 → Prop)
    (eqv : JoinProgram2Sum.X2 Q1 Q2) (eqv' : JoinProgram2Sum.X2 Q1 Q2) : Prop :=
  eqv1 eqv.first eqv'.first ∧ eqv2 eqv.second eqv'.second

def nodes1 {N1 N2 : Type} (nodes : List (Option (JoinProgram2Sum.X2 N1 N2))) :
    List (Option N1) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    match nodes[i] with
    | some n => some n.first
    | none => none)

theorem nodes1_spec {N1 N2 : Type}
    (nodes : List (Option (JoinProgram2Sum.X2 N1 N2))) :
    nodes.length = (nodes1 nodes).length := by
  simp [nodes1]

@[simp] theorem nodes1_length {N1 N2 : Type}
    (nodes : List (Option (JoinProgram2Sum.X2 N1 N2))) :
    (nodes1 nodes).length = nodes.length := by
  simp [nodes1]

theorem nodes1_getElem! {N1 N2 : Type}
    (nodes : List (Option (JoinProgram2Sum.X2 N1 N2)))
    (i : Nat) : (nodes1 nodes)[i]! = (nodes[i]!).map (·.first) := by
  by_cases h : i < nodes.length
  · rw [getElem!_pos (nodes1 nodes) i (by simpa [nodes1] using h),
        getElem!_pos nodes i h]
    simp only [nodes1, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [getElem!_neg (nodes1 nodes) i (by simpa [nodes1] using h),
        getElem!_neg nodes i h]
    rfl

def nodes2 {N1 N2 : Type} (nodes : List (Option (JoinProgram2Sum.X2 N1 N2))) :
    List (Option N2) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    match nodes[i] with
    | some n => some n.second
    | none => none)

theorem nodes2_spec {N1 N2 : Type}
    (nodes : List (Option (JoinProgram2Sum.X2 N1 N2))) :
    nodes.length = (nodes2 nodes).length := by
  simp [nodes2]

@[simp] theorem nodes2_length {N1 N2 : Type}
    (nodes : List (Option (JoinProgram2Sum.X2 N1 N2))) :
    (nodes2 nodes).length = nodes.length := by
  simp [nodes2]

theorem nodes2_getElem! {N1 N2 : Type}
    (nodes : List (Option (JoinProgram2Sum.X2 N1 N2)))
    (i : Nat) : (nodes2 nodes)[i]! = (nodes[i]!).map (·.second) := by
  by_cases h : i < nodes.length
  · rw [getElem!_pos (nodes2 nodes) i (by simpa [nodes2] using h),
        getElem!_pos nodes i h]
    simp only [nodes2, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [getElem!_neg (nodes2 nodes) i (by simpa [nodes2] using h),
        getElem!_neg nodes i h]
    rfl

theorem nodes1_set {N1 N2 : Type}
    (nodes : List (Option (JoinProgram2Sum.X2 N1 N2))) (i : Nat)
    (x : JoinProgram2Sum.X2 N1 N2) :
    nodes1 (nodes.set i (some x)) = (nodes1 nodes).set i (some x.first) := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    have e1 := nodes1_getElem! (nodes.set i (some x)) j
    have e2 := nodes1_getElem! nodes j
    have hj : j < nodes.length := by simpa using h1
    rw [getElem!_pos _ j h1, getElem!_pos _ j (by simpa using hj)] at e1
    rw [getElem!_pos _ j (by simpa using hj), getElem!_pos _ j hj] at e2
    rw [e1, List.getElem_set, List.getElem_set]
    split
    · simp
    · rw [e2]

theorem nodes2_set {N1 N2 : Type}
    (nodes : List (Option (JoinProgram2Sum.X2 N1 N2))) (i : Nat)
    (x : JoinProgram2Sum.X2 N1 N2) :
    nodes2 (nodes.set i (some x)) = (nodes2 nodes).set i (some x.second) := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    have e1 := nodes2_getElem! (nodes.set i (some x)) j
    have e2 := nodes2_getElem! nodes j
    have hj : j < nodes.length := by simpa using h1
    rw [getElem!_pos _ j h1, getElem!_pos _ j (by simpa using hj)] at e1
    rw [getElem!_pos _ j (by simpa using hj), getElem!_pos _ j hj] at e2
    rw [e1, List.getElem_set, List.getElem_set]
    split
    · simp
    · rw [e2]

def state1 {S1 S2 N1 N2 : Type}
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2)
        (JoinProgram2Sum.X2 N1 N2)) : ProofBuilder.AbstractState S1 N1 :=
  { stable := st.stable,
    delay := st.delay,
    time := st.time,
    extra := st.extra.first,
    nodes := nodes1 st.nodes }

def state2 {S1 S2 N1 N2 : Type}
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2)
        (JoinProgram2Sum.X2 N1 N2)) : ProofBuilder.AbstractState S2 N2 :=
  { stable := st.stable,
    delay := st.delay,
    time := st.time,
    extra := st.extra.second,
    nodes := nodes2 st.nodes }

def And {S1 S2 N1 N2 : Type} (pred1 : ProofBuilder.AbstractState S1 N1 → Prop)
    (pred2 : ProofBuilder.AbstractState S2 N2 → Prop)
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2)
        (JoinProgram2Sum.X2 N1 N2)) : Prop :=
  pred1 (state1 st) ∧ pred2 (state2 st)

def encode1 {M1 M2 : Type}
    (enc : Codec.Encoder (JoinProgram2Sum.U2 M1 M2) Codec.BytesT) :
    Codec.Encoder M1 Codec.BytesT :=
  SumCodec2.encode1 enc

def encode2 {M1 M2 : Type}
    (enc : Codec.Encoder (JoinProgram2Sum.U2 M1 M2) Codec.BytesT) :
    Codec.Encoder M2 Codec.BytesT :=
  SumCodec2.encode2 enc

def decode1 {M1 M2 : Type}
    (dec : Codec.Decoder (JoinProgram2Sum.U2 M1 M2) Codec.BytesT) :
    Codec.Decoder M1 Codec.BytesT :=
  SumCodec2.decode1 dec

def decode2 {M1 M2 : Type}
    (dec : Codec.Decoder (JoinProgram2Sum.U2 M1 M2) Codec.BytesT) :
    Codec.Decoder M2 Codec.BytesT :=
  SumCodec2.decode2 dec

def codec1 {M1 M2 : Type} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) :
    Codec.Bytes M1 :=
  { enc := encode1 codec.enc, dec := decode1 codec.dec }

def codec2 {M1 M2 : Type} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) :
    Codec.Bytes M2 :=
  { enc := encode2 codec.enc, dec := decode2 codec.dec }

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
    (tr : EnumeratedNetwork.Transition C Nonce) : EnumeratedNetwork.Transition C Nonce :=
  match tr with
  | .global g => .global g
  | .local_ dest ctx l =>
    if dest < st.nodes.length ∧ st.nodes[dest]!.isSome then
      .local_ dest ctx l
    else
      .local_ dest ctx0 l

def lockstep1 {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (tr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 C1 C2) NN) :
    EnumeratedNetwork.Transition C1 NN :=
  match tr with
  | .global g => .global g
  | .local_ dest ctx l =>
    let ctx1 := ctx.first
    match l with
    | .interrupt => .local_ dest ctx1 .interrupt
    | .timeout time => .local_ dest ctx1 (.timeout time)
    | .message created src msg presigs =>
      match codec.dec msg with
      | some (.first _) => .local_ dest ctx1 (.message created src msg presigs)
      | _ => .local_ dest ctx1 .interrupt

def lockstep2 {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (tr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 C1 C2) NN) :
    EnumeratedNetwork.Transition C2 NN :=
  match tr with
  | .global g => .global g
  | .local_ dest ctx l =>
    let ctx2 := ctx.second
    match l with
    | .interrupt => .local_ dest ctx2 .interrupt
    | .timeout time => .local_ dest ctx2 (.timeout time)
    | .message created src msg presigs =>
      match codec.dec msg with
      | some (.second _) => .local_ dest ctx2 (.message created src msg presigs)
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

    Tickp := And vx1.Tickp vx2.Tickp,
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
    (crypto : EnumeratedNetwork.Cryptosystem NN)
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

end AbstractProtocol2Sum
