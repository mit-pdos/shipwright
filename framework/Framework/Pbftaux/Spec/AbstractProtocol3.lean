import Framework.Pbftaux.Spec.JoinNetwork2
import Framework.Std.Program.JoinProgram3

open Runtime (NodeID Event)

namespace AbstractProtocol3

def Equivalence {Q1 Q2 Q3 : Type} (eqv1 : Q1 → Q1 → Prop)
    (eqv2 : Q2 → Q2 → Prop) (eqv3 : Q3 → Q3 → Prop)
    (eqv : JoinProgram3.X3 Q1 Q2 Q3) (eqv' : JoinProgram3.X3 Q1 Q2 Q3) : Prop :=
  eqv1 eqv.pp eqv'.pp ∧ eqv2 eqv.p eqv'.p ∧ eqv3 eqv.c eqv'.c

def nodes1 {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3))) : List (Option N1) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    match nodes[i] with
    | some n => some n.pp
    | none => none)

theorem nodes1_spec {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3))) :
    nodes.length = (nodes1 nodes).length := by
  simp [nodes1]

def nodes2 {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3))) : List (Option N2) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    match nodes[i] with
    | some n => some n.p
    | none => none)

theorem nodes2_spec {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3))) :
    nodes.length = (nodes2 nodes).length := by
  simp [nodes2]

def nodes3 {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3))) : List (Option N3) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    match nodes[i] with
    | some n => some n.c
    | none => none)

theorem nodes3_spec {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3))) :
    nodes.length = (nodes3 nodes).length := by
  simp [nodes3]

def state1 {S1 S2 S3 N1 N2 N3 : Type}
    (st : ProofBuilder.AbstractState (JoinProgram3.X3 S1 S2 S3)
        (JoinProgram3.X3 N1 N2 N3)) : ProofBuilder.AbstractState S1 N1 :=
  { stable := st.stable,
    delay := st.delay,
    time := st.time,
    extra := st.extra.pp,
    nodes := nodes1 st.nodes }

def state2 {S1 S2 S3 N1 N2 N3 : Type}
    (st : ProofBuilder.AbstractState (JoinProgram3.X3 S1 S2 S3)
        (JoinProgram3.X3 N1 N2 N3)) : ProofBuilder.AbstractState S2 N2 :=
  { stable := st.stable,
    delay := st.delay,
    time := st.time,
    extra := st.extra.p,
    nodes := nodes2 st.nodes }

def state3 {S1 S2 S3 N1 N2 N3 : Type}
    (st : ProofBuilder.AbstractState (JoinProgram3.X3 S1 S2 S3)
        (JoinProgram3.X3 N1 N2 N3)) : ProofBuilder.AbstractState S3 N3 :=
  { stable := st.stable,
    delay := st.delay,
    time := st.time,
    extra := st.extra.c,
    nodes := nodes3 st.nodes }

def And_ {S1 S2 S3 N1 N2 N3 : Type}
    (pred1 : ProofBuilder.AbstractState S1 N1 → Prop)
    (pred2 : ProofBuilder.AbstractState S2 N2 → Prop)
    (pred3 : ProofBuilder.AbstractState S3 N3 → Prop)
    (st : ProofBuilder.AbstractState (JoinProgram3.X3 S1 S2 S3)
        (JoinProgram3.X3 N1 N2 N3)) : Prop :=
  pred1 (state1 st) ∧ pred2 (state2 st) ∧ pred3 (state3 st)

def encode1 {M1 M2 M3 : Type}
    (enc : Codec.Encoder (JoinProgram3.U3 M1 M2 M3) Codec.BytesT) :
    Codec.Encoder M1 Codec.BytesT :=
  fun (msg : M1) => enc (.preprepare msg)

def encode2 {M1 M2 M3 : Type}
    (enc : Codec.Encoder (JoinProgram3.U3 M1 M2 M3) Codec.BytesT) :
    Codec.Encoder M2 Codec.BytesT :=
  fun (msg : M2) => enc (.prepare msg)

def encode3 {M1 M2 M3 : Type}
    (enc : Codec.Encoder (JoinProgram3.U3 M1 M2 M3) Codec.BytesT) :
    Codec.Encoder M3 Codec.BytesT :=
  fun (msg : M3) => enc (.commit msg)

def decode1 {M1 M2 M3 : Type}
    (dec : Codec.Decoder (JoinProgram3.U3 M1 M2 M3) Codec.BytesT) :
    Codec.Decoder M1 Codec.BytesT :=
  fun (data : Codec.BytesT) =>
    let msg := dec data
    match msg with
    | some (.preprepare pp) => some pp
    | _ => none

def decode2 {M1 M2 M3 : Type}
    (dec : Codec.Decoder (JoinProgram3.U3 M1 M2 M3) Codec.BytesT) :
    Codec.Decoder M2 Codec.BytesT :=
  fun (data : Codec.BytesT) =>
    let msg := dec data
    match msg with
    | some (.prepare p) => some p
    | _ => none

def decode3 {M1 M2 M3 : Type}
    (dec : Codec.Decoder (JoinProgram3.U3 M1 M2 M3) Codec.BytesT) :
    Codec.Decoder M3 Codec.BytesT :=
  fun (data : Codec.BytesT) =>
    let msg := dec data
    match msg with
    | some (.commit c) => some c
    | _ => none

def codec1 {M1 M2 M3 : Type} (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) :
    Codec.Bytes M1 :=
  ⟨encode1 codec.enc, decode1 codec.dec⟩

def codec2 {M1 M2 M3 : Type} (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) :
    Codec.Bytes M2 :=
  ⟨encode2 codec.enc, decode2 codec.dec⟩

def codec3 {M1 M2 M3 : Type} (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) :
    Codec.Bytes M3 :=
  ⟨encode3 codec.enc, decode3 codec.dec⟩

def QueryOk {S1 S2 S3 N1 N2 N3 Q1 Q2 Q3 : Type}
    (qyp1 : ProofBuilder.AbstractState S1 N1 → NodeID → Event → Q1 → Prop)
    (qyp2 : ProofBuilder.AbstractState S2 N2 → NodeID → Event → Q2 → Prop)
    (qyp3 : ProofBuilder.AbstractState S3 N3 → NodeID → Event → Q3 → Prop)
    (st : ProofBuilder.AbstractState (JoinProgram3.X3 S1 S2 S3)
        (JoinProgram3.X3 N1 N2 N3)) (id : NodeID) (evt : Event)
    (qy : JoinProgram3.X3 Q1 Q2 Q3) : Prop :=
  qyp1 (state1 st) id evt qy.pp ∧
  qyp2 (state2 st) id evt qy.p ∧
  qyp3 (state3 st) id evt qy.c

def wrapTransition {Nonce C S N : Type} (ctx0 : C)
    (st : ProofBuilder.AbstractState S N)
    (tr : EnumeratedNetwork.Transition C Nonce) : EnumeratedNetwork.Transition C Nonce :=
  match tr with
  | .global g => .global g
  | .local_ dest trctx l =>
    if dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true then
      let _ctx := trctx
      .local_ dest trctx l
    else
      .local_ dest ctx0 l

def lockstep1 {NN M1 M2 M3 C1 C2 C3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (tr : EnumeratedNetwork.Transition (JoinProgram3.X3 C1 C2 C3) NN) :
    EnumeratedNetwork.Transition C1 NN :=
  match tr with
  | .global g => .global g
  | .local_ dest ctx l =>
    let ctx1 := ctx.pp
    match l with
    | .interrupt => .local_ dest ctx1 .interrupt
    | .timeout time => .local_ dest ctx1 (.timeout time)
    | .message created src msg presigs =>
      if (match codec.dec
          msg with | some (.preprepare _) => true | _ => false) then
        .local_ dest ctx1 (.message created src msg presigs)
      else
        .local_ dest ctx1 .interrupt

def lockstep2 {NN M1 M2 M3 C1 C2 C3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (tr : EnumeratedNetwork.Transition (JoinProgram3.X3 C1 C2 C3) NN) :
    EnumeratedNetwork.Transition C2 NN :=
  match tr with
  | .global g => .global g
  | .local_ dest ctx l =>
    let ctx2 := ctx.p
    match l with
    | .interrupt => .local_ dest ctx2 .interrupt
    | .timeout time => .local_ dest ctx2 (.timeout time)
    | .message created src msg presigs =>
      if (match codec.dec
          msg with | some (.prepare _) => true | _ => false) then
        .local_ dest ctx2 (.message created src msg presigs)
      else
        .local_ dest ctx2 .interrupt

def lockstep3 {NN M1 M2 M3 C1 C2 C3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (tr : EnumeratedNetwork.Transition (JoinProgram3.X3 C1 C2 C3) NN) :
    EnumeratedNetwork.Transition C3 NN :=
  match tr with
  | .global g => .global g
  | .local_ dest ctx l =>
    let ctx3 := ctx.c
    match l with
    | .interrupt => .local_ dest ctx3 .interrupt
    | .timeout time => .local_ dest ctx3 (.timeout time)
    | .message created src msg presigs =>
      if (match codec.dec msg with | some (.commit _) => true | _ => false) then
        .local_ dest ctx3 (.message created src msg presigs)
      else
        .local_ dest ctx3 .interrupt

def transition1 {Nonce M1 M2 M3 C1 C2 C3 S1 S2 S3 N1 N2 N3 T1 T2 T3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : JoinProgram3.X3 C1 C2 C3)
    (st : ProofBuilder.AbstractState (JoinProgram3.X3 S1 S2 S3)
        (JoinProgram3.X3 N1 N2 N3))
    (tr : AbstractNetwork.Transition (JoinProgram3.X3 C1 C2 C3) Nonce
        (JoinProgram3.X3 T1 T2 T3)) : AbstractNetwork.Transition C1 Nonce T1 :=
  let atr := wrapTransition ctx0 st tr.base
  let rtr : AbstractNetwork.Transition (JoinProgram3.X3 C1 C2 C3) Nonce
      (JoinProgram3.X3 T1 T2 T3) := { base := atr, abs := tr.abs }
  ⟨lockstep1 codec rtr.base, tr.abs.pp⟩

def transition2 {Nonce M1 M2 M3 C1 C2 C3 S1 S2 S3 N1 N2 N3 T1 T2 T3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : JoinProgram3.X3 C1 C2 C3)
    (st : ProofBuilder.AbstractState (JoinProgram3.X3 S1 S2 S3)
        (JoinProgram3.X3 N1 N2 N3))
    (tr : AbstractNetwork.Transition (JoinProgram3.X3 C1 C2 C3) Nonce
        (JoinProgram3.X3 T1 T2 T3)) : AbstractNetwork.Transition C2 Nonce T2 :=
  let atr := wrapTransition ctx0 st tr.base
  let rtr : AbstractNetwork.Transition (JoinProgram3.X3 C1 C2 C3) Nonce
      (JoinProgram3.X3 T1 T2 T3) := { base := atr, abs := tr.abs }
  ⟨lockstep2 codec rtr.base, tr.abs.p⟩

def transition3 {Nonce M1 M2 M3 C1 C2 C3 S1 S2 S3 N1 N2 N3 T1 T2 T3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : JoinProgram3.X3 C1 C2 C3)
    (st : ProofBuilder.AbstractState (JoinProgram3.X3 S1 S2 S3)
        (JoinProgram3.X3 N1 N2 N3))
    (tr : AbstractNetwork.Transition (JoinProgram3.X3 C1 C2 C3) Nonce
        (JoinProgram3.X3 T1 T2 T3)) : AbstractNetwork.Transition C3 Nonce T3 :=
  let atr := wrapTransition ctx0 st tr.base
  let rtr : AbstractNetwork.Transition (JoinProgram3.X3 C1 C2 C3) Nonce
      (JoinProgram3.X3 T1 T2 T3) := { base := atr, abs := tr.abs }
  ⟨lockstep3 codec rtr.base, tr.abs.c⟩

def extra {Nonce M1 M2 M3 C1 C2 C3 S1 S2 S3 N1 N2 N3 T1 T2 T3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : JoinProgram3.X3 C1 C2 C3)
    (extra1' : ProofBuilder.AbstractState S1 N1 →
      AbstractNetwork.Transition C1 Nonce T1 → S1)
    (extra2' : ProofBuilder.AbstractState S2 N2 →
      AbstractNetwork.Transition C2 Nonce T2 → S2)
    (extra3' : ProofBuilder.AbstractState S3 N3 →
      AbstractNetwork.Transition C3 Nonce T3 → S3)
    (st : ProofBuilder.AbstractState (JoinProgram3.X3 S1 S2 S3)
        (JoinProgram3.X3 N1 N2 N3))
    (tr : AbstractNetwork.Transition (JoinProgram3.X3 C1 C2 C3) Nonce
        (JoinProgram3.X3 T1 T2 T3)) : JoinProgram3.X3 S1 S2 S3 :=
  let st1 := extra1' (state1 st) (transition1 codec ctx0 st tr)
  let st2 := extra2' (state2 st) (transition2 codec ctx0 st tr)
  let st3 := extra3' (state3 st) (transition3 codec ctx0 st tr)
  ⟨st1, st2, st3⟩

def node {Nonce M1 M2 M3 C1 C2 C3 S1 S2 S3 N1 N2 N3 T1 T2 T3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : JoinProgram3.X3 C1 C2 C3)
    (node1' : ProofBuilder.AbstractState S1 N1 →
      AbstractNetwork.Transition C1 Nonce T1 → NodeID → N1 → N1)
    (node2' : ProofBuilder.AbstractState S2 N2 →
      AbstractNetwork.Transition C2 Nonce T2 → NodeID → N2 → N2)
    (node3' : ProofBuilder.AbstractState S3 N3 →
      AbstractNetwork.Transition C3 Nonce T3 → NodeID → N3 → N3)
    (st : ProofBuilder.AbstractState (JoinProgram3.X3 S1 S2 S3)
    (JoinProgram3.X3 N1 N2 N3))
    (tr : AbstractNetwork.Transition (JoinProgram3.X3 C1 C2 C3) Nonce
      (JoinProgram3.X3 T1 T2 T3))
    (id : NodeID) (node : JoinProgram3.X3 N1 N2 N3) :
    JoinProgram3.X3 N1 N2 N3 :=
  let st1 := node1' (state1 st) (transition1 codec ctx0 st tr) id node.pp
  let st2 := node2' (state2 st) (transition2 codec ctx0 st tr) id node.p
  let st3 := node3' (state3 st) (transition3 codec ctx0 st tr) id node.c
  ⟨st1, st2, st3⟩

def Fair {Nonce M1 M2 M3 C1 C2 C3 S1 S2 S3 N1 N2 N3 T1 T2 T3 F1 F2 F3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : JoinProgram3.X3 C1 C2 C3) (fair1 : F1 →
      ProofBuilder.AbstractState S1 N1 →
        AbstractNetwork.Transition C1 Nonce T1 → Prop)
    (fair2 : F2 → ProofBuilder.AbstractState S2 N2 →
        AbstractNetwork.Transition C2 Nonce T2 → Prop)
    (fair3 : F3 → ProofBuilder.AbstractState S3 N3 →
        AbstractNetwork.Transition C3 Nonce T3 → Prop)
    (task : JoinProgram3.U3 F1 F2 F3)
    (st : ProofBuilder.AbstractState (JoinProgram3.X3 S1 S2 S3)
        (JoinProgram3.X3 N1 N2 N3))
    (tr : AbstractNetwork.Transition (JoinProgram3.X3 C1 C2 C3) Nonce
        (JoinProgram3.X3 T1 T2 T3)) : Prop :=
  match task with
  | .preprepare pp => fair1 pp (state1 st) (transition1 codec ctx0 st tr)
  | .prepare p => fair2 p (state2 st) (transition2 codec ctx0 st tr)
  | .commit c => fair3 c (state3 st) (transition3 codec ctx0 st tr)

abbrev sig {PP1 PC1 M1 PP2 PC2 M2 PP3 PC3 M3 : Type}
    (S1 : ProofBuilder.Sig PP1 PC1 M1) (S2 : ProofBuilder.Sig PP2 PC2 M2)
    (S3 : ProofBuilder.Sig PP3 PC3 M3) :
    ProofBuilder.Sig ((PP1 × PP2) × PP3) (JoinProgram3.X3 PC1 PC2 PC3)
      (JoinProgram3.U3 M1 M2 M3) where
  ExtraState := JoinProgram3.X3 S1.ExtraState S2.ExtraState S3.ExtraState
  ExtraTransition :=
      JoinProgram3.X3 S1.ExtraTransition S2.ExtraTransition S3.ExtraTransition
  Node := JoinProgram3.X3 S1.Node S2.Node S3.Node
  Context := JoinProgram3.X3 S1.Context S2.Context S3.Context
  Query := JoinProgram3.X3 S1.Query S2.Query S3.Query
  Task := JoinProgram3.U3 S1.Task S2.Task S3.Task

def spec {PP1 M1 PC1 PP2 M2 PC2 PP3 M3 PC3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} {S3 : ProofBuilder.Sig PP3 PC3 M3}
    (vx1 : ProofBuilder.Vertex S1 NN) (vx2 : ProofBuilder.Vertex S2 NN)
    (vx3 : ProofBuilder.Vertex S3 NN) : ProofBuilder.Vertex (sig S1 S2 S3) NN :=
  let ctx0 : JoinProgram3.X3 S1.Context S2.Context S3.Context :=
    ⟨vx1.ctx0, vx2.ctx0, vx3.ctx0⟩

  { ctx0 := ctx0,
    Eqvctx := Equivalence vx1.Eqvctx vx2.Eqvctx vx3.Eqvctx,
    Eqvqy := Equivalence vx1.Eqvqy vx2.Eqvqy vx3.Eqvqy,

    Init := fun (pcall : JoinProgram3.X3 PC1 PC2 PC3)
        (params : List (Option ((PP1 × PP2) × PP3))) =>
      And_ (ProofBuilder.PublicInit
          (JoinNetwork2.computeParams0 (JoinNetwork2.computeParams0 params))
          (vx1.Init pcall.pp
            (JoinNetwork2.computeParams0 (JoinNetwork2.computeParams0 params))))
        (ProofBuilder.PublicInit
          (JoinNetwork2.computeParams1 (JoinNetwork2.computeParams0 params))
          (vx2.Init pcall.p
            (JoinNetwork2.computeParams1 (JoinNetwork2.computeParams0 params))))
        (ProofBuilder.PublicInit (JoinNetwork2.computeParams1 params)
          (vx3.Init pcall.c (JoinNetwork2.computeParams1 params))),

    Tickp := And_ vx1.Tickp vx2.Tickp vx3.Tickp,
    Qyp := fun crypto codec pcall =>
      QueryOk (vx1.Qyp crypto (codec1 codec) pcall.pp)
        (vx2.Qyp crypto (codec2 codec) pcall.p)
        (vx3.Qyp crypto (codec3 codec) pcall.c),

    extra' := fun crypto codec pcall =>
      extra codec ctx0 (vx1.extra' crypto (codec1 codec) pcall.pp)
        (vx2.extra' crypto (codec2 codec) pcall.p)
        (vx3.extra' crypto (codec3 codec) pcall.c),
    node' := fun crypto codec pcall =>
      node codec ctx0 (vx1.node' crypto (codec1 codec) pcall.pp)
        (vx2.node' crypto (codec2 codec) pcall.p)
        (vx3.node' crypto (codec3 codec) pcall.c),

    Fair := fun crypto codec pcall =>
      Fair codec ctx0 (vx1.Fair crypto (codec1 codec) pcall.pp)
        (vx2.Fair crypto (codec2 codec) pcall.p)
        (vx3.Fair crypto (codec3 codec) pcall.c) }

def ContextStepAt {PP1 M1 PC1 PP2 M2 PC2 PP3 M3 PC3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} {S3 : ProofBuilder.Sig PP3 PC3 M3}
    (vx1 : ProofBuilder.Vertex S1 NN) (vx2 : ProofBuilder.Vertex S2 NN)
    (vx3 : ProofBuilder.Vertex S3 NN)
    (cs1 : S1.ContextStep NN) (cs2 : S2.ContextStep NN)
    (cs3 : S3.ContextStep NN) : (sig S1 S2 S3).ContextStepP NN :=
  let ctx0 : JoinProgram3.X3 S1.Context S2.Context S3.Context :=
    ⟨vx1.ctx0, vx2.ctx0, vx3.ctx0⟩
  fun crypto codec pcall st tr =>
    ProofBuilder.ContextStepAt cs1 crypto (codec1 codec) pcall.pp (state1 st)
      (transition1 codec ctx0 st tr) ∧
    ProofBuilder.ContextStepAt cs2 crypto (codec2 codec) pcall.p (state2 st)
      (transition2 codec ctx0 st tr) ∧
    ProofBuilder.ContextStepAt cs3 crypto (codec3 codec) pcall.c (state3 st)
      (transition3 codec ctx0 st tr)

def contextStep {PP1 M1 PC1 PP2 M2 PC2 PP3 M3 PC3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} {S3 : ProofBuilder.Sig PP3 PC3 M3}
    (vx1 : ProofBuilder.Vertex S1 NN) (vx2 : ProofBuilder.Vertex S2 NN)
    (vx3 : ProofBuilder.Vertex S3 NN)
    (cs1 : S1.ContextStep NN) (cs2 : S2.ContextStep NN)
    (cs3 : S3.ContextStep NN) : (sig S1 S2 S3).ContextStep NN :=
  match cs1, cs2, cs3 with
  | none, none, none => none
  | _, _, _ => some (ContextStepAt vx1 vx2 vx3 cs1 cs2 cs3)

theorem contextStep_parts {PP1 M1 PC1 PP2 M2 PC2 PP3 M3 PC3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} {S3 : ProofBuilder.Sig PP3 PC3 M3}
    (vx1 : ProofBuilder.Vertex S1 NN) (vx2 : ProofBuilder.Vertex S2 NN)
    (vx3 : ProofBuilder.Vertex S3 NN)
    (cs1 : S1.ContextStep NN) (cs2 : S2.ContextStep NN)
    (cs3 : S3.ContextStep NN) (crypto : EnumeratedNetwork.Cryptosystem NN)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (pcall : JoinProgram3.X3 PC1 PC2 PC3) (st : (sig S1 S2 S3).State)
    (tr : (sig S1 S2 S3).Transition NN)
    (h : ProofBuilder.ContextStepAt (contextStep vx1 vx2 vx3 cs1 cs2 cs3) crypto
      codec pcall st tr) :
    let ctx0 : JoinProgram3.X3 S1.Context S2.Context S3.Context :=
      ⟨vx1.ctx0, vx2.ctx0, vx3.ctx0⟩
    ProofBuilder.ContextStepAt cs1 crypto (codec1 codec) pcall.pp (state1 st)
      (transition1 codec ctx0 st tr) ∧
    ProofBuilder.ContextStepAt cs2 crypto (codec2 codec) pcall.p (state2 st)
      (transition2 codec ctx0 st tr) ∧
    ProofBuilder.ContextStepAt cs3 crypto (codec3 codec) pcall.c (state3 st)
      (transition3 codec ctx0 st tr) := by
  intro ctx0
  cases cs1 <;> cases cs2 <;> cases cs3 <;> first
    | exact ⟨trivial, trivial, trivial⟩
    | exact h

end AbstractProtocol3
