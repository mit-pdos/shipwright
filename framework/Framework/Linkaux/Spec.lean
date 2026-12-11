import Framework.Link.Spec
import Framework.Pbftaux.Spec.AbstractProtocol3

open Runtime (Event)
open EnumeratedNetwork (LazySignature Buffer)

namespace SumCodec3

def codec1 {M1 M2 M3 : Type} (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) :
    Codec.Bytes M1 :=
  ⟨AbstractProtocol3.encode1 codec.enc, AbstractProtocol3.decode1 codec.dec⟩

def codec2 {M1 M2 M3 : Type} (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) :
    Codec.Bytes M2 :=
  ⟨AbstractProtocol3.encode2 codec.enc, AbstractProtocol3.decode2 codec.dec⟩

def codec3 {M1 M2 M3 : Type} (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) :
    Codec.Bytes M3 :=
  ⟨AbstractProtocol3.encode3 codec.enc, AbstractProtocol3.decode3 codec.dec⟩

theorem codec_agree {M1 M2 M3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) :
    codec1 codec = AbstractProtocol3.codec1 codec ∧
    codec2 codec = AbstractProtocol3.codec2 codec ∧
    codec3 codec = AbstractProtocol3.codec3 codec :=
  ⟨rfl, rfl, rfl⟩

theorem codec1_invertible {M1 M2 M3 : Type} [DecidableEq M1] [DecidableEq M2]
    [DecidableEq M3] (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (h : Codec.Invertible codec) : Codec.Invertible (codec1 codec) := by
  intro x
  have hx := h (.preprepare x)
  simp only [Codec.invertibleFor, beq_iff_eq] at hx ⊢
  simp [codec1, AbstractProtocol3.encode1, AbstractProtocol3.decode1, hx]

theorem codec2_invertible {M1 M2 M3 : Type} [DecidableEq M1] [DecidableEq M2]
    [DecidableEq M3] (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (h : Codec.Invertible codec) : Codec.Invertible (codec2 codec) := by
  intro x
  have hx := h (.prepare x)
  simp only [Codec.invertibleFor, beq_iff_eq] at hx ⊢
  simp [codec2, AbstractProtocol3.encode2, AbstractProtocol3.decode2, hx]

theorem codec3_invertible {M1 M2 M3 : Type} [DecidableEq M1] [DecidableEq M2]
    [DecidableEq M3] (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (h : Codec.Invertible codec) : Codec.Invertible (codec3 codec) := by
  intro x
  have hx := h (.commit x)
  simp only [Codec.invertibleFor, beq_iff_eq] at hx ⊢
  simp [codec3, AbstractProtocol3.encode3, AbstractProtocol3.decode3, hx]

def fold3Encoder {M1 M2 M3 : Type} (c1 : Codec.Bytes M1) (c2 : Codec.Bytes M2)
    (c3 : Codec.Bytes M3) (msg : JoinProgram3.U3 M1 M2 M3) : Codec.BytesT :=
  match msg with
  | .preprepare pp => [(0 : Byte.T)].toByteArray ++ c1.enc pp
  | .prepare p => [(1 : Byte.T)].toByteArray ++ c2.enc p
  | .commit c => [(2 : Byte.T)].toByteArray ++ c3.enc c

def fold3Decoder {M1 M2 M3 : Type} (c1 : Codec.Bytes M1) (c2 : Codec.Bytes M2)
    (c3 : Codec.Bytes M3) (data : Codec.BytesT) :
    Option (JoinProgram3.U3 M1 M2 M3) :=
  if h : data.size < 1 then
    none
  else if data[0]'(by omega) == 0 then
    let res := c1.dec (data.drop 1)
    match res with
    | some v => some (.preprepare v)
    | none => none
  else if data[0]'(by omega) == 1 then
    let res := c2.dec (data.drop 1)
    match res with
    | some v => some (.prepare v)
    | none => none
  else if data[0]'(by omega) == 2 then
    let res := c3.dec (data.drop 1)
    match res with
    | some v => some (.commit v)
    | none => none
  else
    none

def fold3Codec {M1 M2 M3 : Type} (c1 : Codec.Bytes M1) (c2 : Codec.Bytes M2)
    (c3 : Codec.Bytes M3) : Codec.Bytes (JoinProgram3.U3 M1 M2 M3) :=
  ⟨fold3Encoder c1 c2 c3, fold3Decoder c1 c2 c3⟩

theorem fold3Codec_invertible {M1 M2 M3 : Type} [DecidableEq M1]
    [DecidableEq M2]
    [DecidableEq M3] (c1 : Codec.Bytes M1) (c2 : Codec.Bytes M2)
    (c3 : Codec.Bytes M3) (h1 : Codec.Invertible c1) (h2 : Codec.Invertible c2)
    (h3 : Codec.Invertible c3) : Codec.Invertible (fold3Codec c1 c2 c3) := by
  intro msg
  simp only [Codec.invertibleFor, beq_iff_eq]
  cases msg with
  | preprepare x =>
    have hx := h1 x
    simp only [Codec.invertibleFor, beq_iff_eq] at hx
    simp [fold3Codec, fold3Encoder, fold3Decoder, hx]
  | prepare x =>
    have hx := h2 x
    simp only [Codec.invertibleFor, beq_iff_eq] at hx
    simp [fold3Codec, fold3Encoder, fold3Decoder, hx]
  | commit x =>
    have hx := h3 x
    simp only [Codec.invertibleFor, beq_iff_eq] at hx
    simp [fold3Codec, fold3Encoder, fold3Decoder, hx]

theorem fold3_tagOf_projection {M1 M2 M3 : Type} [DecidableEq M1]
    [DecidableEq M2]
    [DecidableEq M3] (c1 : Codec.Bytes M1) (c2 : Codec.Bytes M2)
    (c3 : Codec.Bytes M3) (x1 : M1) (x2 : M2) (x3 : M3)
    (h1 : Codec.Invertible c1) (h2 : Codec.Invertible c2)
    (h3 : Codec.Invertible c3) :
    let codec := fold3Codec c1 c2 c3
    codec.dec ((codec1 codec).enc x1) = some (JoinProgram3.U3.preprepare x1) ∧
    codec.dec ((codec2 codec).enc x2) = some (JoinProgram3.U3.prepare x2) ∧
    codec.dec ((codec3 codec).enc x3) = some (JoinProgram3.U3.commit x3) := by
  intro codec
  have h := fold3Codec_invertible c1 c2 c3 h1 h2 h3
  have e1 := h (.preprepare x1)
  have e2 := h (.prepare x2)
  have e3 := h (.commit x3)
  simp only [Codec.invertibleFor, beq_iff_eq] at e1 e2 e3
  exact ⟨e1, e2, e3⟩

end SumCodec3

namespace ProgramBuilderSum3

def tagOf {M1 M2 M3 : Type} (u : JoinProgram3.U3 M1 M2 M3) : Nat :=
  match u with
  | .preprepare _ => 1
  | .prepare _ => 2
  | .commit _ => 3

def eventFor {M1 M2 M3 : Type}
    (dec : Codec.Decoder (JoinProgram3.U3 M1 M2 M3) Codec.BytesT) (tag : Nat)
    (evt : Event) : Event :=
  match evt with
  | .timeout time => .timeout time
  | .message msg sigs =>
    let u := dec msg
    match u with
    | some v => if tagOf v = tag then .message msg sigs else .interrupt
    | none => .interrupt
  | .interrupt => .interrupt

def handle3 {N1 N2 N3 E M1 M2 M3 C1 C2 C3 L : Type}
    (handle1 : Codec.Bytes M1 → Runtime.Handler N1 E C1 L)
    (handle2 : Codec.Bytes M2 → Runtime.Handler N2 E C2 L)
    (handle3 : Codec.Bytes M3 → Runtime.Handler N3 E C3 L)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) :
    Runtime.Handler ((N1 × N2) × N3) E (JoinProgram3.X3 C1 C2 C3) L :=
  fun (node : (N1 × N2) × N3)
      (input : Runtime.Input E (JoinProgram3.X3 C1 C2 C3) L) =>
    let r1 := handle1 (SumCodec3.codec1 codec) node.1.1
      { sys := input.sys, env := input.env, ctx := input.ctx.pp,
        evt := eventFor codec.dec 1 input.evt }
    let r2 := handle2 (SumCodec3.codec2 codec) node.1.2
      { sys := input.sys, env := r1.2, ctx := input.ctx.p,
        evt := eventFor codec.dec 2 input.evt }
    let r3 := handle3 (SumCodec3.codec3 codec) node.2
      { sys := input.sys, env := r2.2, ctx := input.ctx.c,
        evt := eventFor codec.dec 3 input.evt }
    (((r1.1, r2.1), r3.1), r3.2)

@[specialize]
def handle3Impl {N1 N2 N3 E M1 M2 M3 C1 C2 C3 L : Type}
    (handle1 : Codec.Bytes M1 → Runtime.Handler N1 E C1 L)
    (handle2 : Codec.Bytes M2 → Runtime.Handler N2 E C2 L)
    (handle3 : Codec.Bytes M3 → Runtime.Handler N3 E C3 L) :
    Codec.Bytes (JoinProgram3.U3 M1 M2 M3) →
      Runtime.Handler ((N1 × N2) × N3) E (JoinProgram3.X3 C1 C2 C3) L :=
  fun (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) =>
    fun (node : (N1 × N2) × N3)
        (input : Runtime.Input E (JoinProgram3.X3 C1 C2 C3) L) =>
      let run (e1 e2 e3 : Runtime.Event) :=
        let r1 := handle1 (SumCodec3.codec1 codec) node.1.1
          { sys := input.sys, env := input.env, ctx := input.ctx.pp, evt := e1 }
        let r2 := handle2 (SumCodec3.codec2 codec) node.1.2
          { sys := input.sys, env := r1.2, ctx := input.ctx.p, evt := e2 }
        let r3 := handle3 (SumCodec3.codec3 codec) node.2
          { sys := input.sys, env := r2.2, ctx := input.ctx.c, evt := e3 }
        (((r1.1, r2.1), r3.1), r3.2)
      match input.evt with
      | .message msg _ =>
        match codec.dec msg with
        | some (.preprepare _) => run input.evt .interrupt .interrupt
        | some (.prepare _) => run .interrupt input.evt .interrupt
        | some (.commit _) => run .interrupt .interrupt input.evt
        | none => run .interrupt .interrupt .interrupt
      | _ => run input.evt input.evt input.evt

@[csimp] theorem handle3_eq_impl : @handle3 = @handle3Impl := by
  funext N1 N2 N3 E M1 M2 M3 C1 C2 C3 L h1 h2 h3 codec node input
  obtain ⟨sys, env, ctx, evt⟩ := input
  cases evt with
  | interrupt => rfl
  | timeout t => rfl
  | message msg sigs =>
    cases hd : codec.dec msg with
    | none => simp only [handle3, handle3Impl, eventFor, hd]
    | some u => cases u <;> simp [handle3, handle3Impl, eventFor, hd, tagOf]

@[specialize]
def init3 {PP1 PP2 PP3 N1 N2 N3 : Type} (init1 : Runtime.Initializer PP1 N1)
    (init2 : Runtime.Initializer PP2 N2) (init3 : Runtime.Initializer PP3 N3) :
    Runtime.Initializer ((PP1 × PP2) × PP3) ((N1 × N2) × N3) :=
  fun (pp : (PP1 × PP2) × PP3) => ((init1 pp.1.1, init2 pp.1.2), init3 pp.2)

@[specialize]
def empty3 {PP1 PP2 PP3 N1 N2 N3 : Type} (empty1 : PP1 → N1 → Bool)
    (empty2 : PP2 → N2 → Bool) (empty3 : PP3 → N3 → Bool)
    (pp : (PP1 × PP2) × PP3) (n : (N1 × N2) × N3) : Bool :=
  empty1 pp.1.1 n.1.1 && empty2 pp.1.2 n.1.2 && empty3 pp.2 n.2

@[specialize]
def interface3 {N1 N2 N3 M1 M2 M3 L Q1 Q2 Q3 : Type}
    (iface1 : ProgramQuery.Interface N1 M1 L Q1)
    (iface2 : ProgramQuery.Interface N2 M2 L Q2)
    (iface3 : ProgramQuery.Interface N3 M3 L Q3) :
    ProgramQuery.Interface ((N1 × N2) × N3) (JoinProgram3.U3 M1 M2 M3) L
      (JoinProgram3.X3 Q1 Q2 Q3) :=
  fun (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (node : (N1 × N2) × N3)
      (input : ProgramQuery.Input L) =>
    { pp := iface1 (SumCodec3.codec1 codec) node.1.1 input,
      p := iface2 (SumCodec3.codec2 codec) node.1.2 input,
      c := iface3 (SumCodec3.codec3 codec) node.2 input }

structure Tree3 (E L PP1 N1 M1 C1 Q1 PP2 N2 M2 C2 Q2 PP3 N3 M3 C3 Q3 : Type)
    where
  p1 : ProgramBuilder.Leaf PP1 N1 E M1 C1 L Q1
  p2 : ProgramBuilder.Leaf PP2 N2 E M2 C2 L Q2
  p3 : ProgramBuilder.Leaf PP3 N3 E M3 C3 L Q3

@[inline]
def fold3 {E L PP1 N1 M1 C1 Q1 PP2 N2 M2 C2 Q2 PP3 N3 M3 C3 Q3 : Type}
    (t : Tree3 E L PP1 N1 M1 C1 Q1 PP2 N2 M2 C2 Q2 PP3 N3 M3 C3 Q3) :
    ProgramBuilder.Leaf ((PP1 × PP2) × PP3) ((N1 × N2) × N3) E
      (JoinProgram3.U3 M1 M2 M3)
      (JoinProgram3.X3 C1 C2 C3) L (JoinProgram3.X3 Q1 Q2 Q3) :=
  { pp0 := ((t.p1.pp0, t.p2.pp0), t.p3.pp0),
    init := init3 t.p1.init t.p2.init t.p3.init,
    empty := empty3 t.p1.empty t.p2.empty t.p3.empty,
    handle := handle3 t.p1.handle t.p2.handle t.p3.handle,
    iface := interface3 t.p1.iface t.p2.iface t.p3.iface,
    codec := SumCodec3.fold3Codec t.p1.codec t.p2.codec t.p3.codec }

theorem inertUnderTimeout_from3
    {PP1 N1 M1 C1 Q1 PP2 N2 M2 C2 Q2 PP3 N3 M3 C3 Q3 : Type}
    (p1 : ProgramBuilder.Leaf PP1 N1 Buffer M1 C1 LazySignature Q1)
    (p2 : ProgramBuilder.Leaf PP2 N2 Buffer M2 C2 LazySignature Q2)
    (p3 : ProgramBuilder.Leaf PP3 N3 Buffer M3 C3 LazySignature Q3)
    (h1 : JoinNetwork.InertUnderTimeout (ProofBuilder.networkProgram p1))
    (h2 : JoinNetwork.InertUnderTimeout (ProofBuilder.networkProgram p2))
    (h3 : JoinNetwork.InertUnderTimeout (ProofBuilder.networkProgram p3)) :
    JoinNetwork.InertUnderTimeout
      (ProofBuilder.networkProgram (fold3 ⟨p1, p2, p3⟩)) := by
  intro codec params input hT
  rcases input with ⟨sys, env, ctx, evt⟩
  cases evt with
  | timeout time =>
    have e1 := h1 (SumCodec3.codec1 codec) params.1.1
      ⟨sys, env, ctx.pp, .timeout time⟩ trivial
    have e2 := h2 (SumCodec3.codec2 codec) params.1.2
      ⟨sys, env, ctx.p, .timeout time⟩ trivial
    have e3 := h3 (SumCodec3.codec3 codec) params.2
      ⟨sys, env, ctx.c, .timeout time⟩ trivial
    simp only [ProofBuilder.networkProgram] at e1 e2 e3 ⊢
    simp [fold3, handle3, init3, eventFor, e1, e2, e3]
  | _ => exact absurd hT id

theorem emptyIsInit_from3
    {PP1 N1 M1 C1 Q1 PP2 N2 M2 C2 Q2 PP3 N3 M3 C3 Q3 : Type}
    (p1 : ProgramBuilder.Leaf PP1 N1 Buffer M1 C1 LazySignature Q1)
    (p2 : ProgramBuilder.Leaf PP2 N2 Buffer M2 C2 LazySignature Q2)
    (p3 : ProgramBuilder.Leaf PP3 N3 Buffer M3 C3 LazySignature Q3)
    (h1 : JoinNetwork.EmptyIsInit (ProofBuilder.networkProgram p1))
    (h2 : JoinNetwork.EmptyIsInit (ProofBuilder.networkProgram p2))
    (h3 : JoinNetwork.EmptyIsInit (ProofBuilder.networkProgram p3)) :
    JoinNetwork.EmptyIsInit
      (ProofBuilder.networkProgram (fold3 ⟨p1, p2, p3⟩)) := by
  intro params node hE
  have e1 := h1 params.1.1 node.1.1
  have e2 := h2 params.1.2 node.1.2
  have e3 := h3 params.2 node.2
  simp only [JoinNetwork.EmptyIsInitFor, ProofBuilder.networkProgram]
      at e1 e2 e3 hE ⊢
  simp only [fold3, empty3, Bool.and_eq_true] at hE
  obtain ⟨⟨a, b⟩, c⟩ := hE
  simp only [fold3, init3]
  rw [← e1 a, ← e2 b, ← e3 c]

end ProgramBuilderSum3
