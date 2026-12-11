import Framework.Linkaux.Spec
import Async.Std.Program.ProgramBuilder

open Async.Runtime (Event)
open ProgramBuilderSum3 (tagOf init3 empty3)

namespace Async.ProgramBuilderSum3

def eventFor {M1 M2 M3 : Type}
    (dec : Codec.Decoder (JoinProgram3.U3 M1 M2 M3) Codec.BytesT) (tag : Nat)
    (evt : Event) : Event :=
  match evt with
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
  | message msg sigs =>
    cases hd : codec.dec msg with
    | none => simp only [handle3, handle3Impl, eventFor, hd]
    | some u => cases u <;> simp [handle3, handle3Impl, eventFor, hd, tagOf]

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

end Async.ProgramBuilderSum3
