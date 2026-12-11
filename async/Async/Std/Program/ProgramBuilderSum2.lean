import Framework.Linkaux.Spec2
import Async.Std.Program.ProgramBuilder

open Async.Runtime (Event)
open ProgramBuilderSum2 (tagOf init2 empty2)

namespace Async.ProgramBuilderSum2

def eventFor {M1 M2 : Type}
    (dec : Codec.Decoder (JoinProgram2Sum.U2 M1 M2) Codec.BytesT) (tag : Nat)
    (evt : Event) : Event :=
  match evt with
  | .message msg sigs =>
    let u := dec msg
    match u with
    | some v => if tagOf v = tag then .message msg sigs else .interrupt
    | none => .interrupt
  | .interrupt => .interrupt

def handle2 {N1 N2 E M1 M2 C1 C2 L : Type}
    (handle1 : Codec.Bytes M1 → Runtime.Handler N1 E C1 L)
    (handle2 : Codec.Bytes M2 → Runtime.Handler N2 E C2 L)
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) :
    Runtime.Handler (N1 × N2) E (JoinProgram2Sum.X2 C1 C2) L :=
  fun (node : N1 × N2) (input : Runtime.Input E (JoinProgram2Sum.X2 C1 C2) L) =>
    let r1 := handle1 (SumCodec2.codec1 codec) node.1
      { sys := input.sys, env := input.env, ctx := input.ctx.first,
        evt := eventFor codec.dec 1 input.evt }
    let r2 := handle2 (SumCodec2.codec2 codec) node.2
      { sys := input.sys, env := r1.2, ctx := input.ctx.second,
        evt := eventFor codec.dec 2 input.evt }
    ((r1.1, r2.1), r2.2)

@[specialize]
def handle2Impl {N1 N2 E M1 M2 C1 C2 L : Type}
    (handle1 : Codec.Bytes M1 → Runtime.Handler N1 E C1 L)
    (handle2 : Codec.Bytes M2 → Runtime.Handler N2 E C2 L) :
    Codec.Bytes (JoinProgram2Sum.U2 M1 M2) →
      Runtime.Handler (N1 × N2) E (JoinProgram2Sum.X2 C1 C2) L :=
  fun (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) =>
    fun (node : N1 × N2)
        (input : Runtime.Input E (JoinProgram2Sum.X2 C1 C2) L) =>
      match input.evt with
      | .message msg _ =>
        match codec.dec msg with
        | some (.first v) =>
          let r1 := handle1 (SumCodec2.spec1 codec msg (some v)) node.1
            { sys := input.sys, env := input.env, ctx := input.ctx.first,
              evt := input.evt }
          let r2 := handle2 (SumCodec2.codec2 codec) node.2
            { sys := input.sys, env := r1.2, ctx := input.ctx.second,
              evt := .interrupt }
          ((r1.1, r2.1), r2.2)
        | some (.second v) =>
          let r1 := handle1 (SumCodec2.codec1 codec) node.1
            { sys := input.sys, env := input.env, ctx := input.ctx.first,
              evt := .interrupt }
          let r2 := handle2 (SumCodec2.spec2 codec msg (some v)) node.2
            { sys := input.sys, env := r1.2, ctx := input.ctx.second,
              evt := input.evt }
          ((r1.1, r2.1), r2.2)
        | none =>
          let r1 := handle1 (SumCodec2.codec1 codec) node.1
            { sys := input.sys, env := input.env, ctx := input.ctx.first,
              evt := .interrupt }
          let r2 := handle2 (SumCodec2.codec2 codec) node.2
            { sys := input.sys, env := r1.2, ctx := input.ctx.second,
              evt := .interrupt }
          ((r1.1, r2.1), r2.2)
      | _ =>
        let r1 := handle1 (SumCodec2.codec1 codec) node.1
          { sys := input.sys, env := input.env, ctx := input.ctx.first,
            evt := input.evt }
        let r2 := handle2 (SumCodec2.codec2 codec) node.2
          { sys := input.sys, env := r1.2, ctx := input.ctx.second,
            evt := input.evt }
        ((r1.1, r2.1), r2.2)

@[csimp] theorem handle2_eq_impl : @handle2 = @handle2Impl := by
  funext N1 N2 E M1 M2 C1 C2 L h1 h2 codec node input
  obtain ⟨sys, env, ctx, evt⟩ := input
  cases evt with
  | interrupt => rfl
  | message msg sigs =>
    cases hd : codec.dec msg with
    | none => simp only [handle2, handle2Impl, eventFor, hd]
    | some u =>
      cases u with
      | first v =>
        simp only [handle2, handle2Impl, eventFor, hd, tagOf,
            SumCodec2.spec1_eq]
        rw [ProgramBuilder.specOf_eq _ _ _
          (by simp [SumCodec2.codec1, SumCodec2.decode1, hd])]
        simp
      | second v =>
        simp only [handle2, handle2Impl, eventFor, hd, tagOf,
            SumCodec2.spec2_eq]
        rw [ProgramBuilder.specOf_eq _ _ _
          (by simp [SumCodec2.codec2, SumCodec2.decode2, hd])]
        simp

def interface2 {N1 N2 M1 M2 L Q1 Q2 : Type}
    (iface1 : ProgramQuery.Interface N1 M1 L Q1)
    (iface2 : ProgramQuery.Interface N2 M2 L Q2) :
    ProgramQuery.Interface (N1 × N2) (JoinProgram2Sum.U2 M1 M2) L
      (JoinProgram2Sum.X2 Q1 Q2) :=
  fun (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (node : N1 × N2)
      (input : ProgramQuery.Input L) =>
    { first := iface1 (SumCodec2.codec1 codec) node.1 input,
      second := iface2 (SumCodec2.codec2 codec) node.2 input }

@[specialize]
def interface2Impl {N1 N2 M1 M2 L Q1 Q2 : Type}
    (iface1 : ProgramQuery.Interface N1 M1 L Q1)
    (iface2 : ProgramQuery.Interface N2 M2 L Q2) :
    ProgramQuery.Interface (N1 × N2) (JoinProgram2Sum.U2 M1 M2) L
      (JoinProgram2Sum.X2 Q1 Q2) :=
  fun (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (node : N1 × N2)
      (input : ProgramQuery.Input L) =>
    match input.evt with
    | .message msg _ =>
      let d1 := fun (u : Option (JoinProgram2Sum.U2 M1 M2)) => match u with
        | some (.first v) => some v
        | _ => none
      let d2 := fun (u : Option (JoinProgram2Sum.U2 M1 M2)) => match u with
        | some (.second v) => some v
        | _ => none
      let u := codec.dec msg
      { first := iface1 (SumCodec2.spec1 codec msg (d1 u)) node.1 input,
        second := iface2 (SumCodec2.spec2 codec msg (d2 u)) node.2 input }
    | _ =>
      { first := iface1 (SumCodec2.codec1 codec) node.1 input,
        second := iface2 (SumCodec2.codec2 codec) node.2 input }

@[csimp] theorem interface2_eq_impl : @interface2 = @interface2Impl := by
  funext N1 N2 M1 M2 L Q1 Q2 i1 i2 codec node input
  obtain ⟨sys, evt⟩ := input
  cases evt with
  | interrupt => rfl
  | message msg sigs =>
    simp only [interface2, interface2Impl, SumCodec2.spec1_eq,
        SumCodec2.spec2_eq]
    congr 2 <;> symm <;> apply ProgramBuilder.specOf_eq <;> rfl

structure Tree2 (E L PP1 N1 M1 C1 Q1 PP2 N2 M2 C2 Q2 : Type) where
  p1 : ProgramBuilder.Leaf PP1 N1 E M1 C1 L Q1
  p2 : ProgramBuilder.Leaf PP2 N2 E M2 C2 L Q2

@[inline]
def fold2 {E L PP1 N1 M1 C1 Q1 PP2 N2 M2 C2 Q2 : Type}
    (t : Tree2 E L PP1 N1 M1 C1 Q1 PP2 N2 M2 C2 Q2) :
    ProgramBuilder.Leaf (PP1 × PP2) (N1 × N2) E (JoinProgram2Sum.U2 M1 M2)
      (JoinProgram2Sum.X2 C1 C2) L (JoinProgram2Sum.X2 Q1 Q2) :=
  { pp0 := (t.p1.pp0, t.p2.pp0),
    init := init2 t.p1.init t.p2.init,
    empty := empty2 t.p1.empty t.p2.empty,
    handle := handle2 t.p1.handle t.p2.handle,
    iface := interface2 t.p1.iface t.p2.iface,
    codec := SumCodec2.fold2Codec t.p1.codec t.p2.codec }

end Async.ProgramBuilderSum2
