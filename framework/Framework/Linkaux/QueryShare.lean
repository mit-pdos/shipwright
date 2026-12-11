import Framework.Linkaux.Spec
import Framework.Linkaux.Spec2
import Framework.Std.Program.ProgramBuilder
import Framework.Std.Program.ZeroExtensionProgram
import Framework.Std.DropLater

open Runtime (Event)

namespace QueryShare

def qin {E C L : Type} (inp : Runtime.Input E C L) : ProgramQuery.Input L :=
  { sys := { sign := inp.sys.sign, verify := inp.sys.verify, hash := inp.sys.hash }, evt := inp.evt }

def withCtx {E C C' L : Type} (inp : Runtime.Input E C L) (ctx : C') :
    Runtime.Input E C' L :=
  ⟨inp.sys, inp.env, ctx, inp.evt⟩

structure Compiled (N E M C L Q K : Type) where
  q : Codec.Bytes M → N → ProgramQuery.Input L → K
  qOf : K → Q
  h : Codec.Bytes M → N → Runtime.Input E C L → Option K → N × E

structure Agrees {PP N E M C L Q K : Type}
    (l : ProgramBuilder.Leaf PP N E M C L Q) (c : Compiled N E M C L Q K) :
    Prop where
  iface : ∀ cd n i, c.qOf (c.q cd n i) = l.iface cd n i
  handle : ∀ cd n inp, c.h cd n inp none = l.handle cd n inp
  cached : ∀ cd n inp,
    c.h cd n inp (some (c.q cd n (qin inp))) = l.handle cd n inp

structure LeafK (PP N E M C L Q K : Type) where
  leaf : ProgramBuilder.Leaf PP N E M C L Q
  c : Compiled N E M C L Q K
  ok : Agrees leaf c

def ofLeaf {PP N E M C L Q : Type} (l : ProgramBuilder.Leaf PP N E M C L Q) :
    LeafK PP N E M C L Q Q :=
  { leaf := l,
    c := { q := l.iface, qOf := fun k => k,
           h := fun cd n inp _ => l.handle cd n inp },
    ok := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ }

structure KL (M N L : Type) where
  c : Codec.Bytes M
  n : N
  i : ProgramQuery.Input L

@[inline]
def ofLeafLazy {PP N E M C L Q : Type}
    (l : ProgramBuilder.Leaf PP N E M C L Q) :
    LeafK PP N E M C L Q (KL M N L) :=
  { leaf := l,
    c := { q := fun cd n i => ⟨cd, n, i⟩, qOf := fun k => l.iface k.c k.n k.i,
           h := fun cd n inp _ => l.handle cd n inp },
    ok := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ }

structure K1 (Q K : Type) where
  q : Q
  k : K

theorem fold1_handle {PP PP' N E M C L Q C' Q' : Type}
    (l : ProgramBuilder.Leaf PP N E M C L Q)
    (e : ProgramBuilder.Edge M PP PP' C Q C' Q') (cd : Codec.Bytes M) (n : N)
    (inp : Runtime.Input E C' L) :
    (ProgramBuilder.fold1 ⟨l, e⟩).handle cd n inp = l.handle cd n
        (withCtx inp (e.ctx cd inp.evt (l.iface cd n (qin inp)) inp.ctx)) :=
  rfl

def fold1C {N E M C L Q K PP PP' C' Q' : Type} (c : Compiled N E M C L Q K)
    (e : ProgramBuilder.Edge M PP PP' C Q C' Q') :
    Compiled N E M C' L Q' (K1 Q' K) :=
  { q := fun cd n i =>
      let k := c.q cd n i
      { q := e.qy cd i.evt (c.qOf k), k := k },
    qOf := K1.q,
    h := fun cd n inp ok =>
      let k := match ok with
        | some k => k.k
        | none => c.q cd n (qin inp)
      c.h cd n (withCtx inp (e.ctx cd inp.evt (c.qOf k) inp.ctx)) (some k) }

def fold1K {PP N E M C L Q K PP' C' Q' : Type} (l : LeafK PP N E M C L Q K)
    (e : ProgramBuilder.Edge M PP PP' C Q C' Q') :
    LeafK PP' N E M C' L Q' (K1 Q' K) :=
  { leaf := ProgramBuilder.fold1 ⟨l.leaf, e⟩,
    c := fold1C l.c e,
    ok := by
      refine ⟨fun cd n i => ?_, fun cd n inp => ?_, fun cd n inp => ?_⟩
      · simp only [fold1C, ProgramBuilder.fold1,
          ProgramQuery.instantiateInterface, l.ok.iface]
      · rw [fold1_handle]
        simp only [fold1C]
        rw [l.ok.iface]
        exact l.ok.cached cd n _
      · rw [fold1_handle]
        simp only [fold1C]
        rw [l.ok.iface]
        exact l.ok.cached cd n _ }

def fold1NoQC {N E M C L Q K C' Q' PP PP' : Type} (c : Compiled N E M C L Q K)
    (e : ProgramBuilder.Edge M PP PP' C Q C' Q')
    (ctx0 : Codec.Bytes M → Event → C' → C) :
    Compiled N E M C' L Q' (K1 Q' K) :=
  { q := fun cd n i =>
      let k := c.q cd n i
      { q := e.qy cd i.evt (c.qOf k), k := k },
    qOf := K1.q,
    h := fun cd n inp ok =>
      c.h cd n (withCtx inp (ctx0 cd inp.evt inp.ctx))
        (match ok with | some k => some k.k | none => none) }

def fold1NoQK {PP N E M C L Q K PP' C' Q' : Type} (l : LeafK PP N E M C L Q K)
    (e : ProgramBuilder.Edge M PP PP' C Q C' Q')
    (ctx0 : Codec.Bytes M → Event → C' → C)
    (hctx : ∀ cd evt q ctx, e.ctx cd evt q ctx = ctx0 cd evt ctx) :
    LeafK PP' N E M C' L Q' (K1 Q' K) :=
  { leaf := ProgramBuilder.fold1 ⟨l.leaf, e⟩,
    c := fold1NoQC l.c e ctx0,
    ok := by
      refine ⟨fun cd n i => ?_, fun cd n inp => ?_, fun cd n inp => ?_⟩
      · simp only [fold1NoQC, ProgramBuilder.fold1,
          ProgramQuery.instantiateInterface, l.ok.iface]
      · rw [fold1_handle, hctx]
        simp only [fold1NoQC]
        exact l.ok.handle cd n _
      · rw [fold1_handle, hctx]
        simp only [fold1NoQC]
        exact l.ok.cached cd n _ }

structure K1L (K M N : Type) where
  k : K
  cd : Codec.Bytes M
  evt : Event
  n : N

def fold1NoQLazyC {N E M C L Q K C' Q' PP PP' : Type}
    (c : Compiled N E M C L Q K) (e : ProgramBuilder.Edge M PP PP' C Q C' Q')
    (ctx0 : Codec.Bytes M → Event → C' → C) :
    Compiled N E M C' L Q' (K1L K M N) :=
  { q := fun cd n i => { k := c.q cd n i, cd := cd, evt := i.evt, n := n },
    qOf := fun k => e.qy k.cd k.evt (c.qOf k.k),
    h := fun cd n inp ok =>
      c.h cd n (withCtx inp (ctx0 cd inp.evt inp.ctx))
        (match ok with | some k => some k.k | none => none) }

def fold1NoQLazyK {PP N E M C L Q K PP' C' Q' : Type}
    (l : LeafK PP N E M C L Q K) (e : ProgramBuilder.Edge M PP PP' C Q C' Q')
    (ctx0 : Codec.Bytes M → Event → C' → C)
    (hctx : ∀ cd evt q ctx, e.ctx cd evt q ctx = ctx0 cd evt ctx) :
    LeafK PP' N E M C' L Q' (K1L K M N) :=
  { leaf := ProgramBuilder.fold1 ⟨l.leaf, e⟩,
    c := fold1NoQLazyC l.c e ctx0,
    ok := by
      refine ⟨fun cd n i => ?_, fun cd n inp => ?_, fun cd n inp => ?_⟩
      · simp only [fold1NoQLazyC, ProgramBuilder.fold1,
          ProgramQuery.instantiateInterface, l.ok.iface]
      · rw [fold1_handle, hctx]
        simp only [fold1NoQLazyC]
        exact l.ok.handle cd n _
      · rw [fold1_handle, hctx]
        simp only [fold1NoQLazyC]
        exact l.ok.cached cd n _ }

def fold1LazyC {N E M C L Q K C' Q' PP PP' : Type}
    (c : Compiled N E M C L Q K) (e : ProgramBuilder.Edge M PP PP' C Q C' Q') :
    Compiled N E M C' L Q' (K1L K M N) :=
  { q := fun cd n i => { k := c.q cd n i, cd := cd, evt := i.evt, n := n },
    qOf := fun k => e.qy k.cd k.evt (c.qOf k.k),
    h := fun cd n inp ok =>
      let k := match ok with
        | some k => k.k
        | none => c.q cd n (qin inp)
      c.h cd n (withCtx inp (e.ctx cd inp.evt (c.qOf k) inp.ctx)) (some k) }

def fold1LazyK {PP N E M C L Q K PP' C' Q' : Type} (l : LeafK PP N E M C L Q K)
    (e : ProgramBuilder.Edge M PP PP' C Q C' Q') :
    LeafK PP' N E M C' L Q' (K1L K M N) :=
  { leaf := ProgramBuilder.fold1 ⟨l.leaf, e⟩,
    c := fold1LazyC l.c e,
    ok := by
      refine ⟨fun cd n i => ?_, fun cd n inp => ?_, fun cd n inp => ?_⟩
      · simp only [fold1LazyC, ProgramBuilder.fold1,
          ProgramQuery.instantiateInterface, l.ok.iface]
      · rw [fold1_handle]
        simp only [fold1LazyC]
        rw [l.ok.iface]
        exact l.ok.cached cd n _
      · rw [fold1_handle]
        simp only [fold1LazyC]
        rw [l.ok.iface]
        exact l.ok.cached cd n _ }

structure K3 (Q M1 M2 M3 : Type) where
  q : Q
  c1 : Codec.Bytes M1
  c2 : Codec.Bytes M2
  c3 : Codec.Bytes M3

@[inline]
def run3 {N1 N2 N3 E M1 M2 M3 C1 C2 C3 L : Type}
    (handle1 : Codec.Bytes M1 → Runtime.Handler N1 E C1 L)
    (handle2 : Codec.Bytes M2 → Runtime.Handler N2 E C2 L)
    (handle3 : Codec.Bytes M3 → Runtime.Handler N3 E C3 L)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (c1 : Codec.Bytes M1) (c2 : Codec.Bytes M2) (c3 : Codec.Bytes M3)
    (node : (N1 × N2) × N3)
    (input : Runtime.Input E (JoinProgram3.X3 C1 C2 C3) L) :
    ((N1 × N2) × N3) × E :=
  let run (e1 e2 e3 : Runtime.Event) :=
    let r1 := handle1 c1 node.1.1
      { sys := input.sys, env := input.env, ctx := input.ctx.pp, evt := e1 }
    let r2 := handle2 c2 node.1.2
      { sys := input.sys, env := r1.2, ctx := input.ctx.p, evt := e2 }
    let r3 := handle3 c3 node.2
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

theorem run3_eq {N1 N2 N3 E M1 M2 M3 C1 C2 C3 L : Type}
    (handle1 : Codec.Bytes M1 → Runtime.Handler N1 E C1 L)
    (handle2 : Codec.Bytes M2 → Runtime.Handler N2 E C2 L)
    (handle3 : Codec.Bytes M3 → Runtime.Handler N3 E C3 L)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) :
    run3 handle1 handle2 handle3 codec (SumCodec3.codec1 codec)
        (SumCodec3.codec2 codec) (SumCodec3.codec3 codec) =
      ProgramBuilderSum3.handle3 handle1 handle2 handle3 codec := by
  rw [ProgramBuilderSum3.handle3_eq_impl]
  rfl

def fold3C {PP1 N1 M1 C1 Q1 PP2 N2 M2 C2 Q2 PP3 N3 M3 C3 Q3 E L : Type}
    (l1 : ProgramBuilder.Leaf PP1 N1 E M1 C1 L Q1)
    (l2 : ProgramBuilder.Leaf PP2 N2 E M2 C2 L Q2)
    (l3 : ProgramBuilder.Leaf PP3 N3 E M3 C3 L Q3) :
    Compiled ((N1 × N2) × N3) E (JoinProgram3.U3 M1 M2 M3)
      (JoinProgram3.X3 C1 C2 C3) L (JoinProgram3.X3 Q1 Q2 Q3)
      (K3 (JoinProgram3.X3 Q1 Q2 Q3) M1 M2 M3) :=
  { q := fun cd n i =>
      let c1 := SumCodec3.codec1 cd
      let c2 := SumCodec3.codec2 cd
      let c3 := SumCodec3.codec3 cd
      { q := { pp := l1.iface c1 n.1.1 i, p := l2.iface c2 n.1.2 i,
               c := l3.iface c3 n.2 i },
        c1 := c1, c2 := c2, c3 := c3 },
    qOf := K3.q,
    h := fun cd n inp ok =>
      match ok with
      | some k => run3 l1.handle l2.handle l3.handle cd k.c1 k.c2 k.c3 n inp
      | none => run3 l1.handle l2.handle l3.handle cd (SumCodec3.codec1 cd)
          (SumCodec3.codec2 cd) (SumCodec3.codec3 cd) n inp }

def fold3K {PP1 N1 M1 C1 Q1 PP2 N2 M2 C2 Q2 PP3 N3 M3 C3 Q3 E L : Type}
    (l1 : ProgramBuilder.Leaf PP1 N1 E M1 C1 L Q1)
    (l2 : ProgramBuilder.Leaf PP2 N2 E M2 C2 L Q2)
    (l3 : ProgramBuilder.Leaf PP3 N3 E M3 C3 L Q3) :
    LeafK ((PP1 × PP2) × PP3) ((N1 × N2) × N3) E (JoinProgram3.U3 M1 M2 M3)
      (JoinProgram3.X3 C1 C2 C3) L (JoinProgram3.X3 Q1 Q2 Q3)
      (K3 (JoinProgram3.X3 Q1 Q2 Q3) M1 M2 M3) :=
  { leaf := ProgramBuilderSum3.fold3 ⟨l1, l2, l3⟩,
    c := fold3C l1 l2 l3,
    ok := by
      refine ⟨fun cd n i => rfl, fun cd n inp => ?_, fun cd n inp => ?_⟩
      · simp only [fold3C, ProgramBuilderSum3.fold3]
        rw [run3_eq]
      · simp only [fold3C, ProgramBuilderSum3.fold3]
        rw [run3_eq] }

structure K2 (A B M1 M2 : Type) where
  k1 : A
  k2 : B
  c1 : Codec.Bytes M1
  c2 : Codec.Bytes M2

def mk2 {N1 N2 E M1 M2 C1 C2 L Q1 Q2 K1 K2' : Type}
    (a : Compiled N1 E M1 C1 L Q1 K1) (b : Compiled N2 E M2 C2 L Q2 K2')
    (c1 : Codec.Bytes M1) (c2 : Codec.Bytes M2) (n : N1 × N2)
    (i : ProgramQuery.Input L) : K2 K1 K2' M1 M2 :=
  { k1 := a.q c1 n.1 i, k2 := b.q c2 n.2 i, c1 := c1, c2 := c2 }

@[inline]
def go2 {N1 N2 E M1 M2 C1 C2 L K1 K2' : Type}
    (h1 : Codec.Bytes M1 → N1 → Runtime.Input E C1 L → Option K1 → N1 × E)
    (h2 : Codec.Bytes M2 → N2 → Runtime.Input E C2 L → Option K2' → N2 × E)
    (c1 : Codec.Bytes M1) (c2 : Codec.Bytes M2) (e1 e2 : Event)
    (o1 : Option K1) (o2 : Option K2') (node : N1 × N2)
    (input : Runtime.Input E (JoinProgram2Sum.X2 C1 C2) L) : (N1 × N2) × E :=
  let r1 := h1 c1 node.1 ⟨input.sys, input.env, input.ctx.first, e1⟩ o1
  let r2 := h2 c2 node.2 ⟨input.sys, r1.2, input.ctx.second, e2⟩ o2
  ((r1.1, r2.1), r2.2)

@[inline]
def fold2C {N1 N2 E M1 M2 C1 C2 L Q1 Q2 K1 K2' : Type}
    (a : Compiled N1 E M1 C1 L Q1 K1) (b : Compiled N2 E M2 C2 L Q2 K2') :
    Compiled (N1 × N2) E (JoinProgram2Sum.U2 M1 M2) (JoinProgram2Sum.X2 C1 C2)
      L (JoinProgram2Sum.X2 Q1 Q2) (K2 K1 K2' M1 M2) :=
  { q := fun cd n i =>
      match i.evt with
      | .message msg _ =>
        let u := cd.dec msg
        mk2 a b (SumCodec2.spec1 cd msg
            (match u with | some (.first v) => some v | _ => none))
          (SumCodec2.spec2 cd msg
            (match u with | some (.second v) => some v | _ => none)) n i
      | _ => mk2 a b (SumCodec2.codec1 cd) (SumCodec2.codec2 cd) n i,
    qOf := fun k => { first := a.qOf k.k1, second := b.qOf k.k2 },
    h := fun cd n inp ok =>
      match inp.evt with
      | .message msg _ =>
        match cd.dec msg with
        | some (.first v) =>
          match ok with
          | some k => go2 a.h b.h k.c1 k.c2 inp.evt .interrupt (some k.k1) none
              n inp
          | none => go2 a.h b.h (SumCodec2.spec1 cd msg (some v))
              (SumCodec2.codec2 cd) inp.evt .interrupt none none n inp
        | some (.second v) =>
          match ok with
          | some k => go2 a.h b.h k.c1 k.c2 .interrupt inp.evt none (some k.k2)
              n inp
          | none => go2 a.h b.h (SumCodec2.codec1 cd)
              (SumCodec2.spec2 cd msg (some v))
              .interrupt inp.evt none none n inp
        | none =>
          match ok with
          | some k => go2 a.h b.h k.c1 k.c2 .interrupt .interrupt
              none none n inp
          | none => go2 a.h b.h (SumCodec2.codec1 cd) (SumCodec2.codec2 cd)
              .interrupt .interrupt none none n inp
      | _ =>
        match ok with
        | some k => go2 a.h b.h k.c1 k.c2 inp.evt inp.evt (some k.k1)
            (some k.k2) n inp
        | none => go2 a.h b.h (SumCodec2.codec1 cd) (SumCodec2.codec2 cd)
            inp.evt inp.evt none none n inp }

theorem fold2C_k2 {N1 N2 E M1 M2 C1 C2 L Q1 Q2 K1 K2' : Type}
    (a : Compiled N1 E M1 C1 L Q1 K1) (b : Compiled N2 E M2 C2 L Q2 K2')
    (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (n : N1 × N2)
    (i : ProgramQuery.Input L) :
    ∃ c2, ((fold2C a b).q cd n i).k2 = b.q c2 n.2 i := by
  simp only [fold2C]
  split <;> exact ⟨_, rfl⟩

theorem fold2C_k1 {N1 N2 E M1 M2 C1 C2 L Q1 Q2 K1 K2' : Type}
    (a : Compiled N1 E M1 C1 L Q1 K1) (b : Compiled N2 E M2 C2 L Q2 K2')
    (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (n : N1 × N2)
    (i : ProgramQuery.Input L) :
    ∃ c1, ((fold2C a b).q cd n i).k1 = a.q c1 n.1 i := by
  simp only [fold2C]
  split <;> exact ⟨_, rfl⟩

theorem codec1_dec_first {M1 M2 : Type}
    (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (msg : Runtime.Message)
    (v : M1) (h : cd.dec msg = some (.first v)) :
    (SumCodec2.codec1 cd).dec msg = some v := by
  simp [SumCodec2.codec1, SumCodec2.decode1, h]

theorem codec2_dec_first {M1 M2 : Type}
    (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (msg : Runtime.Message)
    (v : M1) (h : cd.dec msg = some (.first v)) :
    (SumCodec2.codec2 cd).dec msg = none := by
  simp [SumCodec2.codec2, SumCodec2.decode2, h]

theorem codec1_dec_second {M1 M2 : Type}
    (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (msg : Runtime.Message)
    (v : M2) (h : cd.dec msg = some (.second v)) :
    (SumCodec2.codec1 cd).dec msg = none := by
  simp [SumCodec2.codec1, SumCodec2.decode1, h]

theorem codec2_dec_second {M1 M2 : Type}
    (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (msg : Runtime.Message)
    (v : M2) (h : cd.dec msg = some (.second v)) :
    (SumCodec2.codec2 cd).dec msg = some v := by
  simp [SumCodec2.codec2, SumCodec2.decode2, h]

theorem codec1_dec_none {M1 M2 : Type}
    (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (msg : Runtime.Message)
    (h : cd.dec msg = none) : (SumCodec2.codec1 cd).dec msg = none := by
  simp [SumCodec2.codec1, SumCodec2.decode1, h]

theorem codec2_dec_none {M1 M2 : Type}
    (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (msg : Runtime.Message)
    (h : cd.dec msg = none) : (SumCodec2.codec2 cd).dec msg = none := by
  simp [SumCodec2.codec2, SumCodec2.decode2, h]

theorem cached' {PP N E M C L Q K : Type} (l : LeafK PP N E M C L Q K)
    (cd : Codec.Bytes M) (n : N) (sys : Runtime.Procedures E L) (env : E)
    (ctx : C) (evt : Event) : l.c.h cd n ⟨sys, env, ctx, evt⟩
        (some (l.c.q cd n ⟨⟨sys.sign, sys.verify, sys.hash⟩, evt⟩)) =
      l.leaf.handle cd n ⟨sys, env, ctx, evt⟩ :=
  l.ok.cached cd n _

theorem handle' {PP N E M C L Q K : Type} (l : LeafK PP N E M C L Q K)
    (cd : Codec.Bytes M) (n : N) (inp : Runtime.Input E C L) :
    l.c.h cd n inp none = l.leaf.handle cd n inp :=
  l.ok.handle cd n inp

def fold2K {PP1 N1 E M1 C1 L Q1 K1 PP2 N2 M2 C2 Q2 K2' : Type}
    (a : LeafK PP1 N1 E M1 C1 L Q1 K1) (b : LeafK PP2 N2 E M2 C2 L Q2 K2') :
    LeafK (PP1 × PP2) (N1 × N2) E (JoinProgram2Sum.U2 M1 M2)
      (JoinProgram2Sum.X2 C1 C2) L (JoinProgram2Sum.X2 Q1 Q2)
      (K2 K1 K2' M1 M2) :=
  { leaf := ProgramBuilderSum2.fold2 ⟨a.leaf, b.leaf⟩,
    c := fold2C a.c b.c,
    ok := by
      refine ⟨fun cd n i => ?_, fun cd n inp => ?_, fun cd n inp => ?_⟩
      · obtain ⟨sys, evt⟩ := i
        simp only [ProgramBuilderSum2.fold2, ProgramBuilderSum2.interface2]
        cases evt with
        | message msg sigs =>
          simp only [fold2C, mk2, a.ok.iface, b.ok.iface, SumCodec2.spec1_eq,
            SumCodec2.spec2_eq]
          congr 2 <;> apply ProgramBuilder.specOf_eq <;>
            simp only [SumCodec2.codec1, SumCodec2.codec2, SumCodec2.decode1,
              SumCodec2.decode2] <;>
            rcases cd.dec msg with _ | (_ | _) <;> rfl
        | interrupt => simp only [fold2C, mk2, a.ok.iface, b.ok.iface,
                        SumCodec2.spec1_eq,
            SumCodec2.spec2_eq]
        | timeout t => simp only [fold2C, mk2, a.ok.iface, b.ok.iface,
                        SumCodec2.spec1_eq,
            SumCodec2.spec2_eq]
      all_goals
        obtain ⟨sys, env, ctx, evt⟩ := inp
        simp only [ProgramBuilderSum2.fold2, ProgramBuilderSum2.handle2]
        cases evt with
        | message msg sigs =>
          cases hd : cd.dec msg with
          | none =>
            simp only [fold2C, mk2, go2, hd, qin, SumCodec2.spec1_eq,
              SumCodec2.spec2_eq, ProgramBuilderSum2.eventFor,
              handle', ProgramBuilder.specOf_eq _ _ _
                (codec1_dec_none cd msg hd),
              ProgramBuilder.specOf_eq _ _ _ (codec2_dec_none cd msg hd)]
          | some u =>
            cases u with
            | first v =>
              simp only [fold2C, mk2, go2, hd, qin, SumCodec2.spec1_eq,
              SumCodec2.spec2_eq, ProgramBuilderSum2.eventFor,
                ProgramBuilderSum2.tagOf, handle', cached',
                ProgramBuilder.specOf_eq _ _ _ (codec1_dec_first cd msg v hd),
                ProgramBuilder.specOf_eq _ _ _ (codec2_dec_first cd msg v hd)]
              simp
            | second v =>
              simp only [fold2C, mk2, go2, hd, qin, SumCodec2.spec1_eq,
              SumCodec2.spec2_eq, ProgramBuilderSum2.eventFor,
                ProgramBuilderSum2.tagOf, handle', cached',
                ProgramBuilder.specOf_eq _ _ _ (codec1_dec_second cd msg v hd),
                ProgramBuilder.specOf_eq _ _ _ (codec2_dec_second cd msg v hd)]
              simp
        | interrupt =>
          simp only [fold2C, mk2, go2, qin, ProgramBuilderSum2.eventFor,
            handle', cached']
        | timeout t =>
          simp only [fold2C, mk2, go2, qin, ProgramBuilderSum2.eventFor,
            handle', cached'] }

inductive KN (Q K M : Type) where
  | plain (q : ProgramBuilder.NatQuery Q)
  | routed (q : ProgramBuilder.NatQuery Q) (km : Nat × M) (k : K)
      (c : Codec.Bytes M)

def KN.query {Q K M : Type} : KN Q K M → ProgramBuilder.NatQuery Q
  | .plain q => q
  | .routed q _ _ _ => q

def KN.kd {Q K M : Type} : KN Q K M → Option (Nat × M)
  | .plain _ => none
  | .routed _ km _ _ => some km

def elemNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: l => y == x || elemNat x l

theorem elemNat_iff (x : Nat) (l : List Nat) : elemNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [elemNat]
  | cons y l ih =>
    simp only [elemNat, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def nodupNat : List Nat → Bool
  | [] => true
  | x :: l => !elemNat x l && nodupNat l

theorem nodupNat_iff (l : List Nat) : nodupNat l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupNat]
  | cons x l ih =>
    rw [List.nodup_cons, ← ih, ← elemNat_iff]
    simp only [nodupNat]
    cases elemNat x l <;> cases nodupNat l <;> simp

theorem length_eq_card_iff (l : List Nat) :
    l.length = (JoinProgram.setOf_ l).card ↔ l.Nodup := by
  show l.length = l.toFinset.card ↔ _
  rw [List.card_toFinset]
  have h := Multiset.dedup_card_eq_card_iff_nodup (m := (l : Multiset Nat))
  simp only [Multiset.coe_dedup, Multiset.coe_card, Multiset.coe_nodup] at h
  rw [eq_comm]
  exact h

def handleIterNatD {M Node : Type} (kd : Option (Nat × M)) (iter0 : List Nat)
    (nodes : Dafny.Map Nat Node) (evt : Event) : List Nat :=
  let iter := if nodupNat iter0 then iter0 else []
  match evt with
  | .timeout _ =>
    if JoinProgram.setOf_ iter ≠ nodes.keys then
      ProgramBuilder.descKeys nodes.keys
    else iter
  | .message _ _ =>
    match kd with
    | some km => if elemNat km.1 iter then iter else km.1 :: iter
    | none => iter
  | .interrupt => iter

theorem handleIterNatD_eq {M Node : Type}
    (dec : Runtime.Message → Option (Nat × M)) (iter0 : List Nat)
    (nodes : Dafny.Map Nat Node) (evt : Event) :
    handleIterNatD (ProgramBuilder.evtDecode dec evt) iter0 nodes evt =
      ProgramBuilder.handleIterNat dec iter0 nodes evt := by
  have hi : (if nodupNat iter0 then iter0 else []) =
      (if iter0.length = (JoinProgram.setOf_ iter0).card then iter0
        else []) := by
    by_cases h : iter0.Nodup
    · rw [ite_eq_left ((nodupNat_iff _).2 h),
          ite_eq_left ((length_eq_card_iff _).2 h)]
    · have h1 : nodupNat iter0 = false := by
        cases hn : nodupNat iter0
        · rfl
        · exact absurd ((nodupNat_iff _).1 hn) h
      rw [h1, ite_eq_right ((length_eq_card_iff _).not.2 h)]
      rfl
  cases evt with
  | timeout t =>
    simp only [handleIterNatD, ProgramBuilder.handleIterNat]
    rw [hi]
  | interrupt =>
    simp only [handleIterNatD, ProgramBuilder.handleIterNat,
      JoinProgram.handleIter]
    rw [hi]
  | message msg sigs =>
    simp only [handleIterNatD, ProgramBuilder.handleIterNat,
      JoinProgram.handleIter, ProgramBuilder.evtDecode]
    rw [hi]
    cases dec msg with
    | none => rfl
    | some km =>
      simp only [List.singleton_append]
      by_cases hm : km.1 ∈ (if iter0.length = (JoinProgram.setOf_ iter0).card
          then iter0 else [])
      · rw [ite_eq_left ((elemNat_iff _ _).2 hm), ite_eq_right (not_not.2 hm)]
      · have h1 : elemNat km.1 (if iter0.length =
            (JoinProgram.setOf_ iter0).card then iter0 else []) = false := by
          cases hn : elemNat km.1 _
          · rfl
          · exact absurd ((elemNat_iff _ _).1 hn) hm
        rw [h1, ite_eq_left hm]
        rfl

def natFn {MPP PP M N L Q : Type} (pgen : Nat → MPP → PP) (init : PP → N)
    (iface : Codec.Bytes M → N → ProgramQuery.Input L → Q)
    (codec : Codec.Bytes (Nat × M)) (node : JoinProgram.MapNode MPP Nat N)
    (input : ProgramQuery.Input L) (kd : Option (Nat × M)) (key : Nat) : Q :=
  let ce := ProgramBuilder.keyCodec codec input.evt kd key
  let nodek := match node.kmap.getNat key with
    | some n => n
    | none => init (pgen key node.params)
  iface ce.1 nodek { sys := input.sys, evt := ce.2 }

theorem natInterface_fn {MPP PP M N L Q : Type} (pgen : Nat → MPP → PP)
    (init : PP → N) (iface : Codec.Bytes M → N → ProgramQuery.Input L → Q)
    (codec : Codec.Bytes (Nat × M)) (node : JoinProgram.MapNode MPP Nat N)
    (input : ProgramQuery.Input L) :
    ProgramBuilder.natInterface pgen init iface codec node input =
      { fn := natFn pgen init iface codec node input
          (ProgramBuilder.evtDecode codec.dec input.evt), dummy := 0 } := by
  rw [ProgramBuilder.natInterface_eq_impl]
  rfl

def stepKey {PP MPP N E M C L Q K : Type} (c : Compiled N E M C L Q K)
    (init : PP → N) (empty : PP → N → Bool) (pre : N → Bool) (mparams : MPP)
    (pgen : Nat → MPP → PP) (sys : Runtime.Procedures E L) (kctx : Nat → C)
    (cdk : Codec.Bytes M) (evtk : Event) (ok : Option K)
    (nodes : Dafny.Map Nat N) (env : E) (key : Nat) : Dafny.Map Nat N × E :=
  let input : Runtime.Input E C L := ⟨sys, env, kctx key, evtk⟩
  ProgramBuilder.mapAlterNat nodes key (fun o =>
    let node := match o with
      | some n => n
      | none => init (pgen key mparams)
    let r := c.h cdk node input ok
    (if pre r.1 && empty (pgen key mparams) r.1 then none else some r.1, r.2))

def handleKeyNatK {PP MPP N E M C L Q K : Type} (c : Compiled N E M C L Q K)
    (init : PP → N) (empty : PP → N → Bool) (pre : N → Bool) (mparams : MPP)
    (pgen : Nat → MPP → PP) (sys : Runtime.Procedures E L) (kctx : Nat → C)
    (evt : Event) (kd : Option (Nat × M)) (codec : Codec.Bytes (Nat × M)) :
    Option (KN Q K M) → Dafny.Map Nat N → E → List Nat → Dafny.Map Nat N × E
  | _, nodes, env, [] => (nodes, env)
  | ok, nodes, env, key :: rest =>
    match ok with
    | some (.routed _ (rkey, _) k cdk) =>
      if key == rkey then
        let r := stepKey c init empty pre mparams pgen sys kctx cdk evt (some k)
          nodes env key
        handleKeyNatK c init empty pre mparams pgen sys kctx evt
          kd codec none r.1 r.2 rest
      else
        let ce := ProgramBuilder.keyCodec codec evt kd key
        let r := stepKey c init empty pre mparams pgen sys kctx ce.1 ce.2 none
          nodes env key
        handleKeyNatK c init empty pre mparams pgen sys kctx evt kd codec ok r.1
          r.2 rest
    | _ =>
      let ce := ProgramBuilder.keyCodec codec evt kd key
      let r := stepKey c init empty pre mparams pgen sys kctx ce.1 ce.2 none
        nodes env key
      handleKeyNatK c init empty pre mparams pgen sys kctx evt kd
        codec ok r.1 r.2 rest

def stepKeyD {PP MPP N E M C L Q K : Type} (c : Compiled N E M C L Q K)
    (init : PP → N) (empty : PP → N → Bool) (pre : N → Bool) (mparams : MPP)
    (pgen : Nat → MPP → PP) (sys : Runtime.Procedures E L) (kctx : Nat → C)
    (cdk : Codec.Bytes M) (evtk : Event) (ok : Option K)
    (nodes : Dafny.DescMap Nat N) (env : E) (key : Nat) :
    Dafny.DescMap Nat N × E :=
  let input : Runtime.Input E C L := ⟨sys, env, kctx key, evtk⟩
  nodes.alterNat key (fun o =>
    let node := match o with
      | some n => n
      | none => init (pgen key mparams)
    let r := c.h cdk node input ok
    (if pre r.1 && empty (pgen key mparams) r.1 then none else some r.1, r.2))

def handleKeyNatKD {PP MPP N E M C L Q K : Type} (c : Compiled N E M C L Q K)
    (init : PP → N) (empty : PP → N → Bool) (pre : N → Bool) (mparams : MPP)
    (pgen : Nat → MPP → PP) (sys : Runtime.Procedures E L) (kctx : Nat → C)
    (evt : Event) (kd : Option (Nat × M)) (codec : Codec.Bytes (Nat × M)) :
    Option (KN Q K M) → Dafny.DescMap Nat N → E → List Nat →
      Dafny.DescMap Nat N × E
  | _, nodes, env, [] => (nodes, env)
  | ok, nodes, env, key :: rest =>
    match ok with
    | some (.routed _ (rkey, _) k cdk) =>
      if key == rkey then
        let r := stepKeyD c init empty pre mparams pgen sys kctx cdk evt
          (some k) nodes env key
        handleKeyNatKD c init empty pre mparams pgen sys kctx evt
          kd codec none r.1 r.2 rest
      else
        let ce := ProgramBuilder.keyCodec codec evt kd key
        let r := stepKeyD c init empty pre mparams pgen sys kctx ce.1 ce.2 none
          nodes env key
        handleKeyNatKD c init empty pre mparams pgen sys kctx evt kd codec ok
          r.1 r.2 rest
    | _ =>
      let ce := ProgramBuilder.keyCodec codec evt kd key
      let r := stepKeyD c init empty pre mparams pgen sys kctx ce.1 ce.2 none
        nodes env key
      handleKeyNatKD c init empty pre mparams pgen sys kctx evt kd
        codec ok r.1 r.2 rest

theorem stepKeyD_eq {PP MPP N E M C L Q K : Type} (c : Compiled N E M C L Q K)
    (init : PP → N) (empty : PP → N → Bool) (pre : N → Bool) (mparams : MPP)
    (pgen : Nat → MPP → PP) (sys : Runtime.Procedures E L) (kctx : Nat → C)
    (cdk : Codec.Bytes M) (evtk : Event) (ok : Option K)
    (nodes : Dafny.DescMap Nat N) (env : E) (key : Nat) :
    ((stepKeyD c init empty pre mparams pgen sys kctx cdk evtk ok nodes env
        key).1.toMap,
      (stepKeyD c init empty pre mparams pgen sys kctx cdk evtk ok nodes env
        key).2) =
      stepKey c init empty pre mparams pgen sys kctx cdk evtk ok nodes.toMap env
        key :=
  ProgramBuilder.alterNat_eq_mapAlterNat _ _ _

theorem handleKeyNatKD_eq {PP MPP N E M C L Q K : Type}
    (c : Compiled N E M C L Q K) (init : PP → N) (empty : PP → N → Bool)
    (pre : N → Bool) (mparams : MPP) (pgen : Nat → MPP → PP)
    (sys : Runtime.Procedures E L) (kctx : Nat → C) (evt : Event)
    (kd : Option (Nat × M)) (codec : Codec.Bytes (Nat × M)) (iter : List Nat) :
    ∀ (ok : Option (KN Q K M)) (nodes : Dafny.DescMap Nat N) (env : E),
      handleKeyNatKD c init empty pre mparams pgen sys kctx evt kd codec ok
          nodes env iter =
        let r := handleKeyNatK c init empty pre mparams pgen sys kctx evt kd
          codec ok nodes.toMap env iter
        (Dafny.DescMap.ofMap r.1, r.2) := by
  induction iter with
  | nil => intro ok nodes env; simp [handleKeyNatKD, handleKeyNatK]
  | cons key rest ih =>
    intro ok nodes env
    have hs := fun cdk evtk o =>
      stepKeyD_eq c init empty pre mparams pgen sys kctx cdk evtk o nodes env key
    match ok with
    | some (.routed q (rkey, m) k cdk) =>
      simp only [handleKeyNatKD, handleKeyNatK]
      split
      · rw [ih, ← hs]
      · rw [ih, ← hs]
    | some (.plain q) =>
      simp only [handleKeyNatKD, handleKeyNatK]
      rw [ih, ← hs]
    | none =>
      simp only [handleKeyNatKD, handleKeyNatK]
      rw [ih, ← hs]

def CacheInv {PP MPP N E M C L Q K : Type} (c : Compiled N E M C L Q K)
    (init : PP → N) (mparams : MPP) (pgen : Nat → MPP → PP)
    (sys : Runtime.Procedures E L) (evt : Event) (kd : Option (Nat × M))
    (codec : Codec.Bytes (Nat × M)) (nodes0 : Dafny.Map Nat N)
    (ok : Option (KN Q K M)) (nodes : Dafny.Map Nat N) : Prop :=
  ∀ q rkey m k cdk, ok = some (.routed q (rkey, m) k cdk) →
    cdk = (ProgramBuilder.keyCodec codec evt kd rkey).1 ∧
    (ProgramBuilder.keyCodec codec evt kd rkey).2 = evt ∧
    k = c.q cdk (match ProgramBuilder.mapGetNat nodes0 rkey with
        | some n => n
        | none => init (pgen rkey mparams)) ⟨⟨sys.sign, sys.verify, sys.hash⟩, evt⟩ ∧
    nodes.get? rkey = nodes0.get? rkey

theorem mapAlterNat_get?_ne {V α : Type} (m : Dafny.Map Nat V) (k k' : Nat)
    (f : Option V → Option V × α) (h : k' ≠ k) :
    (ProgramBuilder.mapAlterNat m k f).1.get? k' = m.get? k' := by
  rw [ProgramBuilder.mapAlterNat_eq]
  split
  · exact Dafny.Map.get?_insert_of_ne _ _ _ _ h
  · exact Dafny.Map.get?_erase_of_ne _ _ _ h

theorem handleKeyNatK_eq {PP MPP N E M C L Q K : Type}
    (l : ProgramBuilder.Leaf PP N E M C L Q) (c : Compiled N E M C L Q K)
    (hc : Agrees l c) (pre : N → Bool)
    (hpre : ∀ p n, l.empty p n = true → pre n = true) (mparams : MPP)
    (pgen : Nat → MPP → PP)
    (sys : Runtime.Procedures E L) (kctx : Nat → C) (evt : Event)
    (kd : Option (Nat × M)) (codec : Codec.Bytes (Nat × M))
    (nodes0 : Dafny.Map Nat N) (iter : List Nat) :
    ∀ (ok : Option (KN Q K M)) (nodes : Dafny.Map Nat N) (env : E),
      CacheInv c l.init mparams pgen sys evt kd codec nodes0 ok nodes →
      handleKeyNatK c l.init l.empty pre mparams pgen sys kctx evt kd codec ok
          nodes env iter =
        ProgramBuilder.handleKeyNat ⟨l.init, l.empty, l.handle⟩ mparams pgen sys
          kctx evt kd nodes0 nodes env codec iter := by
  have hplain : ∀ (nodes : Dafny.Map Nat N) (env : E) (key : Nat),
      stepKey c l.init l.empty pre mparams pgen sys kctx
          (ProgramBuilder.keyCodec codec evt kd key).1
          (ProgramBuilder.keyCodec codec evt kd key).2 none nodes env key =
        ProgramBuilder.mapAlterNat nodes key (fun o =>
          let node := match o with
            | some n => n
            | none => (ProgramCodec.program ⟨l.init, l.empty, l.handle⟩
                (ProgramBuilder.keyCodec codec evt kd key).1).init
                  (pgen key mparams)
          let (node', env') := (ProgramCodec.program ⟨l.init, l.empty, l.handle⟩
              (ProgramBuilder.keyCodec codec evt kd key).1).handle node
            { sys := sys, env := env, ctx := kctx key,
              evt := (ProgramBuilder.keyCodec codec evt kd key).2 }
          (if l.empty (pgen key mparams) node' then none else some node',
            env')) := by
    intro nodes env key
    have hp : ∀ n, (pre n && l.empty (pgen key mparams) n) =
        l.empty (pgen key mparams) n := by
      intro n
      cases he : l.empty (pgen key mparams) n
      · simp
      · simp [hpre _ _ he]
    simp only [stepKey, hc.handle, ProgramCodec.program, hp]
    rfl
  have hcons : ∀ (nodes : Dafny.Map Nat N) (env : E) (key : Nat)
      (rest : List Nat),
      ProgramBuilder.handleKeyNat ⟨l.init, l.empty, l.handle⟩ mparams pgen sys
          kctx evt kd nodes0 nodes env codec (key :: rest) =
        ProgramBuilder.handleKeyNat ⟨l.init, l.empty, l.handle⟩ mparams pgen
          sys kctx evt kd nodes0
          (stepKey c l.init l.empty pre mparams pgen sys kctx
            (ProgramBuilder.keyCodec codec evt kd key).1
            (ProgramBuilder.keyCodec codec evt kd key).2 none nodes env key).1
          (stepKey c l.init l.empty pre mparams pgen sys kctx
            (ProgramBuilder.keyCodec codec evt kd key).1
            (ProgramBuilder.keyCodec codec evt kd key).2 none nodes env
              key).2 codec rest := by
    intro nodes env key rest
    rw [hplain]
    rfl
  have hget : ∀ (nodes : Dafny.Map Nat N) (env : E) (cdk : Codec.Bytes M)
      (evtk : Event) (o : Option K) (key k' : Nat), k' ≠ key →
      (stepKey c l.init l.empty pre mparams pgen sys kctx cdk evtk o nodes env
          key).1.get? k' = nodes.get? k' := by
    intro nodes env cdk evtk o key k' h
    exact mapAlterNat_get?_ne _ _ _ _ h
  induction iter with
  | nil => intro ok nodes env _; rfl
  | cons key rest ih =>
    intro ok nodes env hinv
    rw [hcons]
    have hrest : ∀ ok', CacheInv c l.init mparams pgen sys evt kd codec nodes0
        ok' nodes → (∀ q rkey m k cdk,
          ok' = some (.routed q (rkey, m) k cdk) → key ≠ rkey) →
        handleKeyNatK c l.init l.empty pre mparams pgen sys kctx
          evt kd codec ok'
          (stepKey c l.init l.empty pre mparams pgen sys kctx
            (ProgramBuilder.keyCodec codec evt kd key).1
            (ProgramBuilder.keyCodec codec evt kd key).2 none nodes env key).1
          (stepKey c l.init l.empty pre mparams pgen sys kctx
            (ProgramBuilder.keyCodec codec evt kd key).1
            (ProgramBuilder.keyCodec codec evt kd key).2 none nodes env
              key).2 rest =
        ProgramBuilder.handleKeyNat ⟨l.init, l.empty, l.handle⟩ mparams pgen
          sys kctx evt kd nodes0
          (stepKey c l.init l.empty pre mparams pgen sys kctx
            (ProgramBuilder.keyCodec codec evt kd key).1
            (ProgramBuilder.keyCodec codec evt kd key).2 none nodes env key).1
          (stepKey c l.init l.empty pre mparams pgen sys kctx
            (ProgramBuilder.keyCodec codec evt kd key).1
            (ProgramBuilder.keyCodec codec evt kd key).2 none nodes env
              key).2 codec rest := by
      intro ok' hinv' hk
      apply ih
      intro q rkey m k cdk hok
      obtain ⟨h1, h2, h3, h4⟩ := hinv' q rkey m k cdk hok
      refine ⟨h1, h2, h3, ?_⟩
      rw [hget _ _ _ _ _ _ _ (fun he => hk q rkey m k cdk hok he.symm), h4]
    match ok, hinv with
    | some (.routed q (rkey, m) k cdk), hinv =>
      simp only [handleKeyNatK]
      by_cases hkr : key = rkey
      · subst hkr
        simp only [beq_self_eq_true, ite_true]
        obtain ⟨h1, h2, h3, h4⟩ := hinv q key m k cdk rfl
        have hstep : stepKey c l.init l.empty pre mparams pgen sys kctx cdk evt
            (some k) nodes env key =
          stepKey c l.init l.empty pre mparams pgen sys kctx
            (ProgramBuilder.keyCodec codec evt kd key).1
            (ProgramBuilder.keyCodec codec evt kd key).2 none
              nodes env key := by
          simp only [stepKey, ProgramBuilder.mapAlterNat_eq]
          rw [h4, ← ProgramBuilder.mapGetNat_eq, h3, h2, ← h1]
          have hq :=
              hc.cached cdk (match ProgramBuilder.mapGetNat nodes0 key with
              | some n => n
              | none => l.init (pgen key mparams))
            ⟨sys, env, kctx key, evt⟩
          simp only [qin] at hq
          rw [hq, hc.handle]
        rw [hstep]
        apply ih
        intro q' rkey' m' k' cdk' hok
        cases hok
      · have hb : (key == rkey) = false := by simpa using hkr
        simp only [hb]
        exact hrest _ hinv
          (fun q' rkey' m' k' cdk' hok => by cases hok; exact hkr)
    | some (.plain q), hinv =>
      simp only [handleKeyNatK]
      exact hrest _ hinv (fun q' rkey' m' k' cdk' hok => by cases hok)
    | none, hinv =>
      simp only [handleKeyNatK]
      exact hrest _ hinv (fun q' rkey' m' k' cdk' hok => by cases hok)

def keyCodecR {M : Type} (codec : Codec.Bytes (Nat × M)) (evt : Event)
    (km : Nat × M) : Codec.Bytes M :=
  match evt with
  | .message msg _ => ProgramBuilder.specAt codec km.1 msg (some km.2)
  | _ => JoinProgram.codecAt codec km.1

theorem keyCodecR_eq {M : Type} (codec : Codec.Bytes (Nat × M)) (evt : Event)
    (km : Nat × M) :
    keyCodecR codec evt km = (ProgramBuilder.keyCodec codec evt (some km)
      km.1).1 := by
  cases evt <;>
    simp [keyCodecR, ProgramBuilder.keyCodec, ProgramBuilder.specAt_eq]

theorem keyCodec_snd {M : Type} (codec : Codec.Bytes (Nat × M)) (evt : Event)
    (km : Nat × M) :
    (ProgramBuilder.keyCodec codec evt (some km) km.1).2 = evt := by
  cases evt <;> simp [ProgramBuilder.keyCodec]

def foldNatC {MPP PP N E M C L Q K : Type} (c : Compiled N E M C L Q K)
    (init : PP → N) (empty : PP → N → Bool) (pre : N → Bool)
    (iface : Codec.Bytes M → N → ProgramQuery.Input L → Q)
    (pgen : Nat → MPP → PP) :
    Compiled (JoinProgram.MapNode MPP Nat N) E (Nat × M)
      (JoinProgram.MapContext Nat C) L (ProgramBuilder.NatQuery Q) (KN Q K M) :=
  { q := fun cd n i =>
      let kd := ProgramBuilder.evtDecode cd.dec i.evt
      match kd with
      | some km =>
        let key := km.1
        let cdk := keyCodecR cd i.evt km
        let nodek := match n.kmap.getNat key with
          | some x => x
          | none => init (pgen key n.params)
        let k := c.q cdk nodek i
        .routed { fn := fun key' => if key' == key then c.qOf k
                    else natFn pgen init iface cd n i kd key',
                  dummy := 0 } km k cdk
      | none => .plain { fn := natFn pgen init iface cd n i kd, dummy := 0 },
    qOf := KN.query,
    h := fun cd n inp ok =>
      let kd := match ok with
        | some k => k.kd
        | none => ProgramBuilder.evtDecode cd.dec inp.evt
      match handleIterNatD kd inp.ctx.iter n.knode inp.evt with
      | [] => (n, inp.env)
      | iter =>
        let r := handleKeyNatKD c init empty pre n.params pgen inp.sys
          inp.ctx.kctx inp.evt kd cd ok n.kmap inp.env iter
        ({ params := n.params, kmap := r.1 }, r.2) }

theorem foldNatC_h {MPP PP N E M C L Q K : Type} (c : Compiled N E M C L Q K)
    (init : PP → N) (empty : PP → N → Bool) (pre : N → Bool)
    (iface : Codec.Bytes M → N → ProgramQuery.Input L → Q)
    (pgen : Nat → MPP → PP) (cd : Codec.Bytes (Nat × M))
    (n : JoinProgram.MapNode MPP Nat N)
    (inp : Runtime.Input E (JoinProgram.MapContext Nat C) L)
    (ok : Option (KN Q K M)) :
    (foldNatC c init empty pre iface pgen).h cd n inp ok =
      let kd := match ok with
        | some k => k.kd
        | none => ProgramBuilder.evtDecode cd.dec inp.evt
      let r := handleKeyNatK c init empty pre n.params pgen inp.sys inp.ctx.kctx
        inp.evt kd cd ok n.knode inp.env
        (handleIterNatD kd inp.ctx.iter n.knode inp.evt)
      ({ params := n.params, kmap := Dafny.DescMap.ofMap r.1 }, r.2) := by
  simp only [foldNatC]
  split
  · rename_i h
    simp only [h, handleKeyNatK, JoinProgram.MapNode.ofMap_knode]
  · rw [handleKeyNatKD_eq]
    rfl

theorem foldNatC_kd {MPP PP N E M C L Q K : Type} (c : Compiled N E M C L Q K)
    (init : PP → N) (empty : PP → N → Bool) (pre : N → Bool)
    (iface : Codec.Bytes M → N → ProgramQuery.Input L → Q)
    (pgen : Nat → MPP → PP) (cd : Codec.Bytes (Nat × M))
    (n : JoinProgram.MapNode MPP Nat N) (i : ProgramQuery.Input L) :
    ((foldNatC (E := E) c init empty pre iface pgen).q cd n i).kd =
      ProgramBuilder.evtDecode cd.dec i.evt := by
  simp only [foldNatC]
  split <;> simp_all [KN.kd]

theorem foldNat_handle {MPP PP N E M C L Q : Type} [DecidableEq MPP]
    [DecidableEq N] (t : ProgramBuilder.TreeNat MPP PP N E M C L Q)
    (cd : Codec.Bytes (Nat × M)) (n : JoinProgram.MapNode MPP Nat N)
    (inp : Runtime.Input E (JoinProgram.MapContext Nat C) L) :
    (ProgramBuilder.foldNat t).handle cd n inp =
      let iter := ProgramBuilder.handleIterNat cd.dec inp.ctx.iter n.knode
        inp.evt
      let nodes' := ProgramBuilder.handleKeyNat
        ⟨t.leaf.init, t.leaf.empty, t.leaf.handle⟩ n.params t.pgen inp.sys
        inp.ctx.kctx inp.evt (ProgramBuilder.evtDecode cd.dec inp.evt) n.knode
        n.knode inp.env cd iter
      ({ params := n.params, kmap := Dafny.DescMap.ofMap nodes'.1 },
        nodes'.2) := by
  simp only [ProgramBuilder.foldNat, ProgramBuilder.compile_choiceNat,
    RestrictProgram.program, RestrictProgram.handle, ProgramBuilder.compileNat,
    ProgramBuilder.handleKeyNatD_eq]
  rfl

def foldNatPK {MPP PP N E M C L Q K : Type} [DecidableEq MPP] [DecidableEq N]
    (l : LeafK PP N E M C L Q K) (pp0 : MPP) (pgen : Nat → MPP → PP)
    (pre : N → Bool) (hpre : ∀ p n, l.leaf.empty p n = true → pre n = true) :
    LeafK MPP (JoinProgram.MapNode MPP Nat N) E (Nat × M)
      (JoinProgram.MapContext Nat C) L (ProgramBuilder.NatQuery Q) (KN Q K M) :=
  { leaf := ProgramBuilder.foldNat ⟨pp0, pgen, l.leaf⟩,
    c := foldNatC l.c l.leaf.init l.leaf.empty pre l.leaf.iface pgen,
    ok := by
      refine ⟨fun cd n i => ?_, fun cd n inp => ?_, fun cd n inp => ?_⟩
      · simp only [ProgramBuilder.foldNat, natInterface_fn, foldNatC]
        split
        · rename_i km hkd
          simp only [KN.query, ProgramBuilder.NatQuery.mk.injEq, and_true]
          funext key'
          by_cases hk : key' = km.1
          · subst hk
            simp only [beq_self_eq_true, ite_true, l.ok.iface, natFn, hkd,
              keyCodecR_eq, keyCodec_snd]
          · have hb : (key' == km.1) = false := by simpa using hk
            simp only [hb, Bool.false_eq_true, ite_false, hkd]
        · rename_i hkd
          simp only [KN.query, hkd]
      · rw [foldNat_handle, foldNatC_h]
        dsimp only
        rw [handleIterNatD_eq, handleKeyNatK_eq l.leaf l.c l.ok pre hpre]
        intro q rkey m k cdk hok
        cases hok
      · rw [foldNat_handle, foldNatC_h]
        dsimp only
        rw [foldNatC_kd]
        simp only [qin]
        rw [handleIterNatD_eq, handleKeyNatK_eq l.leaf l.c l.ok pre hpre]
        intro q rkey m k cdk hok
        simp only [foldNatC] at hok
        split at hok
        · rename_i km hkd
          simp only [Option.some.injEq, KN.routed.injEq] at hok
          obtain ⟨-, h1, h2, h3⟩ := hok
          subst h2 h3
          obtain ⟨rfl, -⟩ := Prod.mk.injEq _ _ _ _ ▸ h1
          have hev : (ProgramBuilder.keyCodec cd inp.evt
              (ProgramBuilder.evtDecode cd.dec inp.evt) km.1).2 = inp.evt := by
            rw [hkd, keyCodec_snd]
          refine ⟨?_, hev, by rw [ProgramBuilder.getNat_eq_mapGetNat]; rfl, rfl⟩
          rw [hkd, keyCodecR_eq]
        · cases hok }

def foldNatK {MPP PP N E M C L Q K : Type} [DecidableEq MPP] [DecidableEq N]
    (l : LeafK PP N E M C L Q K) (pp0 : MPP) (pgen : Nat → MPP → PP) :
    LeafK MPP (JoinProgram.MapNode MPP Nat N) E (Nat × M)
      (JoinProgram.MapContext Nat C) L (ProgramBuilder.NatQuery Q) (KN Q K M) :=
  foldNatPK l pp0 pgen (fun _ => true) (fun _ _ _ => rfl)

theorem foldNat_handle_nil {MPP PP N E M C L Q : Type} [DecidableEq MPP]
    [DecidableEq N] (t : ProgramBuilder.TreeNat MPP PP N E M C L Q)
    (cd : Codec.Bytes (Nat × M)) (n : JoinProgram.MapNode MPP Nat N)
    (inp : Runtime.Input E (JoinProgram.MapContext Nat C) L)
    (h : handleIterNatD (ProgramBuilder.evtDecode cd.dec inp.evt) inp.ctx.iter
      n.knode inp.evt = []) :
    (ProgramBuilder.foldNat t).handle cd n inp = (n, inp.env) := by
  rw [foldNat_handle]
  rw [handleIterNatD_eq] at h
  simp only [h, ProgramBuilder.handleKeyNat, JoinProgram.MapNode.ofMap_knode]

def fold1NoQLazyNatC {N E M C L Q K C' Q' PP PP' MPP : Type}
    (c : Compiled (JoinProgram.MapNode MPP Nat N) E (Nat × M)
      (JoinProgram.MapContext Nat C) L Q K)
    (e : ProgramBuilder.Edge (Nat × M) PP PP' (JoinProgram.MapContext Nat C) Q
      C' Q') (ctxIter : Event → C' → List Nat) (ctxK : Event → C' → Nat → C) :
    Compiled (JoinProgram.MapNode MPP Nat N) E (Nat × M) C' L Q'
      (K1L K (Nat × M) (JoinProgram.MapNode MPP Nat N)) :=
  { q := fun cd n i => { k := c.q cd n i, cd := cd, evt := i.evt, n := n },
    qOf := fun k => e.qy k.cd k.evt (c.qOf k.k),
    h := fun cd n inp ok =>
      let iter0 := ctxIter inp.evt inp.ctx
      match handleIterNatD (ProgramBuilder.evtDecode cd.dec inp.evt) iter0
          n.knode inp.evt with
      | [] => (n, inp.env)
      | _ =>
        c.h cd n (withCtx inp { iter := iter0, kctx := ctxK inp.evt inp.ctx })
          (match ok with | some k => some k.k | none => none) }

def fold1NoQLazyNatK {MPP PP N E M C L Q K PP' C' Q' : Type} [DecidableEq MPP]
    [DecidableEq N] (t : ProgramBuilder.TreeNat MPP PP N E M C L Q)
    (x : LeafK MPP (JoinProgram.MapNode MPP Nat N) E (Nat × M)
      (JoinProgram.MapContext Nat C) L (ProgramBuilder.NatQuery Q) K)
    (hx : x.leaf = ProgramBuilder.foldNat t)
    (e : ProgramBuilder.Edge (Nat × M) MPP PP' (JoinProgram.MapContext Nat C)
      (ProgramBuilder.NatQuery Q) C' Q')
    (ctxIter : Event → C' → List Nat) (ctxK : Event → C' → Nat → C)
    (hctx : ∀ cd evt q ctx,
      e.ctx cd evt q ctx = { iter := ctxIter evt ctx, kctx := ctxK evt ctx }) :
    LeafK PP' (JoinProgram.MapNode MPP Nat N) E (Nat × M) C' L Q'
      (K1L K (Nat × M) (JoinProgram.MapNode MPP Nat N)) :=
  { leaf := ProgramBuilder.fold1 ⟨x.leaf, e⟩,
    c := fold1NoQLazyNatC x.c e ctxIter ctxK,
    ok := by
      refine ⟨fun cd n i => ?_, fun cd n inp => ?_, fun cd n inp => ?_⟩
      · simp only [fold1NoQLazyNatC, ProgramBuilder.fold1,
          ProgramQuery.instantiateInterface, x.ok.iface]
      all_goals
        rw [fold1_handle, hctx]
        simp only [fold1NoQLazyNatC]
        split
        · rename_i h
          rw [hx, foldNat_handle_nil t cd n _ h]
          rfl
        · first
            | exact x.ok.handle cd n _
            | exact x.ok.cached cd n _ }

def allNat {V : Type} (p : Nat → V → Bool) (m : Dafny.Map Nat V) : Bool :=
  Quot.liftOn (Finmap.entries (β := fun _ : Nat => V) m)
    (fun l => l.all (fun e => p e.1 e.2))
    (fun a b (h : List.Perm a b) => by
      apply Bool.eq_iff_iff.2
      simp only [List.all_eq_true]
      exact ⟨fun H x hx => H x (h.mem_iff.2 hx),
        fun H x hx => H x (h.mem_iff.1 hx)⟩)

theorem allNat_get {V : Type} (p : Nat → V → Bool) (m : Dafny.Map Nat V)
    (h : allNat p m = true) (k : Nat) (v : V) (hv : m.get? k = some v) :
    p k v = true := by
  have hm :
      (⟨k, v⟩ : Σ _ : Nat, V) ∈ Finmap.entries (β := fun _ : Nat => V) m :=
    Finmap.mem_lookup_iff.1 hv
  revert h hm
  unfold allNat
  induction (Finmap.entries (β := fun _ : Nat => V) m) using Quot.ind with
  | mk l =>
    intro h hm
    simp only [Quot.liftOn, List.all_eq_true] at h
    exact h ⟨k, v⟩ hm

theorem handleIterNat_timeout {Msg Node : Type}
    (dec : Runtime.Message → Option (Nat × Msg)) (iter0 : List Nat)
    (nodes : Dafny.Map Nat Node) (tm : Runtime.Time) :
    (ProgramBuilder.handleIterNat dec iter0 nodes (.timeout tm)).Nodup ∧
      ∀ k ∈ ProgramBuilder.handleIterNat dec iter0 nodes (.timeout tm),
        k ∈ nodes := by
  simp only [ProgramBuilder.handleIterNat]
  generalize hi : (if iter0.length = (JoinProgram.setOf_ iter0).card then iter0
    else []) = iter
  have hnd : iter.Nodup := by
    subst hi
    split
    · exact (length_eq_card_iff _).1 ‹_›
    · exact List.nodup_nil
  split
  · rename_i h
    refine ⟨Finset.sort_nodup _ _, fun k hk => ?_⟩
    rw [ProgramBuilder.descKeys, Finset.mem_sort] at hk
    exact (Dafny.Map.mem_keys nodes k).1 hk
  · rename_i h
    have h' := not_not.1 h
    refine ⟨hnd, fun k hk => ?_⟩
    have : k ∈ JoinProgram.setOf_ iter := by
      simp only [JoinProgram.setOf_, Dafny.Seq.set_, List.mem_toFinset]
      exact hk
    rw [h'] at this
    exact (Dafny.Map.mem_keys nodes k).1 this

def filterMapEntries {V : Type} (f : Nat → V → Option V)
    (l : List (Σ _ : Nat, V)) : List (Σ _ : Nat, V) :=
  l.filterMap (fun e => (f e.1 e.2).map (fun v => ⟨e.1, v⟩))

theorem filterMapEntries_keys {V : Type} (f : Nat → V → Option V)
    (l : List (Σ _ : Nat, V)) : (filterMapEntries f l).keys =
      (l.filter (fun e => (f e.1 e.2).isSome)).keys := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [filterMapEntries] at ih ⊢
    cases h : f e.1 e.2 with
    | none => simp [h, ih]
    | some v => simp [h, ih, List.keys_cons]

theorem filterMapEntries_nodupKeys {V : Type} (f : Nat → V → Option V)
    (l : List (Σ _ : Nat, V)) (h : l.NodupKeys) :
    (filterMapEntries f l).NodupKeys := by
  unfold List.NodupKeys at *
  rw [filterMapEntries_keys]
  have hs : (l.filter (fun e => (f e.1 e.2).isSome)).Sublist l :=
    List.filter_sublist
  exact (hs.map Sigma.fst).nodup h

theorem filterMapEntries_dlookup {V : Type} (f : Nat → V → Option V)
    (l : List (Σ _ : Nat, V)) (h : l.NodupKeys) (k : Nat) :
    (filterMapEntries f l).dlookup k = (l.dlookup k).bind (f k) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    have h' := List.nodupKeys_cons.1 h
    by_cases hk : a = k
    · subst hk
      have hn : l.dlookup a = none := List.dlookup_eq_none.2 h'.1
      cases hf : f a b with
      | none =>
        simp only [filterMapEntries, List.filterMap_cons, hf, Option.map_none,
          List.dlookup_cons_eq, Option.bind_some]
        rw [← filterMapEntries, ih h'.2, hn]
        rfl
      | some v =>
        simp only [filterMapEntries, List.filterMap_cons, hf, Option.map_some,
          List.dlookup_cons_eq, Option.bind_some]
    · have hk' : k ≠ a := Ne.symm hk
      cases hf : f a b with
      | none =>
        simp only [filterMapEntries, List.filterMap_cons, hf, Option.map_none]
        rw [← filterMapEntries, ih h'.2, List.dlookup_cons_ne _ _ hk']
      | some v =>
        simp only [filterMapEntries, List.filterMap_cons, hf, Option.map_some]
        rw [List.dlookup_cons_ne _ _ hk', ← filterMapEntries, ih h'.2,
          List.dlookup_cons_ne _ _ hk']

def mapFilterNat {V : Type} (f : Nat → V → Option V) (m : Dafny.Map Nat V) :
    Dafny.Map Nat V :=
  Finmap.liftOn (β := fun _ : Nat => V) (γ := Finmap fun _ : Nat => V) m
    (fun t => AList.toFinmap ⟨filterMapEntries f t.entries,
      filterMapEntries_nodupKeys f t.entries t.nodupKeys⟩)
    (fun a b p => by
      apply AList.toFinmap_eq.2
      exact List.Perm.filterMap _ p)

theorem get?_mapFilterNat {V : Type} (f : Nat → V → Option V)
    (m : Dafny.Map Nat V) (k : Nat) :
    (mapFilterNat f m).get? k = (m.get? k).bind (f k) := by
  induction (m : Finmap (fun _ : Nat => V)) using Finmap.induction_on with
  | H t =>
    simp only [mapFilterNat, Finmap.liftOn_toFinmap, Dafny.Map.get?,
      Finmap.lookup_toFinmap, AList.lookup]
    exact filterMapEntries_dlookup f t.entries t.nodupKeys k

theorem mapFilterNat_congr {V : Type} (f g : Nat → V → Option V)
    (m : Dafny.Map Nat V) (h : ∀ k v, m.get? k = some v → f k v = g k v) :
    mapFilterNat f m = mapFilterNat g m := by
  apply Dafny.Map.ext
  intro k
  rw [get?_mapFilterNat, get?_mapFilterNat]
  cases hv : m.get? k with
  | none => rfl
  | some v => exact h k v hv

theorem filterMap_eq {V : Type} (f : Nat → V → Option V)
    (m : Dafny.DescMap Nat V) :
    m.filterMap f = Dafny.DescMap.ofMap (mapFilterNat f m.toMap) := by
  rw [Dafny.DescMap.eq_ofMap_iff]
  simp only [mapFilterNat, Dafny.DescMap.toMap, Finmap.liftOn_toFinmap]
  rfl

theorem handleIterNat_timeout_all {Msg Node : Type}
    (dec : Runtime.Message → Option (Nat × Msg)) (iter0 : List Nat)
    (nodes : Dafny.Map Nat Node) (tm : Runtime.Time) (k : Nat)
    (hk : k ∈ nodes) :
    k ∈ ProgramBuilder.handleIterNat dec iter0 nodes (.timeout tm) := by
  simp only [ProgramBuilder.handleIterNat]
  generalize (if iter0.length = (JoinProgram.setOf_ iter0).card then iter0
    else []) = iter
  have hk' : k ∈ nodes.keys := (Dafny.Map.mem_keys nodes k).2 hk
  split
  · rw [ProgramBuilder.descKeys, Finset.mem_sort]
    exact hk'
  · rename_i h
    have h' := not_not.1 h
    rw [← h'] at hk'
    simpa [JoinProgram.setOf_, Dafny.Seq.set_] using hk'

theorem handleKeyNat_timeout_map
    {MParams Params Node Env Ctx LazySig Msg : Type}
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (mparams : MParams) (pgen : Nat → MParams → Params)
    (sys : Runtime.Procedures Env LazySig) (kctx : Nat → Ctx)
    (tm : Runtime.Time) (nodes0 : Dafny.Map Nat Node)
    (codec : Codec.Bytes (Nat × Msg)) (env : Env)
    (hinert : ∀ k v, nodes0.get? k = some v →
      (prog.handle (JoinProgram.codecAt codec k) v
        ⟨sys, env, kctx k, .timeout tm⟩).2 = env) :
    ∀ (iter : List Nat), iter.Nodup → (∀ k ∈ iter, k ∈ nodes0) →
    ∀ (nodes : Dafny.Map Nat Node), (∀ k ∈ iter, nodes.get? k = nodes0.get? k) →
      let r := ProgramBuilder.handleKeyNat prog mparams pgen sys kctx
        (.timeout tm) none nodes0 nodes env codec iter
      r.2 = env ∧ ∀ k, r.1.get? k = if k ∈ iter then
        (nodes0.get? k).bind (fun v =>
          let r1 := (prog.handle (JoinProgram.codecAt codec k) v
            ⟨sys, env, kctx k, .timeout tm⟩).1
          if prog.empty (pgen k mparams) r1 then none else some r1)
        else nodes.get? k := by
  intro iter
  induction iter with
  | nil =>
    intro _ _ nodes _
    exact ⟨rfl, fun k => by simp [ProgramBuilder.handleKeyNat]⟩
  | cons key rest ih =>
    intro hnd hin nodes heq
    have hnd' := List.nodup_cons.1 hnd
    have hin' : ∀ k ∈ rest, k ∈ nodes0 := fun k hk => hin k (by simp [hk])
    have hk0 := hin key (by simp)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1
      ((Dafny.Map.mem_iff_get?_isSome nodes0 key).1 hk0)
    have hv' : nodes.get? key = some v := by rw [heq key (by simp)]; exact hv
    have he := hinert key v hv
    simp only [ProgramBuilder.handleKeyNat]
    rw [ProgramBuilder.mapAlterNat_eq, hv']
    simp only [ProgramBuilder.keyCodec, ProgramCodec.program]
    obtain ⟨r1, hr⟩ : ∃ r1, prog.handle (JoinProgram.codecAt codec key) v
        ⟨sys, env, kctx key, .timeout tm⟩ = (r1, env) := ⟨_, Prod.ext rfl he⟩
    simp only [hr]
    generalize hm : (match (if prog.empty (pgen key mparams) r1 = true then none
      else some r1) with
      | some v => nodes.insert key v
      | none => nodes.erase key) = nodes'
    have hm' : nodes'.get? key = if prog.empty (pgen key mparams) r1 = true
        then none else some r1 := by
      subst hm
      cases hE : prog.empty (pgen key mparams) r1 <;> simp
    have hne : ∀ k, k ≠ key → nodes'.get? k = nodes.get? k := by
      intro k hk
      subst hm
      cases hE : prog.empty (pgen key mparams) r1
      · exact Dafny.Map.get?_insert_of_ne _ _ _ _ hk
      · exact Dafny.Map.get?_erase_of_ne _ _ _ hk
    obtain ⟨h1, h2⟩ := ih hnd'.2 hin' nodes' (fun k hk => by
      have : k ≠ key := fun h => hnd'.1 (h ▸ hk)
      rw [hne k this]
      exact heq k (by simp [hk]))
    subst hm
    refine ⟨h1, fun k => (h2 k).trans ?_⟩
    by_cases hkr : k ∈ rest
    · have : k ∈ key :: rest := by simp [hkr]
      simp only [hkr, this, ite_true]
    · by_cases hkk : k = key
      · subst hkk
        simp only [hkr, List.mem_cons_self, ite_true, ite_false, hm', hv,
          Option.bind_some, hr]
      · have : k ∉ key :: rest := by simp [hkr, hkk]
        simp only [hkr, this, ite_false]
        exact hne k hkk

theorem foldNat_timeout_map {MPP PP N E M C L Q : Type} [DecidableEq MPP]
    [DecidableEq N] (t : ProgramBuilder.TreeNat MPP PP N E M C L Q)
    (cd : Codec.Bytes (Nat × M)) (n : JoinProgram.MapNode MPP Nat N)
    (inp : Runtime.Input E (JoinProgram.MapContext Nat C) L)
    (tm : Runtime.Time) (hev : inp.evt = .timeout tm)
    (hinert : ∀ k v, n.knode.get? k = some v →
      (t.leaf.handle (JoinProgram.codecAt cd k) v
        ⟨inp.sys, inp.env, inp.ctx.kctx k, .timeout tm⟩).2 = inp.env) :
    (ProgramBuilder.foldNat t).handle cd n inp =
      ({ params := n.params,
         kmap := Dafny.DescMap.ofMap (mapFilterNat (fun k v =>
           let r1 := (t.leaf.handle (JoinProgram.codecAt cd k) v
             ⟨inp.sys, inp.env, inp.ctx.kctx k, .timeout tm⟩).1
           if t.leaf.empty (t.pgen k n.params) r1 then none else some r1)
           n.knode) }, inp.env) := by
  rw [foldNat_handle]
  obtain ⟨sys, env, ctx, evt⟩ := inp
  simp only at hev hinert
  subst hev
  obtain ⟨hnd, hin⟩ := handleIterNat_timeout cd.dec ctx.iter n.knode tm
  have hd : ProgramBuilder.evtDecode cd.dec (Event.timeout tm) = none := rfl
  simp only [hd]
  obtain ⟨h1, h2⟩ := handleKeyNat_timeout_map
    ⟨t.leaf.init, t.leaf.empty, t.leaf.handle⟩ n.params t.pgen sys ctx.kctx tm
    n.knode cd env hinert _ hnd hin n.knode (fun _ _ => rfl)
  simp only at h1 h2
  rw [h1]
  congr 3
  apply Dafny.Map.ext
  intro k
  rw [h2 k, get?_mapFilterNat]
  split
  · rfl
  · rename_i hk
    have : n.knode.get? k = none := by
      rw [Dafny.Map.get?_eq_none_iff]
      exact fun hm => hk (handleIterNat_timeout_all cd.dec ctx.iter n.knode tm
        k hm)
    rw [this]
    rfl

theorem foldNat_timeout_none {MPP PP N E M C L Q : Type} [DecidableEq MPP]
    [DecidableEq N] (t : ProgramBuilder.TreeNat MPP PP N E M C L Q)
    (cd : Codec.Bytes (Nat × M)) (n : JoinProgram.MapNode MPP Nat N)
    (inp : Runtime.Input E (JoinProgram.MapContext Nat C) L)
    (tm : Runtime.Time) (hev : inp.evt = .timeout tm)
    (hS : ∀ k v, n.knode.get? k = some v →
      (∀ cd env, t.leaf.handle cd v ⟨inp.sys, env, inp.ctx.kctx k,
        .timeout tm⟩ = (v, env)) ∧ t.leaf.empty (t.pgen k n.params) v = false) :
    (ProgramBuilder.foldNat t).handle cd n inp = (n, inp.env) := by
  rw [foldNat_timeout_map t cd n inp tm hev (fun k v hv => by
    rw [(hS k v hv).1]),
    mapFilterNat_congr _ (fun _ v => some v) n.knode (fun k v hv => by
      simp only [(hS k v hv).1, (hS k v hv).2, Bool.false_eq_true, ite_false])]
  have : mapFilterNat (fun _ v => some v) n.knode = n.knode := by
    apply Dafny.Map.ext
    intro k
    rw [get?_mapFilterNat]
    cases n.knode.get? k <;> rfl
  rw [this, JoinProgram.MapNode.ofMap_knode]

def foldNatTC {MPP PP N E M C L Q K : Type} (c : Compiled N E M C L Q K)
    (init : PP → N) (empty : PP → N → Bool) (pre : N → Bool)
    (iface : Codec.Bytes M → N → ProgramQuery.Input L → Q)
    (pgen : Nat → MPP → PP)
    (keep drop : MPP → JoinProgram.MapContext Nat C → Nat → N → Bool) :
    Compiled (JoinProgram.MapNode MPP Nat N) E (Nat × M)
      (JoinProgram.MapContext Nat C) L (ProgramBuilder.NatQuery Q) (KN Q K M) :=
  { q := (foldNatC c init empty pre iface pgen).q,
    qOf := KN.query,
    h := fun cd n inp ok =>
      match inp.evt with
      | .timeout _ =>
        let kp := keep n.params inp.ctx
        if allNat kp n.knode then (n, inp.env)
        else
          ({ params := n.params,
             kmap := n.kmap.filterMap (fun k v =>
               if kp k v then some v
               else if drop n.params inp.ctx k v then dropLater v none
               else
                 let r1 := (c.h (JoinProgram.codecAt cd k) v
                   ⟨inp.sys, inp.env, inp.ctx.kctx k, inp.evt⟩ none).1
                 if pre r1 && empty (pgen k n.params) r1 then none
                 else some r1) }, inp.env)
      | _ => (foldNatC c init empty pre iface pgen).h cd n inp ok }

def foldNatTK {MPP PP N E M C L Q K : Type} [DecidableEq MPP] [DecidableEq N]
    (l : LeafK PP N E M C L Q K) (pp0 : MPP) (pgen : Nat → MPP → PP)
    (pre : N → Bool) (hpre : ∀ p n, l.leaf.empty p n = true → pre n = true)
    (hinert : ∀ cd v c sys env tm,
      (l.leaf.handle cd v ⟨sys, env, c, .timeout tm⟩).2 = env)
    (keep : MPP → JoinProgram.MapContext Nat C → Nat → N → Bool)
    (hkeep : ∀ mp mc k v, keep mp mc k v = true →
      (∀ cd sys env tm, l.leaf.handle cd v ⟨sys, env, mc.kctx k,
        .timeout tm⟩ = (v, env)) ∧ l.leaf.empty (pgen k mp) v = false)
    (drop : MPP → JoinProgram.MapContext Nat C → Nat → N → Bool)
    (hdrop : ∀ mp mc k v, drop mp mc k v = true → ∀ cd sys env tm,
      l.leaf.empty (pgen k mp) (l.leaf.handle cd v ⟨sys, env, mc.kctx k,
        .timeout tm⟩).1 = true) :
    LeafK MPP (JoinProgram.MapNode MPP Nat N) E (Nat × M)
      (JoinProgram.MapContext Nat C) L (ProgramBuilder.NatQuery Q) (KN Q K M) :=
  let base := foldNatPK l pp0 pgen pre hpre
  { leaf := base.leaf,
    c := foldNatTC l.c l.leaf.init l.leaf.empty pre l.leaf.iface pgen keep drop,
    ok := by
      have ht : ∀ cd n (inp : Runtime.Input E (JoinProgram.MapContext Nat C) L)
          ok tm, inp.evt = .timeout tm →
          (foldNatTC l.c l.leaf.init l.leaf.empty pre l.leaf.iface pgen
            keep drop).h cd n inp ok = base.leaf.handle cd n inp := by
        intro cd n inp ok tm hev
        show _ = (ProgramBuilder.foldNat ⟨pp0, pgen, l.leaf⟩).handle cd n inp
        rw [foldNat_timeout_map ⟨pp0, pgen, l.leaf⟩ cd n inp tm hev
          (fun k v _ => hinert _ v _ inp.sys inp.env tm)]
        simp only [foldNatTC, hev, dropLater_eq]
        have hk : ∀ k v, n.knode.get? k = some v →
            keep n.params inp.ctx k v = true →
            (l.leaf.handle (JoinProgram.codecAt cd k) v
              ⟨inp.sys, inp.env, inp.ctx.kctx k, .timeout tm⟩).1 = v ∧
            l.leaf.empty (pgen k n.params) v = false := by
          intro k v _ hkv
          obtain ⟨h1, h2⟩ := hkeep n.params inp.ctx k v hkv
          rw [h1]
          exact ⟨rfl, h2⟩
        split
        · rename_i he
          have hid : mapFilterNat (fun k v =>
              let r1 := (l.leaf.handle (JoinProgram.codecAt cd k) v
                ⟨inp.sys, inp.env, inp.ctx.kctx k, .timeout tm⟩).1
              if l.leaf.empty (pgen k n.params) r1 then none else some r1)
              n.knode = n.knode := by
            apply Dafny.Map.ext
            intro k
            rw [get?_mapFilterNat]
            cases hv : n.knode.get? k with
            | none => rfl
            | some v =>
              obtain ⟨h1, h2⟩ := hk k v hv (allNat_get _ _ he k v hv)
              simp only [Option.bind_some, h1, h2, Bool.false_eq_true,
                ite_false]
          rw [hid, JoinProgram.MapNode.ofMap_knode]
        · rw [filterMap_eq]
          congr 3
          apply mapFilterNat_congr
          intro k v hv
          cases hkv : keep n.params inp.ctx k v with
          | true =>
            obtain ⟨h1, h2⟩ := hk k v hv hkv
            simp only [ite_true, h1, h2, Bool.false_eq_true, ite_false]
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            cases hd : drop n.params inp.ctx k v with
            | true =>
              simp only [ite_true, hdrop n.params inp.ctx k v hd, ite_true]
            | false =>
            simp only [Bool.false_eq_true, ite_false]
            rw [l.ok.handle]
            have hp : ∀ x, (pre x && l.leaf.empty (pgen k n.params) x) =
                l.leaf.empty (pgen k n.params) x := by
              intro x
              cases he : l.leaf.empty (pgen k n.params) x with
              | false => simp
              | true => simp [hpre _ _ he]
            rw [hp]
      refine ⟨fun cd n i => base.ok.iface cd n i, fun cd n inp => ?_,
        fun cd n inp => ?_⟩
      · cases hev : inp.evt with
        | timeout tm => exact ht cd n inp none tm hev
        | interrupt =>
          have := base.ok.handle cd n inp
          simp only [foldNatTC, hev]
          exact this
        | message msg sigs =>
          have := base.ok.handle cd n inp
          simp only [foldNatTC, hev]
          exact this
      · cases hev : inp.evt with
        | timeout tm => exact ht cd n inp _ tm hev
        | interrupt =>
          have := base.ok.cached cd n inp
          simp only [foldNatTC, hev]
          exact this
        | message msg sigs =>
          have := base.ok.cached cd n inp
          simp only [foldNatTC, hev]
          exact this }

def withStill {PP N E M C L Q K : Type} (l : LeafK PP N E M C L Q K)
    (still : C → N → Bool) (hstill : ∀ c n, still c n = true → ∀ cd sys env tm,
      l.leaf.handle cd n ⟨sys, env, c, .timeout tm⟩ = (n, env)) :
    LeafK PP N E M C L Q K :=
  { leaf := l.leaf,
    c := { q := l.c.q, qOf := l.c.qOf,
           h := fun cd n inp ok =>
             match inp.evt with
             | .timeout _ =>
               if still inp.ctx n then (n, inp.env) else l.c.h cd n inp ok
             | _ => l.c.h cd n inp ok },
    ok := by
      refine ⟨fun cd n i => l.ok.iface cd n i, fun cd n inp => ?_,
        fun cd n inp => ?_⟩
      all_goals
        obtain ⟨sys, env, ctx, evt⟩ := inp
        cases evt with
        | timeout tm =>
          simp only
          split
          · rename_i h
            exact (hstill ctx n h cd sys env tm).symm
          · first
              | exact l.ok.handle cd n _
              | exact l.ok.cached cd n _
        | interrupt =>
          first
            | exact l.ok.handle cd n _
            | exact l.ok.cached cd n _
        | message msg sigs =>
          first
            | exact l.ok.handle cd n _
            | exact l.ok.cached cd n _ }

def zeroExtendC {N E M C L Q K : Type} (c : Compiled N E M C L Q K) :
    Compiled (ZeroExtensionProgram.Node N) E M C L (Option Q) (Option K) :=
  { q := fun cd node i =>
      match node with
      | some (d, n) =>
        some (c.q cd n
          { i with sys := ZeroExtensionProgram.filterCrypto d.keys i.sys })
      | none => none,
    qOf := fun k => k.map c.qOf,
    h := fun cd node inp ok =>
      match node with
      | some (d, n) =>
        let r := c.h cd n
          { inp with sys := ZeroExtensionProgram.filterSys d.keys inp.sys }
          (match ok with | some k => k | none => none)
        (some (d, r.1), r.2)
      | none => (none, inp.env) }

def zeroExtendK {PP Pub N E M C L Q K : Type} (l : LeafK PP N E M C L Q K) :
    LeafK (ZeroExtensionProgram.Record PP Pub) (ZeroExtensionProgram.Node N) E
      M C L (Option Q) (Option K) :=
  { leaf := ZeroExtensionProgram.leaf l.leaf,
    c := zeroExtendC l.c,
    ok := by
      refine ⟨fun cd n i => ?_, fun cd n inp => ?_, fun cd n inp => ?_⟩
      · cases n with
        | none => rfl
        | some dn =>
          obtain ⟨d, n⟩ := dn
          simp only [zeroExtendC, ZeroExtensionProgram.leaf,
            ZeroExtensionProgram.iface, Option.map, l.ok.iface]
      · cases n with
        | none => rfl
        | some dn =>
          obtain ⟨d, n⟩ := dn
          show (some (d, (l.c.h cd n _ none).1), (l.c.h cd n _ none).2) = _
          rw [l.ok.handle]
          rfl
      · cases n with
        | none => rfl
        | some dn =>
          obtain ⟨d, n⟩ := dn
          have h := l.ok.cached cd n
            { inp with sys := ZeroExtensionProgram.filterSys d.keys inp.sys }
          have hq : qin { inp with
              sys := ZeroExtensionProgram.filterSys d.keys inp.sys } =
              { sys := ZeroExtensionProgram.filterCrypto d.keys (qin inp).sys,
                evt := (qin inp).evt } := rfl
          rw [hq] at h
          show (some (d, (l.c.h cd n _ (some (l.c.q cd n _))).1),
            (l.c.h cd n _ (some (l.c.q cd n _))).2) = _
          rw [h]
          rfl }

end QueryShare
