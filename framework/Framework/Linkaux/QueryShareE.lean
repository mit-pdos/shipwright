import Framework.Linkaux.QueryShare

open Runtime (Event)

namespace QueryShare

@[inline] def codec1E {M1 M2 : Type} (e : Codec.Encoder M1 Codec.BytesT)
    (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) : Codec.Bytes M1 :=
  ⟨e, SumCodec2.decode1 cd.dec⟩

@[inline] def codec2E {M1 M2 : Type} (e : Codec.Encoder M2 Codec.BytesT)
    (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) : Codec.Bytes M2 :=
  ⟨e, SumCodec2.decode2 cd.dec⟩

@[inline] def spec1E {M1 M2 : Type} (e : Codec.Encoder M1 Codec.BytesT)
    (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (msg : Runtime.Message) (res : Option M1) : Codec.Bytes M1 :=
  { enc := e,
    dec := fun (data : Codec.BytesT) =>
      if ProgramBuilder.sameBytes data msg then res
      else SumCodec2.decode1 cd.dec data }

@[inline] def spec2E {M1 M2 : Type} (e : Codec.Encoder M2 Codec.BytesT)
    (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (msg : Runtime.Message) (res : Option M2) : Codec.Bytes M2 :=
  { enc := e,
    dec := fun (data : Codec.BytesT) =>
      if ProgramBuilder.sameBytes data msg then res
      else SumCodec2.decode2 cd.dec data }

@[inline]
def fold2CE {N1 N2 E M1 M2 C1 C2 L Q1 Q2 K1 K2' : Type}
    (e1 : Codec.Encoder M1 Codec.BytesT) (e2 : Codec.Encoder M2 Codec.BytesT)
    (a : Compiled N1 E M1 C1 L Q1 K1) (b : Compiled N2 E M2 C2 L Q2 K2') :
    Compiled (N1 × N2) E (JoinProgram2Sum.U2 M1 M2) (JoinProgram2Sum.X2 C1 C2)
      L (JoinProgram2Sum.X2 Q1 Q2) (K2 K1 K2' M1 M2) :=
  { q := fun cd n i =>
      match i.evt with
      | .message msg _ =>
        let u := cd.dec msg
        mk2 a b (spec1E e1 cd msg
            (match u with | some (.first v) => some v | _ => none))
          (spec2E e2 cd msg
            (match u with | some (.second v) => some v | _ => none)) n i
      | _ => mk2 a b (codec1E e1 cd) (codec2E e2 cd) n i,
    qOf := fun k => { first := a.qOf k.k1, second := b.qOf k.k2 },
    h := fun cd n inp ok =>
      match inp.evt with
      | .message msg _ =>
        match cd.dec msg with
        | some (.first v) =>
          match ok with
          | some k => go2 a.h b.h k.c1 k.c2 inp.evt .interrupt (some k.k1) none
              n inp
          | none => go2 a.h b.h (spec1E e1 cd msg (some v))
              (codec2E e2 cd) inp.evt .interrupt none none n inp
        | some (.second v) =>
          match ok with
          | some k => go2 a.h b.h k.c1 k.c2 .interrupt inp.evt none (some k.k2)
              n inp
          | none => go2 a.h b.h (codec1E e1 cd)
              (spec2E e2 cd msg (some v))
              .interrupt inp.evt none none n inp
        | none =>
          match ok with
          | some k => go2 a.h b.h k.c1 k.c2 .interrupt .interrupt
              none none n inp
          | none => go2 a.h b.h (codec1E e1 cd) (codec2E e2 cd)
              .interrupt .interrupt none none n inp
      | _ =>
        match ok with
        | some k => go2 a.h b.h k.c1 k.c2 inp.evt inp.evt (some k.k1)
            (some k.k2) n inp
        | none => go2 a.h b.h (codec1E e1 cd) (codec2E e2 cd)
            inp.evt inp.evt none none n inp }

def AgreesE {N E M C L Q K : Type} (e : Codec.Encoder M Codec.BytesT)
    (c c' : Compiled N E M C L Q K) : Prop :=
  ∀ cd : Codec.Bytes M, cd.enc = e →
    c'.q cd = c.q cd ∧ (∀ n inp, c'.h cd n inp none = c.h cd n inp none) ∧
    (∀ n i inp, c'.h cd n inp (some (c.q cd n i)) = c.h cd n inp (some (c.q cd n i)))

theorem agreesE_self {N E M C L Q K : Type} (e : Codec.Encoder M Codec.BytesT)
    (c : Compiled N E M C L Q K) : AgreesE e c c :=
  fun _ _ => ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem fold2CE_q {N1 N2 E M1 M2 C1 C2 L Q1 Q2 K1 K2' : Type}
    (a : Compiled N1 E M1 C1 L Q1 K1) (b : Compiled N2 E M2 C2 L Q2 K2')
    (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) :
    (fold2CE (SumCodec2.encode1 cd.enc) (SumCodec2.encode2 cd.enc) a b).q cd =
      (fold2C a b).q cd := by
  funext n i
  simp only [fold2CE, fold2C]
  rfl

theorem fold2CE_h {N1 N2 E M1 M2 C1 C2 L Q1 Q2 K1 K2' : Type}
    (a : Compiled N1 E M1 C1 L Q1 K1) (b : Compiled N2 E M2 C2 L Q2 K2')
    (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) :
    (fold2CE (SumCodec2.encode1 cd.enc) (SumCodec2.encode2 cd.enc) a b).h cd =
      (fold2C a b).h cd := by
  funext n i o
  simp only [fold2CE, fold2C]
  rfl

theorem agreesE_fold2 {N1 N2 E M1 M2 C1 C2 L Q1 Q2 K1 K2' : Type}
    (e : Codec.Encoder (JoinProgram2Sum.U2 M1 M2) Codec.BytesT)
    (a a' : Compiled N1 E M1 C1 L Q1 K1) (b b' : Compiled N2 E M2 C2 L Q2 K2')
    (ha : AgreesE (SumCodec2.encode1 e) a a') (hb : AgreesE (SumCodec2.encode2 e) b b') :
    AgreesE e (fold2C a b)
      (fold2CE (SumCodec2.encode1 e) (SumCodec2.encode2 e) a' b') := by
  intro cd hcd
  subst hcd
  rw [fold2CE_q, fold2CE_h]
  have hs1 := fun msg r => ha (SumCodec2.spec1 cd msg r) rfl
  have hs2 := fun msg r => hb (SumCodec2.spec2 cd msg r) rfl
  have hc1 := ha (SumCodec2.codec1 cd) rfl
  have hc2 := hb (SumCodec2.codec2 cd) rfl
  refine ⟨?_, ?_, ?_⟩
  · funext n i
    simp only [fold2C, mk2]
    split
    · rw [(hs1 _ _).1, (hs2 _ _).1]
    · rw [hc1.1, hc2.1]
  · intro n inp
    simp only [fold2C, go2]
    split
    · split
      · rw [(hs1 _ _).2.1, hc2.2.1]
      · rw [(hs2 _ _).2.1, hc1.2.1]
      · rw [hc1.2.1, hc2.2.1]
    · rw [hc1.2.1, hc2.2.1]
  · intro n i inp
    obtain ⟨sys, evt⟩ := i
    cases evt with
    | message msg sigs =>
      simp only [fold2C, go2, mk2]
      split
      · split
        · rw [(hs1 _ _).2.2, (hs2 _ _).2.1]
        · rw [(hs1 _ _).2.1, (hs2 _ _).2.2]
        · rw [(hs1 _ _).2.1, (hs2 _ _).2.1]
      · rw [(hs1 _ _).2.2, (hs2 _ _).2.2]
    | interrupt =>
      simp only [fold2C, go2, mk2]
      split
      · split
        · rw [hc1.2.2, hc2.2.1]
        · rw [hc1.2.1, hc2.2.2]
        · rw [hc1.2.1, hc2.2.1]
      · rw [hc1.2.2, hc2.2.2]
    | timeout t =>
      simp only [fold2C, go2, mk2]
      split
      · split
        · rw [hc1.2.2, hc2.2.1]
        · rw [hc1.2.1, hc2.2.2]
        · rw [hc1.2.1, hc2.2.1]
      · rw [hc1.2.2, hc2.2.2]

@[inline]
def handle2E {N1 N2 E M1 M2 C1 C2 L : Type}
    (e1 : Codec.Encoder M1 Codec.BytesT) (e2 : Codec.Encoder M2 Codec.BytesT)
    (handle1 : Codec.Bytes M1 → Runtime.Handler N1 E C1 L)
    (handle2 : Codec.Bytes M2 → Runtime.Handler N2 E C2 L)
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (node : N1 × N2)
    (input : Runtime.Input E (JoinProgram2Sum.X2 C1 C2) L) :
    (N1 × N2) × E :=
  match input.evt with
  | .message msg _ =>
    match codec.dec msg with
    | some (.first v) =>
      let r1 := handle1 (spec1E e1 codec msg (some v)) node.1
        { sys := input.sys, env := input.env, ctx := input.ctx.first,
          evt := input.evt }
      let r2 := handle2 (codec2E e2 codec) node.2
        { sys := input.sys, env := r1.2, ctx := input.ctx.second,
          evt := .interrupt }
      ((r1.1, r2.1), r2.2)
    | some (.second v) =>
      let r1 := handle1 (codec1E e1 codec) node.1
        { sys := input.sys, env := input.env, ctx := input.ctx.first,
          evt := .interrupt }
      let r2 := handle2 (spec2E e2 codec msg (some v)) node.2
        { sys := input.sys, env := r1.2, ctx := input.ctx.second,
          evt := input.evt }
      ((r1.1, r2.1), r2.2)
    | none =>
      let r1 := handle1 (codec1E e1 codec) node.1
        { sys := input.sys, env := input.env, ctx := input.ctx.first,
          evt := .interrupt }
      let r2 := handle2 (codec2E e2 codec) node.2
        { sys := input.sys, env := r1.2, ctx := input.ctx.second,
          evt := .interrupt }
      ((r1.1, r2.1), r2.2)
  | _ =>
    let r1 := handle1 (codec1E e1 codec) node.1
      { sys := input.sys, env := input.env, ctx := input.ctx.first,
        evt := input.evt }
    let r2 := handle2 (codec2E e2 codec) node.2
      { sys := input.sys, env := r1.2, ctx := input.ctx.second,
        evt := input.evt }
    ((r1.1, r2.1), r2.2)

theorem handle2E_eq {N1 N2 E M1 M2 C1 C2 L : Type}
    (handle1 : Codec.Bytes M1 → Runtime.Handler N1 E C1 L)
    (handle2 : Codec.Bytes M2 → Runtime.Handler N2 E C2 L)
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) :
    handle2E (SumCodec2.encode1 codec.enc) (SumCodec2.encode2 codec.enc) handle1 handle2
        codec = ProgramBuilderSum2.handle2 handle1 handle2 codec := by
  rw [ProgramBuilderSum2.handle2_eq_impl]
  funext node input
  simp only [handle2E, ProgramBuilderSum2.handle2Impl]
  rfl

@[inline]
def lazyFold2E {PP1 N1 E M1 C1 L Q1 PP2 N2 M2 C2 Q2 : Type}
    (e1 : Codec.Encoder M1 Codec.BytesT) (e2 : Codec.Encoder M2 Codec.BytesT)
    (l1 : ProgramBuilder.Leaf PP1 N1 E M1 C1 L Q1)
    (l2 : ProgramBuilder.Leaf PP2 N2 E M2 C2 L Q2) :
    Compiled (N1 × N2) E (JoinProgram2Sum.U2 M1 M2) (JoinProgram2Sum.X2 C1 C2) L
      (JoinProgram2Sum.X2 Q1 Q2) (KL (JoinProgram2Sum.U2 M1 M2) (N1 × N2) L) :=
  { q := fun cd n i => ⟨cd, n, i⟩,
    qOf := fun k => (ProgramBuilderSum2.fold2 ⟨l1, l2⟩).iface k.c k.n k.i,
    h := fun cd n inp _ => handle2E e1 e2 l1.handle l2.handle cd n inp }

theorem agreesE_lazyFold2 {PP1 N1 E M1 C1 L Q1 PP2 N2 M2 C2 Q2 : Type}
    (e : Codec.Encoder (JoinProgram2Sum.U2 M1 M2) Codec.BytesT)
    (l1 : ProgramBuilder.Leaf PP1 N1 E M1 C1 L Q1)
    (l2 : ProgramBuilder.Leaf PP2 N2 E M2 C2 L Q2) :
    AgreesE e (ofLeafLazy (ProgramBuilderSum2.fold2 ⟨l1, l2⟩)).c
      (lazyFold2E (SumCodec2.encode1 e) (SumCodec2.encode2 e) l1 l2) := by
  intro cd hcd
  subst hcd
  refine ⟨rfl, fun n inp => ?_, fun n i inp => ?_⟩ <;>
  · show handle2E _ _ l1.handle l2.handle cd n inp = _
    rw [handle2E_eq]
    rfl

end QueryShare
