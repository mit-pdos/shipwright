import Framework.Linkaux.QueryShareE
import Framework.Linkaux.DecAtPos

open Runtime (Event)

namespace QueryShare

@[inline] def partP1 {M1 M2 : Type} (p : Codec.Bytes M1) (msg : Runtime.Message)
    (u : Option (JoinProgram2Sum.U2 M1 M2)) : Codec.Bytes M1 :=
  match u with
  | some (.first v) => ProgramBuilder.specOf p msg (some v)
  | _ => p

@[inline] def partP2 {M1 M2 : Type} (p : Codec.Bytes M2) (msg : Runtime.Message)
    (u : Option (JoinProgram2Sum.U2 M1 M2)) : Codec.Bytes M2 :=
  match u with
  | some (.second v) => ProgramBuilder.specOf p msg (some v)
  | _ => p

theorem partP1_eq {M1 M2 : Type} (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (msg : Runtime.Message) :
    partP1 (SumCodec2.codec1 cd) msg (cd.dec msg) = SumCodec2.codec1 cd := by
  simp only [partP1]
  split
  · next v h => exact ProgramBuilder.specOf_eq _ _ _ (by
      simp only [SumCodec2.codec1, SumCodec2.decode1, h])
  · rfl

theorem partP2_eq {M1 M2 : Type} (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (msg : Runtime.Message) :
    partP2 (SumCodec2.codec2 cd) msg (cd.dec msg) = SumCodec2.codec2 cd := by
  simp only [partP2]
  split
  · next v h => exact ProgramBuilder.specOf_eq _ _ _ (by
      simp only [SumCodec2.codec2, SumCodec2.decode2, h])
  · rfl

theorem spec1_dec {M1 M2 : Type} (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (msg : Runtime.Message) :
    SumCodec2.spec1 cd msg (match cd.dec msg with | some (.first v) => some v | _ => none) =
      SumCodec2.codec1 cd := by
  rw [SumCodec2.spec1_eq]; exact ProgramBuilder.specOf_eq _ _ _ rfl

theorem spec2_dec {M1 M2 : Type} (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (msg : Runtime.Message) :
    SumCodec2.spec2 cd msg (match cd.dec msg with | some (.second v) => some v | _ => none) =
      SumCodec2.codec2 cd := by
  rw [SumCodec2.spec2_eq]; exact ProgramBuilder.specOf_eq _ _ _ rfl

@[inline]
def fold2CP {N1 N2 E M1 M2 C1 C2 L Q1 Q2 K1 K2' : Type}
    (p1 : Codec.Bytes M1) (p2 : Codec.Bytes M2)
    (a : Compiled N1 E M1 C1 L Q1 K1) (b : Compiled N2 E M2 C2 L Q2 K2') :
    Compiled (N1 × N2) E (JoinProgram2Sum.U2 M1 M2) (JoinProgram2Sum.X2 C1 C2)
      L (JoinProgram2Sum.X2 Q1 Q2) (K2 K1 K2' M1 M2) :=
  { q := fun cd n i =>
      match i.evt with
      | .message msg _ =>
        let u := cd.dec msg
        mk2 a b (partP1 p1 msg u) (partP2 p2 msg u) n i
      | _ => mk2 a b p1 p2 n i,
    qOf := fun k => { first := a.qOf k.k1, second := b.qOf k.k2 },
    h := fun cd n inp ok =>
      match inp.evt with
      | .message msg _ =>
        match cd.dec msg with
        | some (.first v) =>
          match ok with
          | some k => go2 a.h b.h k.c1 k.c2 inp.evt .interrupt (some k.k1) none
              n inp
          | none => go2 a.h b.h (ProgramBuilder.specOf p1 msg (some v)) p2
              inp.evt .interrupt none none n inp
        | some (.second v) =>
          match ok with
          | some k => go2 a.h b.h k.c1 k.c2 .interrupt inp.evt none (some k.k2)
              n inp
          | none => go2 a.h b.h p1 (ProgramBuilder.specOf p2 msg (some v))
              .interrupt inp.evt none none n inp
        | none =>
          match ok with
          | some k => go2 a.h b.h k.c1 k.c2 .interrupt .interrupt
              none none n inp
          | none => go2 a.h b.h p1 p2 .interrupt .interrupt none none n inp
      | _ =>
        match ok with
        | some k => go2 a.h b.h k.c1 k.c2 inp.evt inp.evt (some k.k1)
            (some k.k2) n inp
        | none => go2 a.h b.h p1 p2 inp.evt inp.evt none none n inp }

def AgreesP {N E M C L Q K : Type} (p : Codec.Bytes M)
    (c c' : Compiled N E M C L Q K) : Prop :=
  c'.q p = c.q p ∧ (∀ n inp, c'.h p n inp none = c.h p n inp none) ∧
    (∀ n i inp, c'.h p n inp (some (c.q p n i)) = c.h p n inp (some (c.q p n i)))

theorem agreesP_self {N E M C L Q K : Type} (p : Codec.Bytes M)
    (c : Compiled N E M C L Q K) : AgreesP p c c :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem spec1_some {M1 M2 : Type} (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (msg : Runtime.Message) (v : M1) (h : cd.dec msg = some (.first v)) :
    SumCodec2.spec1 cd msg (some v) = SumCodec2.codec1 cd := by
  rw [SumCodec2.spec1_eq]
  exact ProgramBuilder.specOf_eq _ _ _ (by simp only [SumCodec2.codec1, SumCodec2.decode1, h])

theorem spec2_some {M1 M2 : Type} (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (msg : Runtime.Message) (v : M2) (h : cd.dec msg = some (.second v)) :
    SumCodec2.spec2 cd msg (some v) = SumCodec2.codec2 cd := by
  rw [SumCodec2.spec2_eq]
  exact ProgramBuilder.specOf_eq _ _ _ (by simp only [SumCodec2.codec2, SumCodec2.decode2, h])

theorem spec1_of {M1 M2 : Type} (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (msg : Runtime.Message) (r : Option M1) (h : (SumCodec2.codec1 cd).dec msg = r) :
    SumCodec2.spec1 cd msg r = SumCodec2.codec1 cd := by
  rw [SumCodec2.spec1_eq]; exact ProgramBuilder.specOf_eq _ _ _ h

theorem spec2_of {M1 M2 : Type} (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (msg : Runtime.Message) (r : Option M2) (h : (SumCodec2.codec2 cd).dec msg = r) :
    SumCodec2.spec2 cd msg r = SumCodec2.codec2 cd := by
  rw [SumCodec2.spec2_eq]; exact ProgramBuilder.specOf_eq _ _ _ h

theorem agreesP_fold2 {N1 N2 E M1 M2 C1 C2 L Q1 Q2 K1 K2' : Type}
    (p : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (p1 : Codec.Bytes M1) (p2 : Codec.Bytes M2)
    (a a' : Compiled N1 E M1 C1 L Q1 K1) (b b' : Compiled N2 E M2 C2 L Q2 K2')
    (h1 : SumCodec2.codec1 p = p1) (h2 : SumCodec2.codec2 p = p2)
    (ha : AgreesP p1 a a') (hb : AgreesP p2 b b') :
    AgreesP p (fold2C a b) (fold2CP p1 p2 a' b') := by
  subst h1 h2
  refine ⟨?_, ?_, ?_⟩
  · funext n i
    obtain ⟨sys, evt⟩ := i
    cases evt with
    | message msg sigs =>
      simp only [fold2C, fold2CP, mk2, partP1_eq, partP2_eq, ha.1, hb.1]
      rw [spec1_of p msg _ (by
            simp only [SumCodec2.codec1, SumCodec2.decode1]
            rcases p.dec msg with _ | (v | v) <;> rfl),
          spec2_of p msg _ (by
            simp only [SumCodec2.codec2, SumCodec2.decode2]
            rcases p.dec msg with _ | (v | v) <;> rfl)]
    | interrupt => simp only [fold2C, fold2CP, mk2, ha.1, hb.1]
    | timeout t => simp only [fold2C, fold2CP, mk2, ha.1, hb.1]
  · intro n inp
    obtain ⟨sys, env, ctx, evt⟩ := inp
    cases evt with
    | message msg sigs =>
      simp only [fold2C, fold2CP, go2]
      split
      · next v hd =>
        have e := spec1_some p msg v hd
        rw [SumCodec2.spec1_eq] at e
        simp only [SumCodec2.spec1_eq, e, ha.2.1, hb.2.1, hd]
      · next v hd =>
        have e := spec2_some p msg v hd
        rw [SumCodec2.spec2_eq] at e
        simp only [SumCodec2.spec2_eq, e, ha.2.1, hb.2.1, hd]
      · rename_i hd; simp only [hd, ha.2.1, hb.2.1]
    | interrupt => simp only [fold2C, fold2CP, go2, ha.2.1, hb.2.1]
    | timeout t => simp only [fold2C, fold2CP, go2, ha.2.1, hb.2.1]
  · intro n i inp
    obtain ⟨sys, evt⟩ := i
    obtain ⟨isys, env, ctx, ievt⟩ := inp
    cases evt with
    | message msg sigs =>
      cases ievt <;>
      · simp only [fold2C, fold2CP, go2, mk2]
        rw [spec1_of p msg _ (by
              simp only [SumCodec2.codec1, SumCodec2.decode1]
              rcases p.dec msg with _ | (v | v) <;> rfl),
            spec2_of p msg _ (by
              simp only [SumCodec2.codec2, SumCodec2.decode2]
              rcases p.dec msg with _ | (v | v) <;> rfl)]
        (try split) <;> simp only [ha.2.1, hb.2.1, ha.2.2, hb.2.2, *]
    | interrupt =>
      cases ievt <;>
      · simp only [fold2C, fold2CP, go2, mk2]
        (try split) <;> simp only [ha.2.1, hb.2.1, ha.2.2, hb.2.2, *]
    | timeout t =>
      cases ievt <;>
      · simp only [fold2C, fold2CP, go2, mk2]
        (try split) <;> simp only [ha.2.1, hb.2.1, ha.2.2, hb.2.2, *]

theorem agreesP_at {N E M C L Q K : Type} {p cd : Codec.Bytes M}
    {c c' : Compiled N E M C L Q K} (h : AgreesP p c c') (hcd : cd = p) :
    c'.q cd = c.q cd ∧ (∀ n inp, c'.h cd n inp none = c.h cd n inp none) ∧
      (∀ n i inp, c'.h cd n inp (some (c.q cd n i)) = c.h cd n inp (some (c.q cd n i))) := by
  subst hcd; exact h

@[inline]
def handle2P {N1 N2 E M1 M2 C1 C2 L : Type}
    (p1 : Codec.Bytes M1) (p2 : Codec.Bytes M2)
    (handle1 : Codec.Bytes M1 → Runtime.Handler N1 E C1 L)
    (handle2 : Codec.Bytes M2 → Runtime.Handler N2 E C2 L)
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (node : N1 × N2)
    (input : Runtime.Input E (JoinProgram2Sum.X2 C1 C2) L) :
    (N1 × N2) × E :=
  match input.evt with
  | .message msg _ =>
    match codec.dec msg with
    | some (.first v) =>
      let r1 := handle1 (ProgramBuilder.specOf p1 msg (some v)) node.1
        { sys := input.sys, env := input.env, ctx := input.ctx.first,
          evt := input.evt }
      let r2 := handle2 p2 node.2
        { sys := input.sys, env := r1.2, ctx := input.ctx.second,
          evt := .interrupt }
      ((r1.1, r2.1), r2.2)
    | some (.second v) =>
      let r1 := handle1 p1 node.1
        { sys := input.sys, env := input.env, ctx := input.ctx.first,
          evt := .interrupt }
      let r2 := handle2 (ProgramBuilder.specOf p2 msg (some v)) node.2
        { sys := input.sys, env := r1.2, ctx := input.ctx.second,
          evt := input.evt }
      ((r1.1, r2.1), r2.2)
    | none =>
      let r1 := handle1 p1 node.1
        { sys := input.sys, env := input.env, ctx := input.ctx.first,
          evt := .interrupt }
      let r2 := handle2 p2 node.2
        { sys := input.sys, env := r1.2, ctx := input.ctx.second,
          evt := .interrupt }
      ((r1.1, r2.1), r2.2)
  | _ =>
    let r1 := handle1 p1 node.1
      { sys := input.sys, env := input.env, ctx := input.ctx.first,
        evt := input.evt }
    let r2 := handle2 p2 node.2
      { sys := input.sys, env := r1.2, ctx := input.ctx.second,
        evt := input.evt }
    ((r1.1, r2.1), r2.2)

theorem handle2P_eq {N1 N2 E M1 M2 C1 C2 L : Type}
    (handle1 : Codec.Bytes M1 → Runtime.Handler N1 E C1 L)
    (handle2 : Codec.Bytes M2 → Runtime.Handler N2 E C2 L)
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) :
    handle2P (SumCodec2.codec1 codec) (SumCodec2.codec2 codec) handle1 handle2 codec =
      ProgramBuilderSum2.handle2 handle1 handle2 codec := by
  rw [← handle2E_eq]
  funext node input
  obtain ⟨sys, env, ctx, evt⟩ := input
  cases evt with
  | message msg sigs =>
    simp only [handle2P, handle2E]
    split <;> (rename_i h; simp only [h]; rfl)
  | interrupt => rfl
  | timeout t => rfl

@[inline]
def lazyFold2P {PP1 N1 E M1 C1 L Q1 PP2 N2 M2 C2 Q2 : Type}
    (p1 : Codec.Bytes M1) (p2 : Codec.Bytes M2)
    (l1 : ProgramBuilder.Leaf PP1 N1 E M1 C1 L Q1)
    (l2 : ProgramBuilder.Leaf PP2 N2 E M2 C2 L Q2) :
    Compiled (N1 × N2) E (JoinProgram2Sum.U2 M1 M2) (JoinProgram2Sum.X2 C1 C2) L
      (JoinProgram2Sum.X2 Q1 Q2) (KL (JoinProgram2Sum.U2 M1 M2) (N1 × N2) L) :=
  { q := fun cd n i => ⟨cd, n, i⟩,
    qOf := fun k => (ProgramBuilderSum2.fold2 ⟨l1, l2⟩).iface k.c k.n k.i,
    h := fun cd n inp _ => handle2P p1 p2 l1.handle l2.handle cd n inp }

theorem agreesP_lazyFold2 {PP1 N1 E M1 C1 L Q1 PP2 N2 M2 C2 Q2 : Type}
    (p : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (p1 : Codec.Bytes M1) (p2 : Codec.Bytes M2)
    (l1 : ProgramBuilder.Leaf PP1 N1 E M1 C1 L Q1)
    (l2 : ProgramBuilder.Leaf PP2 N2 E M2 C2 L Q2)
    (h1 : SumCodec2.codec1 p = p1) (h2 : SumCodec2.codec2 p = p2) :
    AgreesP p (ofLeafLazy (ProgramBuilderSum2.fold2 ⟨l1, l2⟩)).c
      (lazyFold2P p1 p2 l1 l2) := by
  subst h1 h2
  refine ⟨rfl, fun n inp => ?_, fun n i inp => ?_⟩ <;>
  · show handle2P _ _ l1.handle l2.handle p n inp = _
    rw [handle2P_eq]
    rfl

theorem fold2CP_h_congr2 {N1 N2 E M1 M2 C1 C2 L Q1 Q2 K1 K2' : Type}
    (p1 : Codec.Bytes M1) (p2 : Codec.Bytes M2)
    (a : Compiled N1 E M1 C1 L Q1 K1) (b b' : Compiled N2 E M2 C2 L Q2 K2')
    (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (n : N1 × N2)
    (inp : Runtime.Input E (JoinProgram2Sum.X2 C1 C2) L) (k : Option (K2 K1 K2' M1 M2))
    (hb : ∀ c (i : Runtime.Input E C2 L) o, i.ctx = inp.ctx.second → b'.h c n.2 i o = b.h c n.2 i o) :
    (fold2CP p1 p2 a b').h cd n inp k = (fold2CP p1 p2 a b).h cd n inp k := by
  obtain ⟨sys, env, ctx, evt⟩ := inp
  simp only [fold2CP, go2]
  split <;> (try split) <;> (try split) <;> rw [hb _ _ _ rfl]

theorem fold2CP_h_congr1 {N1 N2 E M1 M2 C1 C2 L Q1 Q2 K1 K2' : Type}
    (p1 : Codec.Bytes M1) (p2 : Codec.Bytes M2)
    (a a' : Compiled N1 E M1 C1 L Q1 K1) (b : Compiled N2 E M2 C2 L Q2 K2')
    (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (n : N1 × N2)
    (inp : Runtime.Input E (JoinProgram2Sum.X2 C1 C2) L) (k : Option (K2 K1 K2' M1 M2))
    (ha : ∀ c (i : Runtime.Input E C1 L) o, i.ctx = inp.ctx.first → a'.h c n.1 i o = a.h c n.1 i o) :
    (fold2CP p1 p2 a' b).h cd n inp k = (fold2CP p1 p2 a b).h cd n inp k := by
  obtain ⟨sys, env, ctx, evt⟩ := inp
  simp only [fold2CP, go2]
  split <;> (try split) <;> (try split) <;> rw [ha _ _ _ rfl]

theorem handle2P_congr1 {N1 N2 E M1 M2 C1 C2 L : Type}
    (p1 : Codec.Bytes M1) (p2 : Codec.Bytes M2)
    (h1 h1' : Codec.Bytes M1 → Runtime.Handler N1 E C1 L)
    (h2 : Codec.Bytes M2 → Runtime.Handler N2 E C2 L)
    (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (n : N1 × N2)
    (inp : Runtime.Input E (JoinProgram2Sum.X2 C1 C2) L)
    (ha : ∀ c (i : Runtime.Input E C1 L), i.ctx = inp.ctx.first → h1' c n.1 i = h1 c n.1 i) :
    handle2P p1 p2 h1' h2 cd n inp = handle2P p1 p2 h1 h2 cd n inp := by
  obtain ⟨sys, env, ctx, evt⟩ := inp
  simp only [handle2P]
  split <;> (try split) <;> rw [ha _ _ rfl]

end QueryShare
