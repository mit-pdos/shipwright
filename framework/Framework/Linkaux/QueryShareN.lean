import Framework.Linkaux.QueryShareP

open Runtime (Event)

namespace QueryShare

def AgreesPS {N E M C L Q K : Type} (p : Codec.Bytes M)
    (c c' : Compiled N E M C L Q K) : Prop :=
  c'.q p = c.q p ∧ c'.qOf = c.qOf ∧
    (∀ n inp, c'.h p n inp none = c.h p n inp none) ∧
    (∀ n n' i inp, c'.h p n inp (some (c.q p n' i)) = c.h p n inp (some (c.q p n' i)))

theorem agreesP_of_PS {N E M C L Q K : Type} {p : Codec.Bytes M}
    {c c' : Compiled N E M C L Q K} (h : AgreesPS p c c') : AgreesP p c c' :=
  ⟨h.1, h.2.2.1, fun n i inp => h.2.2.2 n n i inp⟩

theorem agreesPS_self {N E M C L Q K : Type} (p : Codec.Bytes M)
    (c : Compiled N E M C L Q K) : AgreesPS p c c :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

@[inline]
def fold1LazyCI {N E M C L Q K C' Q' PP PP' : Type}
    (c : Compiled N E M C L Q K) (e : ProgramBuilder.Edge M PP PP' C Q C' Q') :
    Compiled N E M C' L Q' (K1L K M N) :=
  { q := fun cd n i => { k := c.q cd n i, cd := cd, evt := i.evt, n := n },
    qOf := fun k => e.qy k.cd k.evt (c.qOf k.k),
    h := fun cd n inp ok =>
      let k := match ok with
        | some k => k.k
        | none => c.q cd n (qin inp)
      c.h cd n (withCtx inp (e.ctx cd inp.evt (c.qOf k) inp.ctx)) (some k) }

theorem fold1LazyCI_eq {N E M C L Q K C' Q' PP PP' : Type}
    (c : Compiled N E M C L Q K) (e : ProgramBuilder.Edge M PP PP' C Q C' Q') :
    fold1LazyCI c e = fold1LazyC c e := rfl

theorem agreesPS_fold1Lazy {N E M C L Q K C' Q' PP PP' : Type} {p : Codec.Bytes M}
    {c c' : Compiled N E M C L Q K} (e : ProgramBuilder.Edge M PP PP' C Q C' Q')
    (h : AgreesPS p c c') : AgreesPS p (fold1LazyC c e) (fold1LazyCI c' e) := by
  obtain ⟨hq, hqo, hh, hk⟩ := h
  refine ⟨?_, ?_, fun n inp => ?_, fun n n' i inp => ?_⟩
  · simp only [fold1LazyCI, fold1LazyC, hq]
  · simp only [fold1LazyCI, fold1LazyC, hqo]
  · simp only [fold1LazyCI, fold1LazyC, hq, hqo]
    exact hk _ _ _ _
  · simp only [fold1LazyCI, fold1LazyC, hqo]
    exact hk _ _ _ _

theorem agreesPS_fold1NoQLazy {N E M C L Q K C' Q' PP PP' : Type} {p : Codec.Bytes M}
    {c c' : Compiled N E M C L Q K} (e : ProgramBuilder.Edge M PP PP' C Q C' Q')
    (ctx0 : Codec.Bytes M → Event → C' → C) (h : AgreesPS p c c') :
    AgreesPS p (fold1NoQLazyC c e ctx0) (fold1NoQLazyC c' e ctx0) := by
  obtain ⟨hq, hqo, hh, hk⟩ := h
  refine ⟨?_, ?_, fun n inp => ?_, fun n n' i inp => ?_⟩
  · simp only [fold1NoQLazyC, hq]
  · simp only [fold1NoQLazyC, hqo]
  · simp only [fold1NoQLazyC]
    exact hh _ _
  · simp only [fold1NoQLazyC]
    exact hk _ _ _ _

def withStillC {N E M C L Q K : Type} (c : Compiled N E M C L Q K)
    (still : C → N → Bool) : Compiled N E M C L Q K :=
  { q := c.q, qOf := c.qOf,
    h := fun cd n inp ok =>
      match inp.evt with
      | .timeout _ =>
        if still inp.ctx n then (n, inp.env) else c.h cd n inp ok
      | _ => c.h cd n inp ok }

theorem withStill_c {PP N E M C L Q K : Type} (l : LeafK PP N E M C L Q K)
    (still : C → N → Bool) (hstill : ∀ c n, still c n = true → ∀ cd sys env tm,
      l.leaf.handle cd n ⟨sys, env, c, .timeout tm⟩ = (n, env)) :
    (withStill l still hstill).c = withStillC l.c still := rfl

theorem agreesPS_withStill {N E M C L Q K : Type} {p : Codec.Bytes M}
    {c c' : Compiled N E M C L Q K} (still : C → N → Bool) (h : AgreesPS p c c') :
    AgreesPS p (withStillC c still) (withStillC c' still) := by
  obtain ⟨hq, hqo, hh, hk⟩ := h
  refine ⟨hq, hqo, fun n inp => ?_, fun n n' i inp => ?_⟩
  · simp only [withStillC]
    split
    · split
      · rfl
      · exact hh _ _
    · exact hh _ _
  · simp only [withStillC]
    split
    · split
      · rfl
      · exact hk _ _ _ _
    · exact hk _ _ _ _

@[inline] def keyCodecRP {M : Type}
    (spk : Nat → Runtime.Message → Option M → Codec.Bytes M)
    (codec : Codec.Bytes (Nat × M)) (evt : Event) (km : Nat × M) : Codec.Bytes M :=
  match evt with
  | .message msg _ => spk km.1 msg (some km.2)
  | _ => JoinProgram.codecAt codec km.1

@[inline]
def foldNatCP {MPP PP N E M C L Q K : Type}
    (spk : Nat → Runtime.Message → Option M → Codec.Bytes M)
    (c : Compiled N E M C L Q K) (c' : Nat → Compiled N E M C L Q K)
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
        let cdk := keyCodecRP spk cd i.evt km
        let nodek := match n.kmap.getNat key with
          | some x => x
          | none => init (pgen key n.params)
        let k := (c' key).q cdk nodek i
        .routed { fn := fun key' => if key' == key then c.qOf k
                    else natFn pgen init iface cd n i kd key',
                  dummy := 0 } km k cdk
      | none => .plain { fn := natFn pgen init iface cd n i kd, dummy := 0 },
    qOf := KN.query,
    h := (foldNatC c init empty pre iface pgen).h }

theorem keyCodecRP_eq {M : Type} {p : Codec.Bytes (Nat × M)}
    {spk : Nat → Runtime.Message → Option M → Codec.Bytes M}
    (hs : ∀ key msg r, spk key msg r = ProgramBuilder.specOf (JoinProgram.codecAt p key) msg r)
    (evt : Event) (km : Nat × M) : keyCodecRP spk p evt km = keyCodecR p evt km := by
  cases evt <;> simp only [keyCodecRP, keyCodecR, hs, ProgramBuilder.specAt_eq]

theorem keyCodecR_dec {M : Type} (p : Codec.Bytes (Nat × M)) (evt : Event) (km : Nat × M)
    (hkd : ProgramBuilder.evtDecode p.dec evt = some km) :
    keyCodecR p evt km = JoinProgram.codecAt p km.1 := by
  rw [keyCodecR_eq, ← hkd, ProgramBuilder.keyCodec_eq]

theorem foldNatCP_q {MPP PP N E M C L Q K : Type} {p : Codec.Bytes (Nat × M)}
    {spk : Nat → Runtime.Message → Option M → Codec.Bytes M}
    (c : Compiled N E M C L Q K) (c' : Nat → Compiled N E M C L Q K)
    (init : PP → N) (empty : PP → N → Bool) (pre : N → Bool)
    (iface : Codec.Bytes M → N → ProgramQuery.Input L → Q)
    (pgen : Nat → MPP → PP)
    (hs : ∀ key msg r, spk key msg r = ProgramBuilder.specOf (JoinProgram.codecAt p key) msg r)
    (hc : ∀ key, (c' key).q (JoinProgram.codecAt p key) = c.q (JoinProgram.codecAt p key)) :
    (foldNatCP (E := E) spk c c' init empty pre iface pgen).q p =
      (foldNatC (E := E) c init empty pre iface pgen).q p := by
  funext n i
  simp only [foldNatCP, foldNatC]
  cases hkd : ProgramBuilder.evtDecode p.dec i.evt with
  | none => rfl
  | some km =>
    simp only
    rw [keyCodecRP_eq hs, keyCodecR_dec p i.evt km hkd, hc]
    rfl

theorem agreesPS_foldNat {MPP PP N E M C L Q K : Type} (p : Codec.Bytes (Nat × M))
    {spk : Nat → Runtime.Message → Option M → Codec.Bytes M}
    {c : Compiled N E M C L Q K} {c' : Nat → Compiled N E M C L Q K}
    (init : PP → N) (empty : PP → N → Bool) (pre : N → Bool)
    (iface : Codec.Bytes M → N → ProgramQuery.Input L → Q)
    (pgen : Nat → MPP → PP)
    (hs : ∀ key msg r, spk key msg r = ProgramBuilder.specOf (JoinProgram.codecAt p key) msg r)
    (hc : ∀ key, AgreesPS (JoinProgram.codecAt p key) c (c' key)) :
    AgreesPS p (foldNatC (E := E) c init empty pre iface pgen)
      (foldNatCP spk c c' init empty pre iface pgen) :=
  ⟨foldNatCP_q c c' init empty pre iface pgen hs (fun key => (hc key).1), rfl,
    fun _ _ => rfl, fun _ _ _ _ => rfl⟩

@[inline]
def foldNatTCP {MPP PP N E M C L Q K : Type}
    (spk : Nat → Runtime.Message → Option M → Codec.Bytes M)
    (c : Compiled N E M C L Q K) (c' : Nat → Compiled N E M C L Q K)
    (init : PP → N) (empty : PP → N → Bool) (pre : N → Bool)
    (iface : Codec.Bytes M → N → ProgramQuery.Input L → Q)
    (pgen : Nat → MPP → PP)
    (keep drop : MPP → JoinProgram.MapContext Nat C → Nat → N → Bool) :
    Compiled (JoinProgram.MapNode MPP Nat N) E (Nat × M)
      (JoinProgram.MapContext Nat C) L (ProgramBuilder.NatQuery Q) (KN Q K M) :=
  { q := (foldNatCP spk c c' init empty pre iface pgen).q,
    qOf := KN.query,
    h := (foldNatTC c init empty pre iface pgen keep drop).h }

theorem agreesPS_foldNatT {MPP PP N E M C L Q K : Type} (p : Codec.Bytes (Nat × M))
    {spk : Nat → Runtime.Message → Option M → Codec.Bytes M}
    {c : Compiled N E M C L Q K} {c' : Nat → Compiled N E M C L Q K}
    (init : PP → N) (empty : PP → N → Bool) (pre : N → Bool)
    (iface : Codec.Bytes M → N → ProgramQuery.Input L → Q)
    (pgen : Nat → MPP → PP)
    (keep drop : MPP → JoinProgram.MapContext Nat C → Nat → N → Bool)
    (hs : ∀ key msg r, spk key msg r = ProgramBuilder.specOf (JoinProgram.codecAt p key) msg r)
    (hc : ∀ key, AgreesPS (JoinProgram.codecAt p key) c (c' key)) :
    AgreesPS p (foldNatTC (E := E) c init empty pre iface pgen keep drop)
      (foldNatTCP spk c c' init empty pre iface pgen keep drop) :=
  ⟨foldNatCP_q c c' init empty pre iface pgen hs (fun key => (hc key).1), rfl,
    fun _ _ => rfl, fun _ _ _ _ => rfl⟩

end QueryShare
