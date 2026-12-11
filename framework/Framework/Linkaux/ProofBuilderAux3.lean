import Framework.Link.Implementation
import Framework.Linkaux.JoinNetwork3

open Runtime (NodeID Event)
open EnumeratedNetwork (Cryptosystem Buffer)
open Classical
open NetworkAbstraction (handle_canonical signedFilter_idem signedFilter_union)
open EnumeratedNetwork (initNodes_get schedHandle_pending_subset sealMessages_union
    transmitMessages_union)
open JoinNetwork2 (computeParams0_get computeParams1_get)
open AbstractProtocolImplementation (nextNodes_getElem?)
open JoinNetworkImplementation (sum_encoding_valid)

namespace ProofBuilderAux3

def concatNodes3 {AN1 AN2 AN3 : Type} (n1 : List (Option AN1))
    (n2 : List (Option AN2)) (n3 : List (Option AN3)) :
    List (Option (JoinProgram3.X3 AN1 AN2 AN3)) :=
  if h : n1.length = n2.length ∧ n2.length = n3.length then
    Dafny.Seq.gen n1.length (fun i : Fin n1.length =>
      match n1[i], n2[i.val]'(by have := i.isLt; omega),
          n3[i.val]'(by have := i.isLt; omega) with
      | some v1, some v2, some v3 => some ⟨v1, v2, v3⟩
      | _, _, _ => none)
  else
    []

def concatState3 {AS1 AS2 AS3 AN1 AN2 AN3 : Type}
    (s1 : ProofBuilder.AbstractState AS1 AN1)
    (s2 : ProofBuilder.AbstractState AS2 AN2)
    (s3 : ProofBuilder.AbstractState AS3 AN3) :
    ProofBuilder.AbstractState (JoinProgram3.X3 AS1 AS2 AS3)
    (JoinProgram3.X3 AN1 AN2 AN3) :=
  { stable := s1.stable,
    delay := s1.delay,
    time := s1.time,
    extra := ⟨s1.extra, s2.extra, s3.extra⟩,
    nodes := concatNodes3 s1.nodes s2.nodes s3.nodes }

def treeFrom3Priv {PC1 PC2 PC3 NN : Type} (priv1 : Cryptosystem NN → PC1)
    (priv2 : Cryptosystem NN → PC2)
    (priv3 : Cryptosystem NN → PC3) (crypto : Cryptosystem NN) :
    JoinProgram3.X3 PC1 PC2 PC3 :=
  ⟨priv1 crypto, priv2 crypto, priv3 crypto⟩

def params1 {PP1 PP2 PP3 : Type} (params : List (Option ((PP1 × PP2) × PP3))) :
    List (Option PP1) :=
  JoinNetwork2.computeParams0 (JoinNetwork2.computeParams0 params)

def params2 {PP1 PP2 PP3 : Type} (params : List (Option ((PP1 × PP2) × PP3))) :
    List (Option PP2) :=
  JoinNetwork2.computeParams1 (JoinNetwork2.computeParams0 params)

def params3 {PP1 PP2 PP3 : Type} (params : List (Option ((PP1 × PP2) × PP3))) :
    List (Option PP3) :=
  JoinNetwork2.computeParams1 params

noncomputable def treeFrom3Refinement
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3} (t1 : ProofBuilder.Tree N1 NN O1 S1)
    (t2 : ProofBuilder.Tree N2 NN O2 S2) (t3 : ProofBuilder.Tree N3 NN O3 S3)
    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members) (params : List (Option ((PP1 × PP2) × PP3))) :
    NetworkAbstraction.AbstractRefinement ((N1 × N2) × N3)
    (JoinProgram3.U3 M1 M2 M3)
    (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN
      (ProofBuilder.AbstractState
        (JoinProgram3.X3 S1.ExtraState S2.ExtraState S3.ExtraState)
        (JoinProgram3.X3 S1.Node S2.Node S3.Node))
    (JoinProgram3.X3 S1.ExtraTransition S2.ExtraTransition S3.ExtraTransition)
    (ProofBuilder.AbstractTask (JoinProgram3.U3 S1.Task S2.Task S3.Task))
    (Nat × JoinNetwork3.Sum3 O1 O2 O3) :=
  fun (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) =>
    let r1 := t1.ref crypto addr (params1 params) (SumCodec3.codec1 codec)
    let r2 := t2.ref crypto addr (params2 params) (SumCodec3.codec2 codec)
    let r3 := t3.ref crypto addr (params3 params) (SumCodec3.codec3 codec)

    { Less := PairOrder.F Orders.Nat_
        (JoinNetwork3.Less3 r1.Less r2.Less r3.Less),

      st := fun (cst : EnumeratedNetwork.State ((N1 × N2) × N3)) =>
        concatState3 (r1.st (JoinNetwork3.projState1 codec cst))
          (r2.st (JoinNetwork3.projState2 codec cst))
          (r3.st (JoinNetwork3.projState3 codec cst)),

      tr := fun (cst : EnumeratedNetwork.State ((N1 × N2) × N3)) (ctr : EnumeratedNetwork.Transition
              (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN) =>
        let q1 := JoinNetwork3.projState1 codec cst
        let q2 := JoinNetwork3.projState2 codec cst
        let q3 := JoinNetwork3.projState3 codec cst
        let ctx0 : JoinProgram3.X3 S1.Context S2.Context S3.Context :=
          ⟨t1.spec.vx.ctx0, t2.spec.vx.ctx0, t3.spec.vx.ctx0⟩
        let ftr := NetworkAbstraction.filterTransition cst ctr
        let wtr := AbstractProtocol3.wrapTransition ctx0
          (concatState3 (r1.st q1) (r2.st q2) (r3.st q3)) ftr
        (⟨r1.tr q1 (AbstractProtocol3.lockstep1 codec wtr),
          r2.tr q2 (AbstractProtocol3.lockstep2 codec wtr),
          r3.tr q3 (AbstractProtocol3.lockstep3 codec wtr)⟩ :
            JoinProgram3.X3 S1.ExtraTransition S2.ExtraTransition
            S3.ExtraTransition),

      measure := fun (atask : ProofBuilder.AbstractTask
          (JoinProgram3.U3 S1.Task S2.Task S3.Task))
          (cst : EnumeratedNetwork.State ((N1 × N2) × N3)) =>
        match atask with
        | .extraF (.prepare p) =>
          let res := r2.measure (.extraF p) (JoinNetwork3.projState2 codec cst)
          ((0, .t2 res.1), res.2)
        | .extraF (.commit c) =>
          let res := r3.measure (.extraF c) (JoinNetwork3.projState3 codec cst)
          ((0, .t3 res.1), res.2)
        | .stabilizeF =>
          let atask1 : ProofBuilder.AbstractTask S1.Task := .stabilizeF
          let res := r1.measure atask1 (JoinNetwork3.projState1 codec cst)
          ((0, .t1 res.1), res.2)
        | .tickF =>
          let atask1 : ProofBuilder.AbstractTask S1.Task := .tickF
          let res := r1.measure atask1 (JoinNetwork3.projState1 codec cst)
          ((0, .t1 res.1), res.2)
        | .extraF (.preprepare pp) =>
          let atask1 : ProofBuilder.AbstractTask S1.Task := .extraF pp
          let res := r1.measure atask1 (JoinNetwork3.projState1 codec cst)
          ((0, .t1 res.1), res.2),

      Invar := fun (cst : EnumeratedNetwork.State ((N1 × N2) × N3)) =>
        let q1 := JoinNetwork3.projState1 codec cst
        let q2 := JoinNetwork3.projState2 codec cst
        let q3 := JoinNetwork3.projState3 codec cst
        r1.Invar q1 ∧
        r2.Invar q2 ∧
        r3.Invar q3 ∧
        ProofBuilder.CrossInvar crypto t1.spec.vx.Tickp
          (t1.spec.vx.Qyp crypto (SumCodec3.codec1 codec) (t1.priv crypto))
            t1.prog.iface
          (SumCodec3.codec1 codec) q1 (r1.st q1) ∧
        ProofBuilder.CrossInvar crypto t2.spec.vx.Tickp
          (t2.spec.vx.Qyp crypto (SumCodec3.codec2 codec) (t2.priv crypto))
            t2.prog.iface
          (SumCodec3.codec2 codec) q2 (r2.st q2) ∧
        ProofBuilder.CrossInvar crypto t3.spec.vx.Tickp
          (t3.spec.vx.Qyp crypto (SumCodec3.codec3 codec) (t3.priv crypto))
            t3.prog.iface
          (SumCodec3.codec3 codec) q3 (r3.st q3) ∧
        (∀ evt, evt ∈ cst.sched.pendingm → (codec.dec evt.msg).isSome) }

noncomputable def treeFrom3
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3} (t1 : ProofBuilder.Tree N1 NN O1 S1)
    (t2 : ProofBuilder.Tree N2 NN O2 S2) (t3 : ProofBuilder.Tree N3 NN O3 S3) :
    ProofBuilder.Tree ((N1 × N2) × N3) NN (Nat × JoinNetwork3.Sum3 O1 O2 O3)
    (AbstractProtocol3.sig S1 S2 S3) :=
  { prog := ProgramBuilderSum3.fold3 ⟨t1.prog, t2.prog, t3.prog⟩,
    spec := { ParamsOk := ProofBuilder.TreeFrom2ParamsOk
                (ProofBuilder.TreeFrom2ParamsOk t1.spec.ParamsOk
                    t2.spec.ParamsOk) t3.spec.ParamsOk,
              vx := AbstractProtocol3.spec t1.spec.vx t2.spec.vx t3.spec.vx },
    priv := treeFrom3Priv t1.priv t2.priv t3.priv,
    ref := treeFrom3Refinement t1 t2 t3,
    ImplParamsOk := fun dir => ProofBuilder.TreeFrom2ParamsOk
      (ProofBuilder.TreeFrom2ParamsOk (t1.ImplParamsOk dir)
        (t2.ImplParamsOk dir)) (t3.ImplParamsOk dir),
    ContextStep := AbstractProtocol3.contextStep t1.spec.vx t2.spec.vx
      t3.spec.vx t1.ContextStep t2.ContextStep t3.ContextStep }

theorem relation3 {Q1 Q2 Q3 : Type} (eqv1 : Q1 → Q1 → Prop)
    (eqv2 : Q2 → Q2 → Prop) (eqv3 : Q3 → Q3 → Prop)
    (h1 : Equivalence_.Relation eqv1) (h2 : Equivalence_.Relation eqv2)
    (h3 : Equivalence_.Relation eqv3) :
    Equivalence_.Relation (AbstractProtocol3.Equivalence eqv1 eqv2 eqv3) := by
  obtain ⟨s1, t1⟩ := h1
  obtain ⟨s2, t2⟩ := h2
  obtain ⟨s3, t3⟩ := h3
  refine ⟨fun x y => ?_, fun x y z => ?_⟩
  · simp only [AbstractProtocol3.Equivalence]
    rw [s1, s2, s3]
  · simp only [AbstractProtocol3.Equivalence]
    rintro ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩
    exact ⟨t1 _ _ _ ⟨a1, b1⟩, t2 _ _ _ ⟨a2, b2⟩, t3 _ _ _ ⟨a3, b3⟩⟩

theorem component_okFor
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    Codec.Invertible (SumCodec3.codec1 codec) ∧
    Codec.Invertible (SumCodec3.codec2 codec) ∧
    Codec.Invertible (SumCodec3.codec3 codec) ∧
      t1.Admits (crypto.directory addr) (params1 params) ∧
    t2.Admits (crypto.directory addr) (params2 params) ∧
      t3.Admits (crypto.directory addr) (params3 params) ∧
    ProofBuilderImplementation.OkFor t1 crypto addr (SumCodec3.codec1 codec)
    (params1 params) ∧
    ProofBuilderImplementation.OkFor t2 crypto addr (SumCodec3.codec2 codec)
    (params2 params) ∧
    ProofBuilderImplementation.OkFor t3 crypto addr (SumCodec3.codec3 codec)
    (params3 params) := by
  have i1 := SumCodec3.codec1_invertible codec h4
  have i2 := SumCodec3.codec2_invertible codec h4
  have i3 := SumCodec3.codec3_invertible codec h4
  simp only [treeFrom3, ProofBuilder.Tree.Admits,
      ProofBuilder.TreeFrom2ParamsOk] at h5
  obtain ⟨⟨⟨p1, p2⟩, p3⟩, ⟨⟨q1, q2⟩, q3⟩⟩ := h5
  exact ⟨i1, i2, i3, ⟨p1, q1⟩, ⟨p2, q2⟩, ⟨p3, q3⟩, h1.2.2.2 _ _ _ _,
      h2.2.2.2 _ _ _ _, h3.2.2.2 _ _ _ _⟩

theorem query_conjuncts3
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    Equivalence_.Relation vx.Eqvqy ∧
    ProofBuilder.QueryValidCompatible vx.Eqvqy
      (vx.Qyp crypto codec (tt.priv crypto)) := by
  obtain ⟨i1, i2, i3, p1, p2, p3, o1, o2, o3⟩ :=
    component_okFor t1 t2 t3 crypto codec params h1 h2 h3 h4 h5
  obtain ⟨r1, -, c1, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨r2, -, c2, -⟩ := o2 ⟨p2, i2⟩
  obtain ⟨r3, -, c3, -⟩ := o3 ⟨p3, i3⟩
  refine ⟨relation3 _ _ _ r1 r2 r3, ?_⟩
  intro st id evt qy qy' hq
  obtain ⟨q1, q2, q3⟩ := hq
  have e1 := c1 (AbstractProtocol3.state1 st) id evt qy.pp qy'.pp q1
  have e2 := c2 (AbstractProtocol3.state2 st) id evt qy.p qy'.p q2
  have e3 := c3 (AbstractProtocol3.state3 st) id evt qy.c qy'.c q3
  exact and_congr e1 (and_congr e2 e3)

theorem queryEquivalence3
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    ProofBuilder.QueryEquivalence crypto codec vx.Eqvqy tt.prog.iface := by
  obtain ⟨i1, i2, i3, p1, p2, p3, o1, o2, o3⟩ :=
    component_okFor t1 t2 t3 crypto codec params h1 h2 h3 h4 h5
  obtain ⟨⟨s1, t1'⟩, e1, -, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨⟨s2, t2'⟩, e2, -, -⟩ := o2 ⟨p2, i2⟩
  obtain ⟨⟨s3, t3'⟩, e3, -, -⟩ := o3 ⟨p3, i3⟩
  intro tt vx node evt honest signed time
  have a1 := e1 node.1.1 evt honest signed time
  have b1 :=
      e1 node.1.1 evt honest (NetworkAbstraction.signedFilter codec signed) time
  have a2 := e2 node.1.2 evt honest signed time
  have b2 :=
      e2 node.1.2 evt honest (NetworkAbstraction.signedFilter codec signed) time
  have a3 := e3 node.2 evt honest signed time
  have b3 :=
      e3 node.2 evt honest (NetworkAbstraction.signedFilter codec signed) time
  simp only [ProofBuilder.QueryEquivalenceAt, JoinNetwork3.signedFilter_absorb1,
    JoinNetwork3.signedFilter_absorb2, JoinNetwork3.signedFilter_absorb3]
      at a1 b1 a2 b2 a3 b3
  simp only [ProofBuilder.QueryEquivalenceAt, treeFrom3, AbstractProtocol3.spec,
    AbstractProtocol3.Equivalence, ProgramBuilderSum3.fold3,
      ProgramBuilderSum3.interface3,
    tt, vx]
  exact ⟨t1' _ _ _ ⟨a1, (s1 _ _).1 b1⟩, t2' _ _ _ ⟨a2, (s2 _ _).1 b2⟩,
    t3' _ _ _ ⟨a3, (s3 _ _).1 b3⟩⟩

theorem projection_tag_separate {M1 M2 M3 : Type} [DecidableEq M1]
    [DecidableEq M2] [DecidableEq M3]
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (data : EnumeratedNetwork.Message)
    (h : Codec.Invertible codec) :
    (NetworkAbstraction.ValidEncoding (SumCodec3.codec1 codec) data →
      ((SumCodec3.codec1 codec).dec data).isSome ∧
      ((SumCodec3.codec2 codec).dec data).isNone ∧
      ((SumCodec3.codec3 codec).dec data).isNone) ∧
    (NetworkAbstraction.ValidEncoding (SumCodec3.codec2 codec) data →
      ((SumCodec3.codec1 codec).dec data).isNone ∧
      ((SumCodec3.codec2 codec).dec data).isSome ∧
      ((SumCodec3.codec3 codec).dec data).isNone) ∧
    (NetworkAbstraction.ValidEncoding (SumCodec3.codec3 codec) data →
      ((SumCodec3.codec1 codec).dec data).isNone ∧
      ((SumCodec3.codec2 codec).dec data).isNone ∧
      ((SumCodec3.codec3 codec).dec data).isSome) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, rfl⟩
    have hx := h (.preprepare x)
    simp only [Codec.invertibleFor, beq_iff_eq] at hx
    simp [SumCodec3.codec1, SumCodec3.codec2, SumCodec3.codec3,
      AbstractProtocol3.encode1,
      AbstractProtocol3.decode1, AbstractProtocol3.decode2,
        AbstractProtocol3.decode3, hx]
  · rintro ⟨x, rfl⟩
    have hx := h (.prepare x)
    simp only [Codec.invertibleFor, beq_iff_eq] at hx
    simp [SumCodec3.codec1, SumCodec3.codec2, SumCodec3.codec3,
      AbstractProtocol3.encode2,
      AbstractProtocol3.decode1, AbstractProtocol3.decode2,
        AbstractProtocol3.decode3, hx]
  · rintro ⟨x, rfl⟩
    have hx := h (.commit x)
    simp only [Codec.invertibleFor, beq_iff_eq] at hx
    simp [SumCodec3.codec1, SumCodec3.codec2, SumCodec3.codec3,
      AbstractProtocol3.encode3,
      AbstractProtocol3.decode1, AbstractProtocol3.decode2,
        AbstractProtocol3.decode3, hx]

theorem buffer_keep {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    {MA MX : Type} (ca : Codec.Bytes MA) (cx : Codec.Bytes MX)
    (b : Buffer) (src time : Nat)
    (hv : NetworkAbstraction.TransmissionEncodingValidBuffer ca b)
    (hs : ∀ data, NetworkAbstraction.ValidEncoding ca data →
        (cx.dec data).isSome) :
    JoinNetwork3.pendingFor cx (EnumeratedNetwork.transmitMessages crypto addr b src time) =
      EnumeratedNetwork.transmitMessages crypto addr b src time ∧
    NetworkAbstraction.signedFilter cx (EnumeratedNetwork.sealMessages b src) =
      EnumeratedNetwork.sealMessages b src := by
  constructor
  · have hf : (EnumeratedNetwork.transmitMessages crypto addr b src time).filter
        (fun evt => (cx.dec evt.msg).isSome)
        = EnumeratedNetwork.transmitMessages crypto addr b src time := by
      apply Finset.filter_true_of_mem
      intro evt he
      rw [EnumeratedNetwork.mem_transmitMessages] at he
      obtain ⟨tx, htx, _, -, rfl⟩ := he
      exact hs _ (hv tx htx).1
    simp only [JoinNetwork3.pendingFor, hf]
    ext evt; simp
  · have hf :
        (EnumeratedNetwork.sealMessages b src).filter (fun env => (cx.dec env.msg).isSome)
        = EnumeratedNetwork.sealMessages b src := by
      apply Finset.filter_true_of_mem
      intro env he
      simp only [EnumeratedNetwork.sealMessages, Finset.mem_biUnion, Dafny.Set.mem_ofFn]
          at he
      obtain ⟨tx, htx, i, hi, rfl⟩ := he
      have := (hv tx htx).2 i hi
      simp only [getElem!_pos tx.sigs i hi]
      exact hs _ this
    simp only [NetworkAbstraction.signedFilter, hf]
    ext env; simp

theorem buffer_drop {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    {MA MX : Type} (ca : Codec.Bytes MA) (cx : Codec.Bytes MX)
    (b : Buffer) (src time : Nat)
    (hv : NetworkAbstraction.TransmissionEncodingValidBuffer ca b)
    (hs : ∀ data, NetworkAbstraction.ValidEncoding ca data →
        (cx.dec data).isNone) :
    JoinNetwork3.pendingFor cx (EnumeratedNetwork.transmitMessages crypto addr b src time)
      = ∅ ∧
    NetworkAbstraction.signedFilter cx (EnumeratedNetwork.sealMessages b src) = ∅ := by
  constructor
  · have hf : (EnumeratedNetwork.transmitMessages crypto addr b src time).filter
        (fun evt => (cx.dec evt.msg).isSome) = ∅ := by
      apply Finset.filter_false_of_mem
      intro evt he
      rw [EnumeratedNetwork.mem_transmitMessages] at he
      obtain ⟨tx, htx, _, -, rfl⟩ := he
      have := hs _ (hv tx htx).1
      simpa [Option.isNone_iff_eq_none] using this
    simp only [JoinNetwork3.pendingFor, hf, Finset.image_empty]
  · have hf :
        (EnumeratedNetwork.sealMessages b src).filter (fun env => (cx.dec env.msg).isSome)
        = ∅ := by
      apply Finset.filter_false_of_mem
      intro env he
      simp only [EnumeratedNetwork.sealMessages, Finset.mem_biUnion, Dafny.Set.mem_ofFn]
          at he
      obtain ⟨tx, htx, i, hi, rfl⟩ := he
      have := hs _ ((hv tx htx).2 i hi)
      simp only [getElem!_pos tx.sigs i hi]
      simpa [Option.isNone_iff_eq_none] using this
    simp only [NetworkAbstraction.signedFilter, hf, Finset.image_empty]

theorem buffer_decodes {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    {MA M1 M2 M3 : Type} (ca : Codec.Bytes MA)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (b : Buffer) (src time : Nat)
    (hv : NetworkAbstraction.TransmissionEncodingValidBuffer ca b)
    (hs : ∀ data, NetworkAbstraction.ValidEncoding ca data →
      ((SumCodec3.codec1 codec).dec data).isSome ∨
        ((SumCodec3.codec2 codec).dec data).isSome ∨
      ((SumCodec3.codec3 codec).dec data).isSome) :
    ∀ evt, evt ∈ EnumeratedNetwork.transmitMessages crypto addr b src time →
      (codec.dec evt.msg).isSome := by
  intro evt he
  rw [EnumeratedNetwork.mem_transmitMessages] at he
  obtain ⟨tx, htx, _, -, rfl⟩ := he
  have := hs _ (hv tx htx).1
  simp only [SumCodec3.codec1, SumCodec3.codec2, SumCodec3.codec3,
    AbstractProtocol3.decode1,
    AbstractProtocol3.decode2, AbstractProtocol3.decode3] at this
  revert this
  cases codec.dec tx.msg <;> simp

theorem buffer_projection1 {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    {M1 M2 M3 : Type} [DecidableEq M1] [DecidableEq M2]
    [DecidableEq M3]
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (b : Buffer)
    (src : Nat) (time : Nat) (h1 : Codec.Invertible codec)
    (h2 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec3.codec1 codec) b) :
    JoinNetwork3.pendingFor (SumCodec3.codec1 codec)
      (EnumeratedNetwork.transmitMessages crypto addr b src time) =
      EnumeratedNetwork.transmitMessages crypto addr b src time ∧
    JoinNetwork3.pendingFor (SumCodec3.codec2 codec)
    (EnumeratedNetwork.transmitMessages crypto addr b src time) = ∅ ∧
    JoinNetwork3.pendingFor (SumCodec3.codec3 codec)
    (EnumeratedNetwork.transmitMessages crypto addr b src time) = ∅ ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec1 codec)
      (EnumeratedNetwork.sealMessages b src) = EnumeratedNetwork.sealMessages b src ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec2 codec)
    (EnumeratedNetwork.sealMessages b src) = ∅ ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec3 codec)
    (EnumeratedNetwork.sealMessages b src) = ∅ ∧
    (∀ evt, evt ∈ EnumeratedNetwork.transmitMessages crypto addr b src time →
        (codec.dec evt.msg).isSome) := by
  have hs := fun data => (projection_tag_separate codec data h1).1
  obtain ⟨a1, a4⟩ := buffer_keep crypto _ (SumCodec3.codec1 codec) b src time h2
      (fun d hd => (hs d hd).1)
  obtain ⟨a2, a5⟩ := buffer_drop crypto _ (SumCodec3.codec2 codec) b src time h2
    (fun d hd => (hs d hd).2.1)
  obtain ⟨a3, a6⟩ := buffer_drop crypto _ (SumCodec3.codec3 codec) b src time h2
    (fun d hd => (hs d hd).2.2)
  exact ⟨a1, a2, a3, a4, a5, a6,
    buffer_decodes crypto _ codec b src time h2
      (fun d hd => Or.inl (hs d hd).1)⟩

theorem buffer_projection2 {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    {M1 M2 M3 : Type} [DecidableEq M1] [DecidableEq M2]
    [DecidableEq M3]
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (b : Buffer)
    (src : Nat) (time : Nat) (h1 : Codec.Invertible codec)
    (h2 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec3.codec2 codec) b) :
    JoinNetwork3.pendingFor (SumCodec3.codec1 codec)
    (EnumeratedNetwork.transmitMessages crypto addr b src time) = ∅ ∧
    JoinNetwork3.pendingFor (SumCodec3.codec2 codec)
      (EnumeratedNetwork.transmitMessages crypto addr b src time) =
      EnumeratedNetwork.transmitMessages crypto addr b src time ∧
    JoinNetwork3.pendingFor (SumCodec3.codec3 codec)
    (EnumeratedNetwork.transmitMessages crypto addr b src time) = ∅ ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec1 codec)
    (EnumeratedNetwork.sealMessages b src) = ∅ ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec2 codec)
      (EnumeratedNetwork.sealMessages b src) = EnumeratedNetwork.sealMessages b src ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec3 codec)
    (EnumeratedNetwork.sealMessages b src) = ∅ ∧
    (∀ evt, evt ∈ EnumeratedNetwork.transmitMessages crypto addr b src time →
        (codec.dec evt.msg).isSome) := by
  have hs := fun data => (projection_tag_separate codec data h1).2.1
  obtain ⟨a1, a4⟩ := buffer_drop crypto _ (SumCodec3.codec1 codec) b src time h2
    (fun d hd => (hs d hd).1)
  obtain ⟨a2, a5⟩ := buffer_keep crypto _ (SumCodec3.codec2 codec) b src time h2
    (fun d hd => (hs d hd).2.1)
  obtain ⟨a3, a6⟩ := buffer_drop crypto _ (SumCodec3.codec3 codec) b src time h2
    (fun d hd => (hs d hd).2.2)
  exact ⟨a1, a2, a3, a4, a5, a6, buffer_decodes crypto _ codec b src time h2
      (fun d hd => Or.inr (Or.inl (hs d hd).2.1))⟩

theorem buffer_projection3 {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    {M1 M2 M3 : Type} [DecidableEq M1] [DecidableEq M2]
    [DecidableEq M3]
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (b : Buffer)
    (src : Nat) (time : Nat) (h1 : Codec.Invertible codec)
    (h2 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec3.codec3 codec) b) :
    JoinNetwork3.pendingFor (SumCodec3.codec1 codec)
    (EnumeratedNetwork.transmitMessages crypto addr b src time) = ∅ ∧
    JoinNetwork3.pendingFor (SumCodec3.codec2 codec)
    (EnumeratedNetwork.transmitMessages crypto addr b src time) = ∅ ∧
    JoinNetwork3.pendingFor (SumCodec3.codec3 codec)
      (EnumeratedNetwork.transmitMessages crypto addr b src time) =
      EnumeratedNetwork.transmitMessages crypto addr b src time ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec1 codec)
    (EnumeratedNetwork.sealMessages b src) = ∅ ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec2 codec)
    (EnumeratedNetwork.sealMessages b src) = ∅ ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec3 codec)
      (EnumeratedNetwork.sealMessages b src) = EnumeratedNetwork.sealMessages b src ∧
    (∀ evt, evt ∈ EnumeratedNetwork.transmitMessages crypto addr b src time →
        (codec.dec evt.msg).isSome) := by
  have hs := fun data => (projection_tag_separate codec data h1).2.2
  obtain ⟨a1, a4⟩ := buffer_drop crypto _ (SumCodec3.codec1 codec) b src time h2
    (fun d hd => (hs d hd).1)
  obtain ⟨a2, a5⟩ := buffer_drop crypto _ (SumCodec3.codec2 codec) b src time h2
    (fun d hd => (hs d hd).2.1)
  obtain ⟨a3, a6⟩ := buffer_keep crypto _ (SumCodec3.codec3 codec) b src time h2
    (fun d hd => (hs d hd).2.2)
  exact ⟨a1, a2, a3, a4, a5, a6, buffer_decodes crypto _ codec b src time h2
      (fun d hd => Or.inr (Or.inr (hs d hd).2.2))⟩

theorem projection_encoding_valid {M1 M2 M3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (buf : Buffer) :
    (NetworkAbstraction.TransmissionEncodingValidBuffer
      (SumCodec3.codec1 codec) buf →
      NetworkAbstraction.TransmissionEncodingValidBuffer codec buf) ∧
    (NetworkAbstraction.TransmissionEncodingValidBuffer
      (SumCodec3.codec2 codec) buf →
      NetworkAbstraction.TransmissionEncodingValidBuffer codec buf) ∧
    (NetworkAbstraction.TransmissionEncodingValidBuffer
      (SumCodec3.codec3 codec) buf →
      NetworkAbstraction.TransmissionEncodingValidBuffer codec buf) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro hv tx htx <;> obtain ⟨⟨x, hx⟩, hs⟩ := hv tx htx
  · exact ⟨⟨_, hx⟩, fun i hi => by obtain ⟨y, hy⟩ := hs i hi; exact ⟨_, hy⟩⟩
  · exact ⟨⟨_, hx⟩, fun i hi => by obtain ⟨y, hy⟩ := hs i hi; exact ⟨_, hy⟩⟩
  · exact ⟨⟨_, hx⟩, fun i hi => by obtain ⟨y, hy⟩ := hs i hi; exact ⟨_, hy⟩⟩

private theorem concatNodes3_length {AN1 AN2 AN3 : Type}
    (no1 : List (Option AN1))
    (no2 : List (Option AN2)) (no3 : List (Option AN3))
    (h1 : no1.length = no2.length) (h2 : no1.length = no3.length) :
    (concatNodes3 no1 no2 no3).length = no1.length := by
  unfold concatNodes3
  rw [dite_eq_left_of_eq_true (eq_true
    (show no1.length = no2.length ∧ no2.length = no3.length from
        ⟨h1, h1.symm.trans h2⟩))]
  exact Dafny.Seq.length_gen _ _

theorem concatNodes3_getSome {AN1 AN2 AN3 : Type} (no1 : List (Option AN1))
    (no2 : List (Option AN2)) (no3 : List (Option AN3))
    (h1 : no1.length = no2.length) (h2 : no1.length = no3.length) (i : Nat)
    (v1 : AN1) (v2 : AN2) (v3 : AN3)
    (e1 : no1[i]? = some (some v1)) (e2 : no2[i]? = some (some v2))
    (e3 : no3[i]? = some (some v3)) :
    (concatNodes3 no1 no2 no3)[i]? = some (some ⟨v1, v2, v3⟩) := by
  have hi : i < no1.length := by
    rcases Nat.lt_or_ge i no1.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at e1
  rw [List.getElem?_eq_some_iff] at e1 e2 e3
  obtain ⟨_, e1⟩ := e1
  obtain ⟨_, e2⟩ := e2
  obtain ⟨_, e3⟩ := e3
  have hi3 : i < no3.length := by omega
  simp [concatNodes3, h1, h1.symm.trans h2, Dafny.Seq.gen, hi3, e1, e2, e3]

theorem concatNodes3_getNone {AN1 AN2 AN3 : Type} (no1 : List (Option AN1))
    (no2 : List (Option AN2)) (no3 : List (Option AN3))
    (h1 : no1.length = no2.length) (h2 : no1.length = no3.length) (i : Nat)
    (hi : i < no1.length)
    (e : no1[i]? = some none ∨ no2[i]? = some none ∨ no3[i]? = some none) :
    (concatNodes3 no1 no2 no3)[i]? = some none := by
  have hi2 : i < no2.length := by omega
  have hi3 : i < no3.length := by omega
  simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2,
    List.getElem?_eq_getElem hi3, Option.some.injEq] at e
  simp only [concatNodes3, h1, h1.symm.trans h2, and_self,
    dite_true, Dafny.Seq.gen,
    List.getElem?_ofFn, hi3, Fin.getElem_fin, Option.some.injEq, Fin.val_cast]
  rcases e with e | e | e <;> simp [e]

theorem nodes1_get {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3))) (i : Nat) :
    (AbstractProtocol3.nodes1 nodes)[i]? =
      nodes[i]?.map (Option.map (·.pp)) := by
  by_cases hi : i < nodes.length
  · simp only [AbstractProtocol3.nodes1, Dafny.Seq.gen,
      List.getElem?_ofFn, hi, dite_true,
      List.getElem?_eq_getElem hi, Option.map_some, Fin.getElem_fin]
    split <;> simp_all
  · simp [AbstractProtocol3.nodes1, Dafny.Seq.gen, hi]
theorem nodes2_get {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3))) (i : Nat) :
    (AbstractProtocol3.nodes2 nodes)[i]? =
      nodes[i]?.map (Option.map (·.p)) := by
  by_cases hi : i < nodes.length
  · simp only [AbstractProtocol3.nodes2, Dafny.Seq.gen,
      List.getElem?_ofFn, hi, dite_true,
      List.getElem?_eq_getElem hi, Option.map_some, Fin.getElem_fin]
    split <;> simp_all
  · simp [AbstractProtocol3.nodes2, Dafny.Seq.gen, hi]
theorem nodes3_get {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3))) (i : Nat) :
    (AbstractProtocol3.nodes3 nodes)[i]? =
      nodes[i]?.map (Option.map (·.c)) := by
  by_cases hi : i < nodes.length
  · simp only [AbstractProtocol3.nodes3, Dafny.Seq.gen,
      List.getElem?_ofFn, hi, dite_true,
      List.getElem?_eq_getElem hi, Option.map_some, Fin.getElem_fin]
    split <;> simp_all
  · simp [AbstractProtocol3.nodes3, Dafny.Seq.gen, hi]
theorem concatNodes3_cases {AN1 AN2 AN3 : Type} (no1 : List (Option AN1))
    (no2 : List (Option AN2)) (no3 : List (Option AN3))
    (h1 : no1.length = no2.length) (h2 : no1.length = no3.length)
    (h3 : no1.map Option.isSome = no2.map Option.isSome)
    (h4 : no1.map Option.isSome = no3.map Option.isSome) (i : Nat) :
    (i < no1.length ∧
      ((no1[i]? = some none ∧ no2[i]? = some none ∧ no3[i]? = some none ∧
        (concatNodes3 no1 no2 no3)[i]? = some none) ∨
      (∃ v1 v2 v3, no1[i]? = some (some v1) ∧ no2[i]? = some (some v2) ∧
        no3[i]? = some (some v3) ∧ (concatNodes3 no1 no2 no3)[i]? =
          some (some ⟨v1, v2, v3⟩))))
      ∨ (no1[i]? = none ∧ no2[i]? = none ∧ no3[i]? = none ∧
        (concatNodes3 no1 no2 no3)[i]? = none) := by
  have hl := concatNodes3_length no1 no2 no3 h1 h2
  by_cases hi : i < no1.length
  · left
    refine ⟨hi, ?_⟩
    have k1 := congrArg (·[i]?) h3
    have k2 := congrArg (·[i]?) h4
    simp only [List.getElem?_map] at k1 k2
    obtain ⟨o1, eo1⟩ : ∃ o, no1[i]? = some o := ⟨_, List.getElem?_eq_getElem hi⟩
    obtain ⟨o2, eo2⟩ : ∃ o, no2[i]? = some o :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨o3, eo3⟩ : ∃ o, no3[i]? = some o :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [eo1, eo2] at k1
    rw [eo1, eo3] at k2
    rcases o1 with _ | v1
    · left
      rcases o2 with _ | v2 <;> rcases o3 with _ | v3 <;> simp at k1 k2
      exact ⟨eo1, eo2, eo3, concatNodes3_getNone _ _ _ h1 h2 i hi (Or.inl eo1)⟩
    · right
      rcases o2 with _ | v2 <;> rcases o3 with _ | v3 <;> simp at k1 k2
      exact ⟨v1, v2, v3, eo1, eo2, eo3,
        concatNodes3_getSome _ _ _ h1 h2 i v1 v2 v3 eo1 eo2 eo3⟩
  · right
    refine ⟨List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)⟩

theorem invert_concatNodes3 {AN1 AN2 AN3 : Type} (no1 : List (Option AN1))
    (no2 : List (Option AN2)) (no3 : List (Option AN3))
    (h1 : no1.length = no2.length) (h2 : no1.length = no3.length)
    (h3 : no1.map Option.isSome = no2.map Option.isSome)
    (h4 : no1.map Option.isSome = no3.map Option.isSome) :
    AbstractProtocol3.nodes1 (concatNodes3 no1 no2 no3) = no1 ∧
    AbstractProtocol3.nodes2 (concatNodes3 no1 no2 no3) = no2 ∧
    AbstractProtocol3.nodes3 (concatNodes3 no1 no2 no3) = no3 := by
  have key := concatNodes3_cases no1 no2 no3 h1 h2 h3 h4
  refine ⟨?_, ?_, ?_⟩ <;> apply List.ext_getElem? <;> intro i <;>
    simp only [nodes1_get, nodes2_get, nodes3_get] <;>
    rcases key i with ⟨_, ⟨a, b, c, d⟩ | ⟨v1, v2, v3, a, b, c, d⟩⟩ | ⟨a, b, c, d⟩ <;>
    simp [a, b, c, d]

theorem invert_concatState3 {AS1 AS2 AS3 AN1 AN2 AN3 : Type}
    (s1 : ProofBuilder.AbstractState AS1 AN1)
    (s2 : ProofBuilder.AbstractState AS2 AN2)
    (s3 : ProofBuilder.AbstractState AS3 AN3)
    (h1 : s1.nodes.length = s2.nodes.length)
    (h2 : s1.nodes.length = s3.nodes.length)
    (h3 : ProofBuilder.honestNodes s1.nodes = ProofBuilder.honestNodes s2.nodes)
    (h4 : ProofBuilder.honestNodes s1.nodes = ProofBuilder.honestNodes s3.nodes)
    (h5 : s1.stable = s2.stable ∧ s1.stable = s3.stable)
    (h6 : s1.delay = s2.delay ∧ s1.delay = s3.delay)
    (h7 : s1.time = s2.time ∧ s1.time = s3.time) :
    AbstractProtocol3.state1 (concatState3 s1 s2 s3) = s1 ∧
    AbstractProtocol3.state2 (concatState3 s1 s2 s3) = s2 ∧
    AbstractProtocol3.state3 (concatState3 s1 s2 s3) = s3 := by
  obtain ⟨st1, nd1, ti1, ex1, no1⟩ := s1
  obtain ⟨st2, nd2, ti2, ex2, no2⟩ := s2
  obtain ⟨st3, nd3, ti3, ex3, no3⟩ := s3
  simp only at h1 h2 h3 h4 h5 h6 h7
  obtain ⟨rfl, rfl⟩ := h5
  obtain ⟨rfl, rfl⟩ := h6
  obtain ⟨rfl, rfl⟩ := h7
  rw [ProofBuilder.honestNodes_eq_map, ProofBuilder.honestNodes_eq_map] at h3 h4
  obtain ⟨e1, e2, e3⟩ := invert_concatNodes3 no1 no2 no3 h1 h2 h3 h4
  simp only [AbstractProtocol3.state1, AbstractProtocol3.state2,
    AbstractProtocol3.state3, concatState3, e1, e2, e3, and_self]

theorem wellFounded_reflect {A B : Type} (lessA : Order.T A)
    (lessB : Order.T B) (f : A → B)
    (h1 : Order.WellFounded lessB) (h2 : ∀ x y, lessA x y → lessB (f x) (f y)) :
    Order.WellFounded lessA := by
  intro tr
  obtain ⟨fn, hfn⟩ := h1 (Trace.map f tr)
  exact ⟨fun _ => fn (Trace.map f tr), fun k hk => hfn k (h2 _ _ hk)⟩

def embed3 {P1 P2 P3 : Type} (x : JoinNetwork3.Sum3 P1 P2 P3) :
    JoinNetwork2.Sum2 P1 (JoinNetwork2.Sum2 P2 P3) :=
  match x with
  | .t1 v => .t0 v
  | .t2 v => .t1 (.t0 v)
  | .t3 v => .t1 (.t1 v)

theorem less3_wellFounded {P1 P2 P3 : Type} (less1 : Order.T P1)
    (less2 : Order.T P2) (less3 : Order.T P3) (h1 : Order.WellFounded less1)
    (h2 : Order.WellFounded less2) (h3 : Order.WellFounded less3) :
    Order.WellFounded (JoinNetwork3.Less3 less1 less2 less3) := by
  have w23 := JoinNetwork2Implementation.less_wellFounded less2 less3 h2 h3
  have w := JoinNetwork2Implementation.less_wellFounded less1 _ h1 w23
  refine wellFounded_reflect _ _ embed3 w ?_
  intro x y hxy
  cases x <;> cases y <;> simp [JoinNetwork3.Less3, JoinNetwork2.Less, embed3] at hxy ⊢ <;>
    exact hxy

theorem projNodes1_get {N1 N2 N3 : Type}
    (nodes : List (Option ((N1 × N2) × N3))) (i : Nat) :
    (JoinNetwork3.projNodes1 nodes)[i]? =
      nodes[i]?.map (Option.map (·.1.1)) := by
  by_cases hi : i < nodes.length
  · simp only [JoinNetwork3.projNodes1, Dafny.Seq.gen,
      List.getElem?_ofFn, hi, dite_true,
      List.getElem?_eq_getElem hi, Option.map_some, Fin.getElem_fin]
    split <;> simp_all
  · simp [JoinNetwork3.projNodes1, Dafny.Seq.gen, hi]

theorem projNodes2_get {N1 N2 N3 : Type}
    (nodes : List (Option ((N1 × N2) × N3))) (i : Nat) :
    (JoinNetwork3.projNodes2 nodes)[i]? =
      nodes[i]?.map (Option.map (·.1.2)) := by
  by_cases hi : i < nodes.length
  · simp only [JoinNetwork3.projNodes2, Dafny.Seq.gen,
      List.getElem?_ofFn, hi, dite_true,
      List.getElem?_eq_getElem hi, Option.map_some, Fin.getElem_fin]
    split <;> simp_all
  · simp [JoinNetwork3.projNodes2, Dafny.Seq.gen, hi]

theorem projNodes3_get {N1 N2 N3 : Type}
    (nodes : List (Option ((N1 × N2) × N3))) (i : Nat) :
    (JoinNetwork3.projNodes3 nodes)[i]? = nodes[i]?.map (Option.map (·.2)) := by
  by_cases hi : i < nodes.length
  · simp only [JoinNetwork3.projNodes3, Dafny.Seq.gen,
      List.getElem?_ofFn, hi, dite_true,
      List.getElem?_eq_getElem hi, Option.map_some, Fin.getElem_fin]
    split <;> simp_all
  · simp [JoinNetwork3.projNodes3, Dafny.Seq.gen, hi]

theorem initNodes_project {PP1 PP2 PP3 N1 N2 N3 : Type}
    (i1 : Runtime.Initializer PP1 N1) (i2 : Runtime.Initializer PP2 N2)
    (i3 : Runtime.Initializer PP3 N3)
    (params : List (Option ((PP1 × PP2) × PP3))) : JoinNetwork3.projNodes1
      (EnumeratedNetwork.initNodes (ProgramBuilderSum3.init3 i1 i2 i3) params) =
      EnumeratedNetwork.initNodes i1 (params1 params) ∧ JoinNetwork3.projNodes2
      (EnumeratedNetwork.initNodes (ProgramBuilderSum3.init3 i1 i2 i3) params) =
      EnumeratedNetwork.initNodes i2 (params2 params) ∧ JoinNetwork3.projNodes3
      (EnumeratedNetwork.initNodes (ProgramBuilderSum3.init3 i1 i2 i3) params) =
      EnumeratedNetwork.initNodes i3 (params3 params) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply List.ext_getElem? <;> intro i <;>
    simp only [projNodes1_get, projNodes2_get, projNodes3_get, initNodes_get,
      params1, params2, params3, computeParams0_get, computeParams1_get] <;>
    rcases params[i]? with _ | _ | _ <;> simp [ProgramBuilderSum3.init3]

theorem projNodes1_bang {N1 N2 N3 : Type}
    (nodes : List (Option ((N1 × N2) × N3))) (i : Nat) (hi : i < nodes.length) :
    (JoinNetwork3.projNodes1 nodes)[i]! = (nodes[i]!).map (·.1.1) := by
  have h' : i < (JoinNetwork3.projNodes1 nodes).length := by
    rw [← JoinNetwork3.projNodes1_spec]; exact hi
  have := projNodes1_get nodes i
  rw [List.getElem?_eq_getElem h', List.getElem?_eq_getElem hi] at this
  simp only [Option.map_some, Option.some.injEq] at this
  rw [getElem!_pos (JoinNetwork3.projNodes1 nodes) i h',
      getElem!_pos nodes i hi, this]

theorem projNodes1_bang_get {N1 N2 N3 : Type}
    (nodes : List (Option ((N1 × N2) × N3)))
    (i : Nat) (hi : i < nodes.length) (h' : (nodes[i]!).isSome) :
    ∀ h, ((JoinNetwork3.projNodes1 nodes)[i]!).get h =
      (nodes[i]!.get h').1.1 := by
  intro h
  simp only [projNodes1_bang nodes i hi, Option.get_map]

theorem projNodes2_bang {N1 N2 N3 : Type}
    (nodes : List (Option ((N1 × N2) × N3))) (i : Nat) (hi : i < nodes.length) :
    (JoinNetwork3.projNodes2 nodes)[i]! = (nodes[i]!).map (·.1.2) := by
  have h' : i < (JoinNetwork3.projNodes2 nodes).length := by
    rw [← JoinNetwork3.projNodes2_spec]; exact hi
  have := projNodes2_get nodes i
  rw [List.getElem?_eq_getElem h', List.getElem?_eq_getElem hi] at this
  simp only [Option.map_some, Option.some.injEq] at this
  rw [getElem!_pos (JoinNetwork3.projNodes2 nodes) i h',
      getElem!_pos nodes i hi, this]

theorem projNodes2_bang_get {N1 N2 N3 : Type}
    (nodes : List (Option ((N1 × N2) × N3)))
    (i : Nat) (hi : i < nodes.length) (h' : (nodes[i]!).isSome) :
    ∀ h, ((JoinNetwork3.projNodes2 nodes)[i]!).get h =
      (nodes[i]!.get h').1.2 := by
  intro h
  simp only [projNodes2_bang nodes i hi, Option.get_map]

theorem projNodes3_bang {N1 N2 N3 : Type}
    (nodes : List (Option ((N1 × N2) × N3))) (i : Nat) (hi : i < nodes.length) :
    (JoinNetwork3.projNodes3 nodes)[i]! = (nodes[i]!).map (·.2) := by
  have h' : i < (JoinNetwork3.projNodes3 nodes).length := by
    rw [← JoinNetwork3.projNodes3_spec]; exact hi
  have := projNodes3_get nodes i
  rw [List.getElem?_eq_getElem h', List.getElem?_eq_getElem hi] at this
  simp only [Option.map_some, Option.some.injEq] at this
  rw [getElem!_pos (JoinNetwork3.projNodes3 nodes) i h',
      getElem!_pos nodes i hi, this]

theorem projNodes3_bang_get {N1 N2 N3 : Type}
    (nodes : List (Option ((N1 × N2) × N3)))
    (i : Nat) (hi : i < nodes.length) (h' : (nodes[i]!).isSome) :
    ∀ h, ((JoinNetwork3.projNodes3 nodes)[i]!).get h =
      (nodes[i]!.get h').2 := by
  intro h
  simp only [projNodes3_bang nodes i hi, Option.get_map]

theorem nodes1_honest {N1 N2 N3 : Type}
    (nodes : List (Option (JoinProgram3.X3 N1 N2 N3))) :
    ProofBuilder.honestNodes (AbstractProtocol3.nodes1 nodes) =
      ProofBuilder.honestNodes nodes := by
  rw [ProofBuilder.honestNodes_eq_map, ProofBuilder.honestNodes_eq_map]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, nodes1_get]
  rcases nodes[i]? with _ | _ | _ <;> simp

theorem crossInvar_invert
    {N1 N2 N3 M1 M2 M3 AS1 AS2 AS3 AN1 AN2 AN3 Q1 Q2 Q3 NN : Type}
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3))
    (s1 : ProofBuilder.AbstractState AS1 AN1)
    (s2 : ProofBuilder.AbstractState AS2 AN2)
    (s3 : ProofBuilder.AbstractState AS3 AN3)
    (tk1 : ProofBuilder.AbstractState AS1 AN1 → Prop)
    (tk2 : ProofBuilder.AbstractState AS2 AN2 → Prop)
    (tk3 : ProofBuilder.AbstractState AS3 AN3 → Prop)
    (qy1 : ProofBuilder.AbstractState AS1 AN1 → NodeID → Event → Q1 → Prop)
    (qy2 : ProofBuilder.AbstractState AS2 AN2 → NodeID → Event → Q2 → Prop)
    (qy3 : ProofBuilder.AbstractState AS3 AN3 → NodeID → Event → Q3 → Prop)
    (if1 : ProofBuilder.Interface N1 M1 Q1)
    (if2 : ProofBuilder.Interface N2 M2 Q2)
    (if3 : ProofBuilder.Interface N3 M3 Q3)
    (h6 : ProofBuilder.CrossInvar crypto tk1 qy1 if1 (SumCodec3.codec1 codec)
      (JoinNetwork3.projState1 codec cst) s1)
    (h7 : ProofBuilder.CrossInvar crypto tk2 qy2 if2 (SumCodec3.codec2 codec)
      (JoinNetwork3.projState2 codec cst) s2)
    (h8 : ProofBuilder.CrossInvar crypto tk3 qy3 if3 (SumCodec3.codec3 codec)
      (JoinNetwork3.projState3 codec cst) s3) :
    AbstractProtocol3.state1 (concatState3 s1 s2 s3) = s1 ∧
    AbstractProtocol3.state2 (concatState3 s1 s2 s3) = s2 ∧
    AbstractProtocol3.state3 (concatState3 s1 s2 s3) = s3 ∧
    (concatState3 s1 s2 s3).nodes.length = cst.nodes.length ∧
    ProofBuilder.honestNodes (concatState3 s1 s2 s3).nodes =
      ProofBuilder.honestNodes cst.nodes ∧
    (concatState3 s1 s2 s3).stable = cst.sched.stable ∧
    (concatState3 s1 s2 s3).delay = cst.sched.delay ∧
    (concatState3 s1 s2 s3).time = cst.sched.time := by
  obtain ⟨ph1, ph2, ph3, ah1, ah2, ah3⟩ :=
      JoinNetwork3.proj_nodes_honest cst.nodes
  obtain ⟨l1, hn1, st1, de1, ti1, -, -⟩ := h6
  obtain ⟨l2, hn2, st2, de2, ti2, -, -⟩ := h7
  obtain ⟨l3, hn3, st3, de3, ti3, -, -⟩ := h8
  simp only [JoinNetwork3.projState1, JoinNetwork3.projState2,
    JoinNetwork3.projState3,
    JoinNetwork3.scheduleFor, ← JoinNetwork3.projNodes1_spec,
      ← JoinNetwork3.projNodes2_spec,
    ← JoinNetwork3.projNodes3_spec, ah1, ah2,
      ah3] at l1 l2 l3 hn1 hn2 hn3 st1 st2 st3
  simp only [JoinNetwork3.projState1, JoinNetwork3.projState2,
    JoinNetwork3.projState3,
    JoinNetwork3.scheduleFor] at de1 de2 de3 ti1 ti2 ti3
  obtain ⟨e1, e2, e3⟩ :=
    invert_concatState3 s1 s2 s3 (l1.symm.trans l2) (l1.symm.trans l3)
    (hn1.symm.trans hn2) (hn1.symm.trans hn3)
      ⟨st1.symm.trans st2, st1.symm.trans st3⟩
    ⟨de1.symm.trans de2, de1.symm.trans de3⟩
      ⟨ti1.symm.trans ti2, ti1.symm.trans ti3⟩
  refine ⟨e1, e2, e3, ?_, ?_, st1.symm, de1.symm, ti1.symm⟩
  · simp only [concatState3]
    rw [concatNodes3_length _ _ _ (by omega) (by omega)]
    omega
  · have := congrArg (fun s => ProofBuilder.honestNodes s.nodes) e1
    simp only [AbstractProtocol3.state1, nodes1_honest] at this
    rw [hn1, this]

theorem crossInvar3
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3))
    (s1 : ProofBuilder.AbstractState S1.ExtraState S1.Node)
    (s2 : ProofBuilder.AbstractState S2.ExtraState S2.Node)
    (s3 : ProofBuilder.AbstractState S3.ExtraState S3.Node)
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params)
    (h6 : ProofBuilder.CrossInvar crypto t1.spec.vx.Tickp
      (t1.spec.vx.Qyp crypto (SumCodec3.codec1 codec) (t1.priv crypto))
        t1.prog.iface (SumCodec3.codec1 codec)
      (JoinNetwork3.projState1 codec cst) s1)
    (h7 : ProofBuilder.CrossInvar crypto t2.spec.vx.Tickp
      (t2.spec.vx.Qyp crypto (SumCodec3.codec2 codec) (t2.priv crypto))
        t2.prog.iface (SumCodec3.codec2 codec)
      (JoinNetwork3.projState2 codec cst) s2)
    (h8 : ProofBuilder.CrossInvar crypto t3.spec.vx.Tickp
      (t3.spec.vx.Qyp crypto (SumCodec3.codec3 codec) (t3.priv crypto))
        t3.prog.iface (SumCodec3.codec3 codec)
      (JoinNetwork3.projState3 codec cst) s3) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    ProofBuilder.CrossInvar crypto vx.Tickp
      (vx.Qyp crypto codec (tt.priv crypto)) tt.prog.iface codec cst
      (concatState3 s1 s2 s3) := by
  obtain ⟨i1, i2, i3, p1, p2, p3, o1, o2, o3⟩ :=
    component_okFor t1 t2 t3 crypto codec params h1 h2 h3 h4 h5
  obtain ⟨⟨sy1, tr1⟩, qe1, qv1, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨⟨sy2, tr2⟩, qe2, qv2, -⟩ := o2 ⟨p2, i2⟩
  obtain ⟨⟨sy3, tr3⟩, qe3, qv3, -⟩ := o3 ⟨p3, i3⟩
  obtain ⟨ph1, ph2, ph3, ah1, ah2, ah3⟩ :=
      JoinNetwork3.proj_nodes_honest cst.nodes
  obtain ⟨l1, hn1, st1, de1, ti1, tk1, if1⟩ := h6
  obtain ⟨l2, hn2, st2, de2, ti2, tk2, if2⟩ := h7
  obtain ⟨l3, hn3, st3, de3, ti3, tk3, if3⟩ := h8
  simp only [JoinNetwork3.projState1, JoinNetwork3.projState2,
    JoinNetwork3.projState3,
    JoinNetwork3.scheduleFor, ← JoinNetwork3.projNodes1_spec,
      ← JoinNetwork3.projNodes2_spec,
    ← JoinNetwork3.projNodes3_spec, ah1, ah2,
      ah3] at l1 l2 l3 hn1 hn2 hn3 st1 st2 st3
  simp only [JoinNetwork3.projState1, JoinNetwork3.projState2,
    JoinNetwork3.projState3,
    JoinNetwork3.scheduleFor] at de1 de2 de3 ti1 ti2 ti3
  obtain ⟨e1, e2, e3⟩ :=
    invert_concatState3 s1 s2 s3 (l1.symm.trans l2) (l1.symm.trans l3)
    (hn1.symm.trans hn2) (hn1.symm.trans hn3)
      ⟨st1.symm.trans st2, st1.symm.trans st3⟩
    ⟨de1.symm.trans de2, de1.symm.trans de3⟩
      ⟨ti1.symm.trans ti2, ti1.symm.trans ti3⟩
  have hl : (concatNodes3 s1.nodes s2.nodes s3.nodes).length =
      cst.nodes.length := by
    rw [concatNodes3_length _ _ _ (by omega) (by omega)]
    omega
  intro tt vx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hl.symm
  · have := congrArg (fun s => ProofBuilder.honestNodes s.nodes) e1
    simp only [AbstractProtocol3.state1, nodes1_honest] at this
    rw [hn1, ← this]
  · exact st1
  · exact de1
  · exact ti1
  · intro htk
    have k1 := tk1 (by
      have :=
          JoinNetwork3.tickOk_project (SumCodec3.codec1 codec) cst.sched _ htk
      simpa [JoinNetwork3.projState1, ← JoinNetwork3.projNodes1_spec]
          using this)
    have k2 := tk2 (by
      have :=
          JoinNetwork3.tickOk_project (SumCodec3.codec2 codec) cst.sched _ htk
      simpa [JoinNetwork3.projState2, ← JoinNetwork3.projNodes2_spec]
          using this)
    have k3 := tk3 (by
      have :=
          JoinNetwork3.tickOk_project (SumCodec3.codec3 codec) cst.sched _ htk
      simpa [JoinNetwork3.projState3, ← JoinNetwork3.projNodes3_spec]
          using this)
    show AbstractProtocol3.And_ _ _ _ _
    simp only [AbstractProtocol3.And_, e1, e2, e3]
    exact ⟨k1, k2, k3⟩
  · intro id evt hid
    simp only [tt, vx, treeFrom3, ProgramBuilderSum3.fold3,
      ProgramBuilderSum3.interface3,
      AbstractProtocol3.spec, AbstractProtocol3.QueryOk,
      treeFrom3Priv, e1, e2, e3, EnumeratedNetwork.procedures]
    have hid1 : id < (JoinNetwork3.projNodes1 cst.nodes).length ∧
        ((JoinNetwork3.projNodes1 cst.nodes)[id]!).isSome := by
      rw [← JoinNetwork3.projNodes1_spec, projNodes1_bang _ _ hid.1,
          Option.isSome_map]
      exact hid
    have hid2 : id < (JoinNetwork3.projNodes2 cst.nodes).length ∧
        ((JoinNetwork3.projNodes2 cst.nodes)[id]!).isSome := by
      rw [← JoinNetwork3.projNodes2_spec, projNodes2_bang _ _ hid.1,
          Option.isSome_map]
      exact hid
    have hid3 : id < (JoinNetwork3.projNodes3 cst.nodes).length ∧
        ((JoinNetwork3.projNodes3 cst.nodes)[id]!).isSome := by
      rw [← JoinNetwork3.projNodes3_spec, projNodes3_bang _ _ hid.1,
          Option.isSome_map]
      exact hid
    have a1 := if1 id evt hid1
    have a2 := if2 id evt hid2
    have a3 := if3 id evt hid3
    simp only [JoinNetwork3.projState1, JoinNetwork3.projState2,
      JoinNetwork3.projState3, JoinNetwork3.scheduleFor, ph1, ph2, ph3,
      projNodes1_bang_get cst.nodes id hid.1 hid.2,
        projNodes2_bang_get cst.nodes id hid.1 hid.2,
      projNodes3_bang_get cst.nodes id hid.1 hid.2,
        EnumeratedNetwork.procedures] at a1 a2 a3
    have q1 :=
      qe1 (cst.nodes[id]!.get hid.2).1.1 evt (EnumeratedNetwork.honestNodes cst.nodes)
      cst.sched.signed
        (if id ∈ cst.sched.donet then cst.sched.donet.get! id else 0)
    have q2 :=
      qe2 (cst.nodes[id]!.get hid.2).1.2 evt (EnumeratedNetwork.honestNodes cst.nodes)
      cst.sched.signed
        (if id ∈ cst.sched.donet then cst.sched.donet.get! id else 0)
    have q3 :=
      qe3 (cst.nodes[id]!.get hid.2).2 evt (EnumeratedNetwork.honestNodes cst.nodes)
      cst.sched.signed
        (if id ∈ cst.sched.donet then cst.sched.donet.get! id else 0)
    simp only [ProofBuilder.QueryEquivalenceAt, EnumeratedNetwork.procedures] at q1 q2 q3
    exact ⟨(qv1 _ _ _ _ _ q1).2 a1, (qv2 _ _ _ _ _ q2).2 a2,
        (qv3 _ _ _ _ _ q3).2 a3⟩

theorem composition3_refines_wellFounded
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    Order.WellFounded ((treeFrom3 t1 t2 t3).ref crypto addr params codec).Less := by
  obtain ⟨i1, i2, i3, p1, p2, p3, o1, o2, o3⟩ :=
    component_okFor t1 t2 t3 crypto codec params h1 h2 h3 h4 h5
  obtain ⟨-, -, -, ⟨w1, -, -, -⟩, -, -, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨-, -, -, ⟨w2, -, -, -⟩, -, -, -⟩ := o2 ⟨p2, i2⟩
  obtain ⟨-, -, -, ⟨w3, -, -, -⟩, -, -, -⟩ := o3 ⟨p3, i3⟩
  exact PairOrder.f_spec _ _ ⟨Orders.nat_spec, less3_wellFounded _ _ _ w1 w2 w3⟩

theorem composition3_refinesInit
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3))
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec vx.Tickp
        (ProofBuilder.InitAt params (vx.Init (tt.priv crypto) params))
      (vx.extra' crypto codec (tt.priv crypto))
        (vx.node' crypto codec (tt.priv crypto))
        (vx.Fair crypto codec (tt.priv crypto))

    let eprog :=
        ProgramCodec.program (ProofBuilder.networkProgram tt.prog) codec
    let eref := tt.ref crypto addr params codec
    SimpleInductive.RefinesInit (NetworkAbstraction.innerRefinement eref)
      (SimpleNetwork.spec eprog crypto addr params) (tspec codec) cst := by
  obtain ⟨i1, i2, i3, p1, p2, p3, o1, o2, o3⟩ :=
    component_okFor t1 t2 t3 crypto codec params h1 h2 h3 h4 h5
  obtain ⟨-, -, -, ⟨-, ri1, -, -⟩, ioi1, -, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨-, -, -, ⟨-, ri2, -, -⟩, ioi2, -, -⟩ := o2 ⟨p2, i2⟩
  obtain ⟨-, -, -, ⟨-, ri3, -, -⟩, ioi3, -, -⟩ := o3 ⟨p3, i3⟩
  intro tt vx tspec eprog eref hinit
  obtain ⟨⟨hti, hsg, hpe, hdo⟩, hnodes⟩ := hinit
  have hsg' : cst.sched.signed = ∅ := Finset.card_eq_zero.1 hsg
  have hpe' : cst.sched.pendingm = ∅ := Finset.card_eq_zero.1 hpe
  obtain ⟨n1, n2, n3⟩ :=
      initNodes_project t1.prog.init t2.prog.init t3.prog.init params
  have hI1 : EnumeratedNetwork.Init t1.prog.init (params1 params)
      (JoinNetwork3.projState1 codec cst) := by
    refine ⟨⟨hti, ?_, ?_, hdo⟩, ?_⟩
    · simp [JoinNetwork3.projState1, JoinNetwork3.scheduleFor, hsg',
        NetworkAbstraction.signedFilter]
    · simp [JoinNetwork3.projState1, JoinNetwork3.scheduleFor, hpe',
          JoinNetwork3.pendingFor]
    · simp only [JoinNetwork3.projState1]
      rw [← n1, hnodes]
      rfl
  have hI2 : EnumeratedNetwork.Init t2.prog.init (params2 params)
      (JoinNetwork3.projState2 codec cst) := by
    refine ⟨⟨hti, ?_, ?_, hdo⟩, ?_⟩
    · simp [JoinNetwork3.projState2, JoinNetwork3.scheduleFor, hsg',
        NetworkAbstraction.signedFilter]
    · simp [JoinNetwork3.projState2, JoinNetwork3.scheduleFor, hpe',
          JoinNetwork3.pendingFor]
    · simp only [JoinNetwork3.projState2]
      rw [← n2, hnodes]
      rfl
  have hI3 : EnumeratedNetwork.Init t3.prog.init (params3 params)
      (JoinNetwork3.projState3 codec cst) := by
    refine ⟨⟨hti, ?_, ?_, hdo⟩, ?_⟩
    · simp [JoinNetwork3.projState3, JoinNetwork3.scheduleFor, hsg',
        NetworkAbstraction.signedFilter]
    · simp [JoinNetwork3.projState3, JoinNetwork3.scheduleFor, hpe',
          JoinNetwork3.pendingFor]
    · simp only [JoinNetwork3.projState3]
      rw [← n3, hnodes]
      rfl
  obtain ⟨v1, a1⟩ := ri1 _ hI1
  obtain ⟨v2, a2⟩ := ri2 _ hI2
  obtain ⟨v3, a3⟩ := ri3 _ hI3
  have x1 := ioi1 _ ⟨hI1, hI1.1⟩
  have x2 := ioi2 _ ⟨hI2, hI2.1⟩
  have x3 := ioi3 _ ⟨hI3, hI3.1⟩
  obtain ⟨e1, e2, e3, -, hh, -, -, et⟩ :=
    crossInvar_invert crypto codec cst _ _ _ _ _ _ _ _ _ _ _ _ x1 x2 x3
  refine ⟨⟨v1, v2, v3, x1, x2, x3, ?_⟩, ?_⟩
  · intro evt he
    rw [hpe'] at he
    simp at he
  · refine ⟨et.trans hti, ?_, ?_⟩
    ·
      simp only [eref, tt, treeFrom3, treeFrom3Refinement,
          NetworkAbstraction.innerRefinement]
      rw [hh, hnodes]
      exact ProofBuilder.honestNodes_initNodes _ _
    refine ⟨fun _ _ _ => rfl, ?_⟩
    show AbstractProtocol3.And_ _ _ _ _
    simp only [AbstractProtocol3.And_]
    simp only [eref, tt, treeFrom3, treeFrom3Refinement,
        NetworkAbstraction.innerRefinement]
    rw [e1, e2, e3]
    exact ⟨a1.2.2, a2.2.2, a3.2.2⟩

theorem event_agree {M1 M2 M3 C1 C2 C3 NN : Type} (crypto : Cryptosystem NN)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctr : EnumeratedNetwork.Transition (JoinProgram3.X3 C1 C2 C3) NN)
    (h : match ctr with | .local_ .. => True | _ => False) :
    ProgramBuilderSum3.eventFor codec.dec 1
      (EnumeratedNetwork.transitionEvent crypto ctr) =
      EnumeratedNetwork.transitionEvent crypto (AbstractProtocol3.lockstep1 codec ctr) ∧
    ProgramBuilderSum3.eventFor codec.dec 2
      (EnumeratedNetwork.transitionEvent crypto ctr) =
      EnumeratedNetwork.transitionEvent crypto (AbstractProtocol3.lockstep2 codec ctr) ∧
    ProgramBuilderSum3.eventFor codec.dec 3
      (EnumeratedNetwork.transitionEvent crypto ctr) = EnumeratedNetwork.transitionEvent crypto
        (AbstractProtocol3.lockstep3 codec ctr) := by
  rcases ctr with g | ⟨dest, ctx, l⟩
  · exact absurd h id
  rcases l with _ | time | ⟨created, src, msg, presigs⟩
  · simp [ProgramBuilderSum3.eventFor, EnumeratedNetwork.transitionEvent,
      AbstractProtocol3.lockstep1,
      AbstractProtocol3.lockstep2, AbstractProtocol3.lockstep3]
  · simp [ProgramBuilderSum3.eventFor, EnumeratedNetwork.transitionEvent,
      AbstractProtocol3.lockstep1,
      AbstractProtocol3.lockstep2, AbstractProtocol3.lockstep3]
  · simp only [ProgramBuilderSum3.eventFor, EnumeratedNetwork.transitionEvent,
      AbstractProtocol3.lockstep1,
      AbstractProtocol3.lockstep2, AbstractProtocol3.lockstep3]
    rcases hd : codec.dec msg with _ | (v | v | v) <;>
      simp [ProgramBuilderSum3.tagOf]

theorem transitionOk_agree {N1 N2 N3 M1 M2 M3 C1 C2 C3 NN : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3))
    (ctr : EnumeratedNetwork.Transition (JoinProgram3.X3 C1 C2 C3) NN)
    (h : match ctr with | .local_ .. => True | _ => False) :
    (EnumeratedNetwork.TransitionOk cst ctr ↔
      EnumeratedNetwork.TransitionOk (JoinNetwork3.projState1 codec cst)
        (AbstractProtocol3.lockstep1 codec ctr)) ∧
    (EnumeratedNetwork.TransitionOk cst ctr ↔
      EnumeratedNetwork.TransitionOk (JoinNetwork3.projState2 codec cst)
        (AbstractProtocol3.lockstep2 codec ctr)) ∧
    (EnumeratedNetwork.TransitionOk cst ctr ↔
      EnumeratedNetwork.TransitionOk (JoinNetwork3.projState3 codec cst)
        (AbstractProtocol3.lockstep3 codec ctr)) ∧
    (match ctr with
     | .local_ dest _ _ => EnumeratedNetwork.TransitionOk cst ctr →
         cst.nodes[dest]!.isSome
     | _ => True) := by
  rcases ctr with g | ⟨dest, ctx, l⟩
  · exact absurd h id
  have k : ∀ (P : Prop),
      (dest < cst.nodes.length → (P ↔ (cst.nodes[dest]!).isSome = true)) →
      ((dest < cst.nodes.length ∧ (cst.nodes[dest]!).isSome = true ∧
        (match l with | .timeout time => time ≤ cst.sched.time | _ => True)) ↔
      (dest < cst.nodes.length ∧ P ∧
        (match l with | .timeout time => time ≤ cst.sched.time | _ => True))) :=
          by
    intro P hP
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨a, (hP a).2 b, c⟩
    · rintro ⟨a, b, c⟩; exact ⟨a, (hP a).1 b, c⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := k (((JoinNetwork3.projNodes1 cst.nodes)[dest]!).isSome = true)
      (fun hd => by rw [projNodes1_bang _ _ hd, Option.isSome_map])
    rcases l with _ | time | ⟨created, src, msg, presigs⟩ <;>
      simp only [EnumeratedNetwork.TransitionOk, AbstractProtocol3.lockstep1,
                              JoinNetwork3.projState1,
        JoinNetwork3.scheduleFor, ← JoinNetwork3.projNodes1_spec] at this ⊢
    · exact this
    · exact this
    · rcases hd : codec.dec msg with _ | (v | v | v) <;> exact this
  · have := k (((JoinNetwork3.projNodes2 cst.nodes)[dest]!).isSome = true)
      (fun hd => by rw [projNodes2_bang _ _ hd, Option.isSome_map])
    rcases l with _ | time | ⟨created, src, msg, presigs⟩ <;>
      simp only [EnumeratedNetwork.TransitionOk, AbstractProtocol3.lockstep2,
                              JoinNetwork3.projState2,
        JoinNetwork3.scheduleFor, ← JoinNetwork3.projNodes2_spec] at this ⊢
    · exact this
    · exact this
    · rcases hd : codec.dec msg with _ | (v | v | v) <;> exact this
  · have := k (((JoinNetwork3.projNodes3 cst.nodes)[dest]!).isSome = true)
      (fun hd => by rw [projNodes3_bang _ _ hd, Option.isSome_map])
    rcases l with _ | time | ⟨created, src, msg, presigs⟩ <;>
      simp only [EnumeratedNetwork.TransitionOk, AbstractProtocol3.lockstep3,
                              JoinNetwork3.projState3,
        JoinNetwork3.scheduleFor, ← JoinNetwork3.projNodes3_spec] at this ⊢
    · exact this
    · exact this
    · rcases hd : codec.dec msg with _ | (v | v | v) <;> exact this
  · intro hok
    exact hok.2.1

theorem mem_pendingFor {M : Type} (c : Codec.Bytes M)
    (p : Finset EnumeratedNetwork.MessageEvent) (e : EnumeratedNetwork.MessageEvent) :
    e ∈ JoinNetwork3.pendingFor c p ↔ e ∈ p ∧ (c.dec e.msg).isSome := by
  simp only [JoinNetwork3.pendingFor, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e', ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨e, ⟨h1, h2⟩, rfl⟩

theorem pendingFor_remove_absent {M : Type} (c : Codec.Bytes M)
    (p : Finset EnumeratedNetwork.MessageEvent)
    (e : EnumeratedNetwork.MessageEvent) (h : (c.dec e.msg) = none) :
    JoinNetwork3.pendingFor c p \ {e} = JoinNetwork3.pendingFor c p := by
  rw [Finset.sdiff_singleton_eq_erase]
  apply Finset.erase_eq_of_notMem
  rw [mem_pendingFor]
  simp [h]

theorem schedHandle_project {N1 N2 N3 M1 M2 M3 C1 C2 C3 NN : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3))
    (ctr : EnumeratedNetwork.Transition (JoinProgram3.X3 C1 C2 C3) NN)
    (h : match ctr with | .local_ .. => True | _ => False) :
    JoinNetwork3.scheduleFor (SumCodec3.codec1 codec)
      (EnumeratedNetwork.schedHandle cst.sched ctr) = EnumeratedNetwork.schedHandle
        (JoinNetwork3.scheduleFor (SumCodec3.codec1 codec) cst.sched)
        (AbstractProtocol3.lockstep1 codec ctr) ∧
    JoinNetwork3.scheduleFor (SumCodec3.codec2 codec)
      (EnumeratedNetwork.schedHandle cst.sched ctr) = EnumeratedNetwork.schedHandle
        (JoinNetwork3.scheduleFor (SumCodec3.codec2 codec) cst.sched)
        (AbstractProtocol3.lockstep2 codec ctr) ∧
    JoinNetwork3.scheduleFor (SumCodec3.codec3 codec)
      (EnumeratedNetwork.schedHandle cst.sched ctr) = EnumeratedNetwork.schedHandle
        (JoinNetwork3.scheduleFor (SumCodec3.codec3 codec) cst.sched)
        (AbstractProtocol3.lockstep3 codec ctr) := by
  rcases ctr with g | ⟨dest, ctx, l⟩
  · exact absurd h id
  rcases l with _ | time | ⟨created, src, msg, presigs⟩
  · simp [EnumeratedNetwork.schedHandle, AbstractProtocol3.lockstep1,
      AbstractProtocol3.lockstep2, AbstractProtocol3.lockstep3]
  · refine ⟨?_, ?_, ?_⟩ <;>
    simp only [EnumeratedNetwork.schedHandle, AbstractProtocol3.lockstep1,
      AbstractProtocol3.lockstep2,
      AbstractProtocol3.lockstep3, JoinNetwork3.scheduleFor] <;>
    split_ifs <;> simp_all
  · refine ⟨?_, ?_, ?_⟩ <;>
    simp only [EnumeratedNetwork.schedHandle, AbstractProtocol3.lockstep1,
      AbstractProtocol3.lockstep2,
      AbstractProtocol3.lockstep3, JoinNetwork3.scheduleFor,
        JoinNetwork3.pendingFor_remove] <;>
    rcases hd : codec.dec msg with _ | (v | v | v) <;>
    simp only [ite_true, ite_false, Bool.false_eq_true] <;>
    rw [pendingFor_remove_absent] <;>
    simp [SumCodec3.codec1, SumCodec3.codec2, SumCodec3.codec3,
      AbstractProtocol3.decode1,
      AbstractProtocol3.decode2, AbstractProtocol3.decode3, hd]

theorem schedTransmit_project {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    {M1 M2 M3 : Type} [DecidableEq M1]
    [DecidableEq M2] [DecidableEq M3]
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (sched : EnumeratedNetwork.Schedule)
    (b1 : Buffer) (b2 : Buffer) (b3 : Buffer)
    (src : Nat) (h1 : Codec.Invertible codec)
    (h2 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec3.codec1 codec) b1)
    (h3 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec3.codec2 codec) b2)
    (h4 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec3.codec3 codec) b3) :
    JoinNetwork3.scheduleFor (SumCodec3.codec1 codec)
        (EnumeratedNetwork.schedTransmit crypto addr sched (b1 ∪ b2 ∪ b3) src) = EnumeratedNetwork.schedTransmit crypto
        addr (JoinNetwork3.scheduleFor (SumCodec3.codec1 codec) sched) b1 src ∧
    JoinNetwork3.scheduleFor (SumCodec3.codec2 codec)
        (EnumeratedNetwork.schedTransmit crypto addr sched (b1 ∪ b2 ∪ b3) src) = EnumeratedNetwork.schedTransmit crypto
        addr (JoinNetwork3.scheduleFor (SumCodec3.codec2 codec) sched) b2 src ∧
    JoinNetwork3.scheduleFor (SumCodec3.codec3 codec)
        (EnumeratedNetwork.schedTransmit crypto addr sched (b1 ∪ b2 ∪ b3) src) = EnumeratedNetwork.schedTransmit crypto
        addr (JoinNetwork3.scheduleFor (SumCodec3.codec3 codec) sched) b3 src := by
  obtain ⟨a11, a12, a13, a14, a15, a16, -⟩ :=
      buffer_projection1 crypto (addr := addr) codec b1 src sched.time h1 h2
  obtain ⟨a21, a22, a23, a24, a25, a26, -⟩ :=
      buffer_projection2 crypto (addr := addr) codec b2 src sched.time h1 h3
  obtain ⟨a31, a32, a33, a34, a35, a36, -⟩ :=
      buffer_projection3 crypto (addr := addr) codec b3 src sched.time h1 h4
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [EnumeratedNetwork.schedTransmit, sealMessages_union,
    transmitMessages_union] <;>
  split <;>
  simp only [JoinNetwork3.scheduleFor, signedFilter_union,
    JoinNetwork3.pendingFor_union, Finset.union_empty, Finset.empty_union,
      Bool.false_eq_true,
    ↓reduceIte, *]

theorem step_commute_global
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3} (t1 : ProofBuilder.Tree N1 NN O1 S1)
    (t2 : ProofBuilder.Tree N2 NN O2 S2) (t3 : ProofBuilder.Tree N3 NN O3 S3)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3))
    (ctr : EnumeratedNetwork.Transition (JoinProgram3.X3 S1.Context S2.Context S3.Context)
        NN) (h1 : EnumeratedNetwork.Handler N1 S1.Context NN)
    (h2 : EnumeratedNetwork.Handler N2 S2.Context NN)
    (h3 : EnumeratedNetwork.Handler N3 S3.Context NN)
    (H : EnumeratedNetwork.Handler ((N1 × N2) × N3)
        (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN)
    (hg : match ctr with | .global _ => True | _ => False)
    (hok : EnumeratedNetwork.TransitionOk cst ctr) :
    EnumeratedNetwork.TransitionOk (JoinNetwork3.projState1 codec cst)
      (AbstractProtocol3.lockstep1 codec ctr) ∧
    EnumeratedNetwork.TransitionOk (JoinNetwork3.projState2 codec cst)
      (AbstractProtocol3.lockstep2 codec ctr) ∧
    EnumeratedNetwork.TransitionOk (JoinNetwork3.projState3 codec cst)
      (AbstractProtocol3.lockstep3 codec ctr) ∧
    JoinNetwork3.projState1 codec (EnumeratedNetwork.nextState crypto addr H cst ctr) =
      EnumeratedNetwork.nextState crypto addr h1 (JoinNetwork3.projState1 codec cst)
        (AbstractProtocol3.lockstep1 codec ctr) ∧
    JoinNetwork3.projState2 codec (EnumeratedNetwork.nextState crypto addr H cst ctr) =
      EnumeratedNetwork.nextState crypto addr h2 (JoinNetwork3.projState2 codec cst)
        (AbstractProtocol3.lockstep2 codec ctr) ∧
    JoinNetwork3.projState3 codec (EnumeratedNetwork.nextState crypto addr H cst ctr) =
      EnumeratedNetwork.nextState crypto addr h3 (JoinNetwork3.projState3 codec cst)
        (AbstractProtocol3.lockstep3 codec ctr) ∧
    (EnumeratedNetwork.nextState crypto addr H cst ctr).sched.pendingm =
      cst.sched.pendingm := by
  rcases ctr with g | ⟨dest, ctx, l⟩
  swap
  · exact absurd hg id
  have ok1 : EnumeratedNetwork.TransitionOk (JoinNetwork3.projState1 codec cst)
      (AbstractProtocol3.lockstep1 codec
        (.global g : EnumeratedNetwork.Transition
            (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN)) := by
    intro ht
    have := JoinNetwork3.tickOk_project (SumCodec3.codec1 codec)
        cst.sched _ (hok ht)
    simpa [JoinNetwork3.projState1, ← JoinNetwork3.projNodes1_spec] using this
  have ok2 : EnumeratedNetwork.TransitionOk (JoinNetwork3.projState2 codec cst)
      (AbstractProtocol3.lockstep2 codec
        (.global g : EnumeratedNetwork.Transition
            (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN)) := by
    intro ht
    have := JoinNetwork3.tickOk_project (SumCodec3.codec2 codec)
        cst.sched _ (hok ht)
    simpa [JoinNetwork3.projState2, ← JoinNetwork3.projNodes2_spec] using this
  have ok3 : EnumeratedNetwork.TransitionOk (JoinNetwork3.projState3 codec cst)
      (AbstractProtocol3.lockstep3 codec
        (.global g : EnumeratedNetwork.Transition
            (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN)) := by
    intro ht
    have := JoinNetwork3.tickOk_project (SumCodec3.codec3 codec)
        cst.sched _ (hok ht)
    simpa [JoinNetwork3.projState3, ← JoinNetwork3.projNodes3_spec] using this
  refine ⟨ok1, ok2, ok3, ?_⟩
  simp only [EnumeratedNetwork.nextState, hok, ok1, ok2, ok3]
  rcases g <;> simp [AbstractProtocol3.lockstep1, AbstractProtocol3.lockstep2,
    AbstractProtocol3.lockstep3, JoinNetwork3.projState1,
      JoinNetwork3.projState2,
    JoinNetwork3.projState3, JoinNetwork3.scheduleFor]

theorem nextState_ctx_insensitive {N C NN : Type}
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (h : EnumeratedNetwork.Handler N C NN)
    (st : EnumeratedNetwork.State N) (tr : EnumeratedNetwork.Transition C NN)
    (tr' : EnumeratedNetwork.Transition C NN)
    (h1 : (match tr with | .local_ .. => True | _ => False) ∧
      (match tr' with | .local_ .. => True | _ => False))
    (h2 : match tr,
        tr' with | .local_ d _ _, .local_ d' _ _ => d = d' | _, _ => False)
    (h3 : match tr,
        tr' with | .local_ _ _ l, .local_ _ _ l' => l = l' | _, _ => False)
    (h4 : ¬ EnumeratedNetwork.TransitionOk st tr) :
    ¬ EnumeratedNetwork.TransitionOk st tr' ∧
    EnumeratedNetwork.nextState crypto addr h st tr = EnumeratedNetwork.nextState crypto addr h st tr' := by
  rcases tr with g | ⟨d, c, l⟩
  · exact absurd h1.1 id
  rcases tr' with g' | ⟨d', c', l'⟩
  · exact absurd h1.2 id
  simp only at h2 h3
  subst h2 h3
  have e : ¬ EnumeratedNetwork.TransitionOk st
      (EnumeratedNetwork.Transition.local_ d c' l : EnumeratedNetwork.Transition C NN) := h4
  refine ⟨e, ?_⟩
  simp only [EnumeratedNetwork.nextState, h4, e, not_false_eq_true, dite_true]
  rcases l <;> rfl

theorem nextState_not_ok_local {N C NN : Type} (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (h : EnumeratedNetwork.Handler N C NN) (st : EnumeratedNetwork.State N)
    (tr : EnumeratedNetwork.Transition C NN)
    (hl : match tr with | .local_ .. => True | _ => False)
    (hn : ¬ EnumeratedNetwork.TransitionOk st tr) :
    EnumeratedNetwork.nextState crypto addr h st tr =
      { st with sched := EnumeratedNetwork.schedHandle st.sched tr } := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact absurd hl id
  simp only [EnumeratedNetwork.nextState, hn, not_false_eq_true, dite_true]
  rcases l <;> rfl

theorem lockstep_local {NN M1 M2 M3 C1 C2 C3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (dest : Nat)
    (ctx : JoinProgram3.X3 C1 C2 C3) (l : EnumeratedNetwork.LocalTransition NN) :
    (∃ l1, AbstractProtocol3.lockstep1 codec (.local_ dest ctx l) =
        .local_ dest ctx.pp l1) ∧
    (∃ l2, AbstractProtocol3.lockstep2 codec (.local_ dest ctx l) =
        .local_ dest ctx.p l2) ∧
    (∃ l3, AbstractProtocol3.lockstep3 codec (.local_ dest ctx l) = .local_ dest
        ctx.c l3) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  rcases l with _ | time | ⟨created, src, msg, presigs⟩ <;>
  simp only [AbstractProtocol3.lockstep1, AbstractProtocol3.lockstep2,
    AbstractProtocol3.lockstep3] <;>
  first
  | exact ⟨_, rfl⟩
  | (split <;> exact ⟨_, rfl⟩)

theorem step_commute_local
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3))
    (ctr : EnumeratedNetwork.Transition (JoinProgram3.X3 S1.Context S2.Context S3.Context)
        NN) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params)
    (h6 : match ctr with | .local_ .. => True | _ => False)
    (h7 : ∀ evt, evt ∈ cst.sched.pendingm → (codec.dec evt.msg).isSome) :
    (let tt := treeFrom3 t1 t2 t3
     let H := tt.prog.handle codec
     let cst'' := EnumeratedNetwork.nextState crypto addr H cst ctr
     ∀ evt, evt ∈ cst''.sched.pendingm → (codec.dec evt.msg).isSome) ∧
    (let tt := treeFrom3 t1 t2 t3
     let H := tt.prog.handle codec
     let h1 := t1.prog.handle (SumCodec3.codec1 codec)
     let h2 := t2.prog.handle (SumCodec3.codec2 codec)
     let h3 := t3.prog.handle (SumCodec3.codec3 codec)
     let cst' := EnumeratedNetwork.nextState crypto addr H cst ctr
     JoinNetwork3.projState1 codec cst' =
       EnumeratedNetwork.nextState crypto addr h1 (JoinNetwork3.projState1 codec cst)
         (AbstractProtocol3.lockstep1 codec ctr) ∧
     JoinNetwork3.projState2 codec cst' =
       EnumeratedNetwork.nextState crypto addr h2 (JoinNetwork3.projState2 codec cst)
         (AbstractProtocol3.lockstep2 codec ctr) ∧
     JoinNetwork3.projState3 codec cst' =
       EnumeratedNetwork.nextState crypto addr h3 (JoinNetwork3.projState3 codec cst)
         (AbstractProtocol3.lockstep3 codec ctr)) := by
  obtain ⟨i1, i2, i3, p1, p2, p3, o1, o2, o3⟩ :=
    component_okFor t1 t2 t3 crypto codec params h1 h2 h3 h4 h5
  obtain ⟨-, -, -, -, -, -, v1⟩ := o1 ⟨p1, i1⟩
  obtain ⟨-, -, -, -, -, -, v2⟩ := o2 ⟨p2, i2⟩
  obtain ⟨-, -, -, -, -, -, v3⟩ := o3 ⟨p3, i3⟩
  rcases ctr with g | ⟨dest, ctx, l⟩
  · exact absurd h6 id
  obtain ⟨tok1, tok2, tok3, -⟩ :=
      transitionOk_agree codec cst (.local_ dest ctx l) trivial
  obtain ⟨sh1, sh2, sh3⟩ :=
      schedHandle_project codec cst (.local_ dest ctx l) trivial
  obtain ⟨ev1, ev2, ev3⟩ :=
      event_agree crypto codec (.local_ dest ctx l) trivial
  obtain ⟨⟨l1, hl1⟩, ⟨l2, hl2⟩, ⟨l3, hl3⟩⟩ := lockstep_local codec dest ctx l
  rw [hl1] at tok1 sh1 ev1 ⊢
  rw [hl2] at tok2 sh2 ev2 ⊢
  rw [hl3] at tok3 sh3 ev3 ⊢
  by_cases hok : EnumeratedNetwork.TransitionOk cst (.local_ dest ctx l)
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hok.2.1
    have hd : dest < cst.nodes.length := hok.1
    have hn1 : (JoinNetwork3.projState1 codec cst).nodes[dest]! =
        some n.1.1 := by
      simp only [JoinNetwork3.projState1, projNodes1_bang _ _ hd, hn,
          Option.map_some]
    have hn2 : (JoinNetwork3.projState2 codec cst).nodes[dest]! =
        some n.1.2 := by
      simp only [JoinNetwork3.projState2, projNodes2_bang _ _ hd, hn,
          Option.map_some]
    have hn3 : (JoinNetwork3.projState3 codec cst).nodes[dest]! = some n.2 := by
      simp only [JoinNetwork3.projState3, projNodes3_bang _ _ hd, hn,
          Option.map_some]
    obtain ⟨ph1, ph2, ph3, -, -, -⟩ := JoinNetwork3.proj_nodes_honest cst.nodes
    simp only
    rw [JoinNetwork2Implementation.nextState_local_ok crypto _ _ cst dest
      ctx l hok n hn,
      JoinNetwork2Implementation.nextState_local_ok crypto _ _ _ dest ctx.pp l1
        (tok1.1 hok) _ hn1,
      JoinNetwork2Implementation.nextState_local_ok crypto _ _ _ dest ctx.p l2
        (tok2.1 hok) _ hn2,
      JoinNetwork2Implementation.nextState_local_ok crypto _ _ _ dest ctx.c l3
        (tok3.1 hok) _ hn3]
    have sg1 :
        (JoinNetwork3.scheduleFor (SumCodec3.codec1 codec) cst.sched).signed =
        NetworkAbstraction.signedFilter (SumCodec3.codec1 codec)
          cst.sched.signed := rfl
    have sg2 :
        (JoinNetwork3.scheduleFor (SumCodec3.codec2 codec) cst.sched).signed =
        NetworkAbstraction.signedFilter (SumCodec3.codec2 codec)
          cst.sched.signed := rfl
    have sg3 :
        (JoinNetwork3.scheduleFor (SumCodec3.codec3 codec) cst.sched).signed =
        NetworkAbstraction.signedFilter (SumCodec3.codec3 codec)
          cst.sched.signed := rfl
    have dn1 :
        (JoinNetwork3.scheduleFor (SumCodec3.codec1 codec) cst.sched).donet =
        cst.sched.donet := rfl
    have dn2 :
        (JoinNetwork3.scheduleFor (SumCodec3.codec2 codec) cst.sched).donet =
        cst.sched.donet := rfl
    have dn3 :
        (JoinNetwork3.scheduleFor (SumCodec3.codec3 codec) cst.sched).donet =
        cst.sched.donet := rfl
    simp only [JoinNetwork2Implementation.localInput, JoinNetwork3.projState1,
      JoinNetwork3.projState2, JoinNetwork3.projState3, ph1, ph2, ph3, sg1,
        sg2, sg3, dn1, dn2,
      dn3, ← ev1, ← ev2, ← ev3, treeFrom3, ProgramBuilderSum3.fold3,
        ProgramBuilderSum3.handle3]
    generalize
        (if dest ∈ cst.sched.donet then cst.sched.donet.get! dest else 0) = T
    generalize EnumeratedNetwork.transitionEvent crypto
        (EnumeratedNetwork.Transition.local_ dest ctx l) = E
    obtain ⟨-, b1, c1, -⟩ :=
      handle_canonical (t1.prog.handle (SumCodec3.codec1 codec)) crypto _ _
      n.1.1 ctx.pp ctx.pp (ProgramBuilderSum3.eventFor codec.dec 1 E)
      (EnumeratedNetwork.honestNodes cst.nodes) cst.sched.signed _ T ∅ v1
        (signedFilter_idem _ _)
    obtain ⟨a2, -, -, -⟩ :=
      handle_canonical (t2.prog.handle (SumCodec3.codec2 codec)) crypto _ _
      n.1.2 ctx.p ctx.p (ProgramBuilderSum3.eventFor codec.dec 2 E)
      (EnumeratedNetwork.honestNodes cst.nodes) cst.sched.signed cst.sched.signed T
      (t1.prog.handle (SumCodec3.codec1 codec) n.1.1
        { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes cst.nodes)
            cst.sched.signed T,
          env := ∅, ctx := ctx.pp, evt :=
            ProgramBuilderSum3.eventFor codec.dec 1 E }).2 v2 rfl
    obtain ⟨-, b2, c2, -⟩ :=
      handle_canonical (t2.prog.handle (SumCodec3.codec2 codec)) crypto _ _
      n.1.2 ctx.p ctx.p (ProgramBuilderSum3.eventFor codec.dec 2 E)
      (EnumeratedNetwork.honestNodes cst.nodes) cst.sched.signed _ T ∅ v2
        (signedFilter_idem _ _)
    obtain ⟨a3, -, -, -⟩ :=
      handle_canonical (t3.prog.handle (SumCodec3.codec3 codec)) crypto _ _
      n.2 ctx.c ctx.c (ProgramBuilderSum3.eventFor codec.dec 3 E)
      (EnumeratedNetwork.honestNodes cst.nodes) cst.sched.signed cst.sched.signed T
      ((t1.prog.handle (SumCodec3.codec1 codec) n.1.1
         { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes cst.nodes)
             cst.sched.signed T,
           env := ∅, ctx := ctx.pp, evt :=
             ProgramBuilderSum3.eventFor codec.dec 1 E }).2 ∪
        (t2.prog.handle (SumCodec3.codec2 codec) n.1.2
          { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes cst.nodes)
              cst.sched.signed T,
            env := ∅, ctx := ctx.p, evt :=
              ProgramBuilderSum3.eventFor codec.dec 2 E }).2) v3 rfl
    obtain ⟨-, b3, c3, -⟩ :=
      handle_canonical (t3.prog.handle (SumCodec3.codec3 codec)) crypto _ _
      n.2 ctx.c ctx.c (ProgramBuilderSum3.eventFor codec.dec 3 E)
      (EnumeratedNetwork.honestNodes cst.nodes) cst.sched.signed _ T ∅ v3
        (signedFilter_idem _ _)
    rw [b1, b2, b3, a2]
    simp only
    rw [a3]
    simp only [Finset.empty_union]
    generalize (t1.prog.handle (SumCodec3.codec1 codec) n.1.1
        { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes cst.nodes)
            cst.sched.signed T,
          env := ∅, ctx := ctx.pp, evt :=
            ProgramBuilderSum3.eventFor codec.dec 1 E }) = X1
      at c1 ⊢
    generalize (t2.prog.handle (SumCodec3.codec2 codec) n.1.2
        { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes cst.nodes)
            cst.sched.signed T,
          env := ∅, ctx := ctx.p, evt :=
            ProgramBuilderSum3.eventFor codec.dec 2 E }) = X2
      at c2 ⊢
    generalize (t3.prog.handle (SumCodec3.codec3 codec) n.2
        { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes cst.nodes)
            cst.sched.signed T,
          env := ∅, ctx := ctx.c, evt :=
            ProgramBuilderSum3.eventFor codec.dec 3 E }) = X3
      at c3 ⊢
    obtain ⟨u1, u2, u3⟩ :=
        JoinNetwork3.proj_nodes_update cst.nodes dest ((X1.1, X2.1), X3.1) hd
    obtain ⟨s1, s2, s3⟩ := schedTransmit_project crypto codec
      (EnumeratedNetwork.schedHandle cst.sched (EnumeratedNetwork.Transition.local_ dest ctx l))
        X1.2 X2.2 X3.2 dest h4
      c1 c2 c3
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro evt he
      simp only [EnumeratedNetwork.schedTransmit] at he
      split at he
      · rcases Finset.mem_union.1 he with he | he
        · exact h7 evt (schedHandle_pending_subset _ _ he)
        rw [transmitMessages_union, transmitMessages_union] at he
        rcases Finset.mem_union.1 he with he | he
        rcases Finset.mem_union.1 he with he | he
        · exact (buffer_projection1 crypto (addr := addr) codec X1.2 dest _ h4 c1).2.2.2.2.2.2 evt he
        · exact (buffer_projection2 crypto (addr := addr) codec X2.2 dest _ h4 c2).2.2.2.2.2.2 evt he
        · exact (buffer_projection3 crypto (addr := addr) codec X3.2 dest _ h4 c3).2.2.2.2.2.2 evt he
      · exact h7 evt (schedHandle_pending_subset _ _ he)
    · rw [u1, s1, sh1]
    · rw [u2, s2, sh2]
    · rw [u3, s3, sh3]

  · have n1 := fun h => hok (tok1.2 h)
    have n2 := fun h => hok (tok2.2 h)
    have n3 := fun h => hok (tok3.2 h)
    simp only
    rw [nextState_not_ok_local _ _ _ _ trivial hok, nextState_not_ok_local _ _
      _ _ trivial n1,
      nextState_not_ok_local _ _ _ _ trivial n2, nextState_not_ok_local _ _
        _ _ trivial n3]
    refine
        ⟨fun evt he => h7 evt (schedHandle_pending_subset _ _ he), ?_, ?_, ?_⟩
    · simp only [JoinNetwork3.projState1, sh1]
    · simp only [JoinNetwork3.projState2, sh2]
    · simp only [JoinNetwork3.projState3, sh3]

theorem next_global_concat
    {NN M1 M2 M3 C1 C2 C3 S1 S2 S3 N1 N2 N3 T1 T2 T3 : Type}
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : JoinProgram3.X3 C1 C2 C3)
    (tk1 : ProofBuilder.AbstractState S1 N1 → Prop)
    (tk2 : ProofBuilder.AbstractState S2 N2 → Prop)
    (tk3 : ProofBuilder.AbstractState S3 N3 → Prop)
    (ex1 : ProofBuilder.AbstractState S1 N1 →
      AbstractNetwork.Transition C1 NN T1 → S1)
    (ex2 : ProofBuilder.AbstractState S2 N2 →
      AbstractNetwork.Transition C2 NN T2 → S2)
    (ex3 : ProofBuilder.AbstractState S3 N3 →
      AbstractNetwork.Transition C3 NN T3 → S3)
    (nd1 : ProofBuilder.AbstractState S1 N1 →
      AbstractNetwork.Transition C1 NN T1 → NodeID → N1 → N1)
    (nd2 : ProofBuilder.AbstractState S2 N2 →
      AbstractNetwork.Transition C2 NN T2 → NodeID → N2 → N2)
    (nd3 : ProofBuilder.AbstractState S3 N3 →
      AbstractNetwork.Transition C3 NN T3 → NodeID → N3 → N3)
    (s1 : ProofBuilder.AbstractState S1 N1)
    (s2 : ProofBuilder.AbstractState S2 N2)
    (s3 : ProofBuilder.AbstractState S3 N3)
    (g : EnumeratedNetwork.GlobalTransition) (a1 : T1) (a2 : T2) (a3 : T3)
    (e1 : AbstractProtocol3.state1 (concatState3 s1 s2 s3) = s1)
    (e2 : AbstractProtocol3.state2 (concatState3 s1 s2 s3) = s2)
    (e3 : AbstractProtocol3.state3 (concatState3 s1 s2 s3) = s3)
    (htk : g = .tick → tk1 s1 ∧ tk2 s2 ∧ tk3 s3) :
    ProofBuilder.next (AbstractProtocol3.And_ tk1 tk2 tk3)
        (AbstractProtocol3.extra codec ctx0 ex1 ex2 ex3)
        (AbstractProtocol3.node codec ctx0 nd1 nd2 nd3)
        (concatState3 s1 s2 s3) ⟨.global g, ⟨a1, a2, a3⟩⟩ = concatState3
        (ProofBuilder.next tk1 ex1 nd1 s1 ⟨.global g, a1⟩)
        (ProofBuilder.next tk2 ex2 nd2 s2 ⟨.global g, a2⟩)
        (ProofBuilder.next tk3 ex3 nd3 s3 ⟨.global g, a3⟩) := by
  have hE :
      AbstractProtocol3.extra codec ctx0 ex1 ex2 ex3 (concatState3 s1 s2 s3)
      ⟨.global g, ⟨a1, a2, a3⟩⟩ =
      ⟨ex1 s1 ⟨.global g, a1⟩, ex2 s2 ⟨.global g, a2⟩,
        ex3 s3 ⟨.global g, a3⟩⟩ := by
    simp only [AbstractProtocol3.extra, AbstractProtocol3.transition1,
      AbstractProtocol3.transition2, AbstractProtocol3.transition3,
      AbstractProtocol3.wrapTransition, AbstractProtocol3.lockstep1,
        AbstractProtocol3.lockstep2,
      AbstractProtocol3.lockstep3, e1, e2, e3]
  have hT : AbstractProtocol3.And_ tk1 tk2 tk3 (concatState3 s1 s2 s3) ↔
      tk1 s1 ∧ tk2 s2 ∧ tk3 s3 := by
    simp only [AbstractProtocol3.And_, e1, e2, e3]
  rcases g
  · simp only [ProofBuilder.next, hE, hT]
    simp [concatState3]
  · have := htk rfl
    simp only [ProofBuilder.next, hE, hT]
    simp [concatState3, this]
  · simp [ProofBuilder.next]

theorem filterTransition_ok {N C NN : Type} (st : EnumeratedNetwork.State N)
    (tr : EnumeratedNetwork.Transition C NN)
    (h : EnumeratedNetwork.TransitionOk st tr) : NetworkAbstraction.filterTransition
      st tr = tr := by
  unfold NetworkAbstraction.filterTransition
  split
  next hc =>
    obtain ⟨hn, rfl⟩ := hc
    exact absurd (h trivial) hn
  · rfl

theorem filterTransition_id3 {N C NN : Type} (st : EnumeratedNetwork.State N)
    (tr : EnumeratedNetwork.Transition C NN)
    (h : EnumeratedNetwork.TickOk st.sched st.nodes.length ∨ tr ≠ .global .tick) :
    NetworkAbstraction.filterTransition st tr = tr := by
  unfold NetworkAbstraction.filterTransition
  split_ifs with h'
  · rcases h with h | h
    · exact absurd h h'.1
    · exact absurd h'.2 h
  · rfl

theorem lockstep_tick3 {NN M1 M2 M3 C1 C2 C3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (tr : EnumeratedNetwork.Transition (JoinProgram3.X3 C1 C2 C3) NN) :
    (AbstractProtocol3.lockstep1 codec tr = .global .tick →
        tr = .global .tick) ∧
    (AbstractProtocol3.lockstep2 codec tr = .global .tick →
        tr = .global .tick) ∧
    (AbstractProtocol3.lockstep3 codec tr = .global .tick →
        tr = .global .tick) := by
  rcases tr with g | ⟨d, c, l⟩
  · exact ⟨fun h => by simpa [AbstractProtocol3.lockstep1] using h,
      fun h => by simpa [AbstractProtocol3.lockstep2] using h,
      fun h => by simpa [AbstractProtocol3.lockstep3] using h⟩
  · obtain ⟨⟨l1, e1⟩, ⟨l2, e2⟩, ⟨l3, e3⟩⟩ := lockstep_local codec d c l
    rw [e1, e2, e3]
    simp

theorem filter_lockstep3 {N1 N2 N3 M1 M2 M3 C1 C2 C3 NN S N : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3))
    (ctx0 : JoinProgram3.X3 C1 C2 C3) (ast : ProofBuilder.AbstractState S N)
    (ctr : EnumeratedNetwork.Transition (JoinProgram3.X3 C1 C2 C3) NN) :
    let wtr := AbstractProtocol3.wrapTransition ctx0 ast
      (NetworkAbstraction.filterTransition cst ctr)
    NetworkAbstraction.filterTransition (JoinNetwork3.projState1 codec cst)
        (AbstractProtocol3.lockstep1 codec wtr) =
      AbstractProtocol3.lockstep1 codec wtr ∧
    NetworkAbstraction.filterTransition (JoinNetwork3.projState2 codec cst)
        (AbstractProtocol3.lockstep2 codec wtr) =
      AbstractProtocol3.lockstep2 codec wtr ∧
    NetworkAbstraction.filterTransition (JoinNetwork3.projState3 codec cst)
        (AbstractProtocol3.lockstep3 codec wtr) =
      AbstractProtocol3.lockstep3 codec wtr := by
  intro wtr
  by_cases hT : EnumeratedNetwork.TickOk cst.sched cst.nodes.length
  · have k1 : EnumeratedNetwork.TickOk (JoinNetwork3.projState1 codec cst).sched
        (JoinNetwork3.projState1 codec cst).nodes.length := by
      have :=
          JoinNetwork3.tickOk_project (SumCodec3.codec1 codec) cst.sched _ hT
      simpa [JoinNetwork3.projState1, ← JoinNetwork3.projNodes1_spec] using this
    have k2 : EnumeratedNetwork.TickOk (JoinNetwork3.projState2 codec cst).sched
        (JoinNetwork3.projState2 codec cst).nodes.length := by
      have :=
          JoinNetwork3.tickOk_project (SumCodec3.codec2 codec) cst.sched _ hT
      simpa [JoinNetwork3.projState2, ← JoinNetwork3.projNodes2_spec] using this
    have k3 : EnumeratedNetwork.TickOk (JoinNetwork3.projState3 codec cst).sched
        (JoinNetwork3.projState3 codec cst).nodes.length := by
      have :=
          JoinNetwork3.tickOk_project (SumCodec3.codec3 codec) cst.sched _ hT
      simpa [JoinNetwork3.projState3, ← JoinNetwork3.projNodes3_spec] using this
    exact ⟨filterTransition_id3 _ _ (Or.inl k1),
      filterTransition_id3 _ _ (Or.inl k2), filterTransition_id3
        _ _ (Or.inl k3)⟩
  · have hne : wtr ≠ .global .tick := by
      intro h
      have hf : NetworkAbstraction.filterTransition cst ctr ≠
          .global .tick := by
        unfold NetworkAbstraction.filterTransition
        split_ifs with h'
        · simp
        · intro htr; exact h' ⟨hT, htr⟩
      revert h
      simp only [wtr]
      cases hft : NetworkAbstraction.filterTransition cst ctr with
      | global g =>
        intro h
        exact hf (by rw [hft]; simpa [AbstractProtocol3.wrapTransition] using h)
      | local_ d c l =>
        simp only [AbstractProtocol3.wrapTransition]
        split <;> simp
    exact ⟨filterTransition_id3 _ _
        (Or.inr (fun h => hne ((lockstep_tick3 codec _).1 h))),
      filterTransition_id3 _ _
        (Or.inr (fun h => hne ((lockstep_tick3 codec _).2.1 h))),
      filterTransition_id3 _ _
        (Or.inr (fun h => hne ((lockstep_tick3 codec _).2.2 h)))⟩

theorem contextStep_parts3
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3))
    (ctr : EnumeratedNetwork.Transition (JoinProgram3.X3 S1.Context S2.Context S3.Context)
        NN) (x1 : ProofBuilder.CrossInvar crypto t1.spec.vx.Tickp
      (t1.spec.vx.Qyp crypto (SumCodec3.codec1 codec) (t1.priv crypto))
        t1.prog.iface (SumCodec3.codec1 codec)
        (JoinNetwork3.projState1 codec cst)
      ((t1.ref crypto addr (params1 params) (SumCodec3.codec1 codec)).st
        (JoinNetwork3.projState1 codec cst)))
    (x2 : ProofBuilder.CrossInvar crypto t2.spec.vx.Tickp
      (t2.spec.vx.Qyp crypto (SumCodec3.codec2 codec) (t2.priv crypto))
        t2.prog.iface (SumCodec3.codec2 codec)
        (JoinNetwork3.projState2 codec cst)
      ((t2.ref crypto addr (params2 params) (SumCodec3.codec2 codec)).st
        (JoinNetwork3.projState2 codec cst)))
    (x3 : ProofBuilder.CrossInvar crypto t3.spec.vx.Tickp
      (t3.spec.vx.Qyp crypto (SumCodec3.codec3 codec) (t3.priv crypto))
        t3.prog.iface (SumCodec3.codec3 codec)
        (JoinNetwork3.projState3 codec cst)
      ((t3.ref crypto addr (params3 params) (SumCodec3.codec3 codec)).st
        (JoinNetwork3.projState3 codec cst)))
    (hcond : ProofBuilder.ContextStepAt (treeFrom3 t1 t2 t3).ContextStep crypto
      codec ((treeFrom3 t1 t2 t3).priv crypto)
      (((treeFrom3 t1 t2 t3).ref crypto addr params codec).st cst)
      (NetworkAbstraction.interpretTransition
        ((treeFrom3 t1 t2 t3).ref crypto addr params codec).tr cst ctr)) :
    let wtr := AbstractProtocol3.wrapTransition (⟨t1.spec.vx.ctx0,
        t2.spec.vx.ctx0, t3.spec.vx.ctx0⟩ :
          JoinProgram3.X3 S1.Context S2.Context S3.Context)
      (concatState3
        ((t1.ref crypto addr (params1 params) (SumCodec3.codec1 codec)).st
          (JoinNetwork3.projState1 codec cst))
        ((t2.ref crypto addr (params2 params) (SumCodec3.codec2 codec)).st
          (JoinNetwork3.projState2 codec cst))
        ((t3.ref crypto addr (params3 params) (SumCodec3.codec3 codec)).st
          (JoinNetwork3.projState3 codec cst)))
      (NetworkAbstraction.filterTransition cst ctr)
    (NetworkAbstraction.innerSemirefinement
      (ProofBuilder.ContextStepAt t1.ContextStep crypto (SumCodec3.codec1 codec)
        (t1.priv crypto))
      (t1.ref crypto addr (params1 params) (SumCodec3.codec1 codec))).Cond
      (JoinNetwork3.projState1 codec cst)
      (AbstractProtocol3.lockstep1 codec wtr) ∧
    (NetworkAbstraction.innerSemirefinement
      (ProofBuilder.ContextStepAt t2.ContextStep crypto (SumCodec3.codec2 codec)
        (t2.priv crypto))
      (t2.ref crypto addr (params2 params) (SumCodec3.codec2 codec))).Cond
      (JoinNetwork3.projState2 codec cst)
      (AbstractProtocol3.lockstep2 codec wtr) ∧
    (NetworkAbstraction.innerSemirefinement
      (ProofBuilder.ContextStepAt t3.ContextStep crypto (SumCodec3.codec3 codec)
        (t3.priv crypto))
      (t3.ref crypto addr (params3 params) (SumCodec3.codec3 codec))).Cond
      (JoinNetwork3.projState3 codec cst)
      (AbstractProtocol3.lockstep3 codec wtr) := by
  intro wtr
  obtain ⟨ee1, ee2, ee3, -⟩ :=
    crossInvar_invert crypto codec cst _ _ _ _ _ _ _ _ _ _ _ _ x1 x2 x3
  obtain ⟨f1, f2, f3⟩ := filter_lockstep3 codec cst
    (⟨t1.spec.vx.ctx0, t2.spec.vx.ctx0, t3.spec.vx.ctx0⟩ :
      JoinProgram3.X3 S1.Context S2.Context S3.Context)
    (concatState3
      ((t1.ref crypto addr (params1 params) (SumCodec3.codec1 codec)).st
        (JoinNetwork3.projState1 codec cst))
      ((t2.ref crypto addr (params2 params) (SumCodec3.codec2 codec)).st
        (JoinNetwork3.projState2 codec cst))
      ((t3.ref crypto addr (params3 params) (SumCodec3.codec3 codec)).st
        (JoinNetwork3.projState3 codec cst))) ctr
  obtain ⟨h1, h2, h3⟩ := AbstractProtocol3.contextStep_parts t1.spec.vx
    t2.spec.vx t3.spec.vx t1.ContextStep t2.ContextStep t3.ContextStep crypto
    codec _ _ _ hcond
  simp only [treeFrom3, treeFrom3Refinement, treeFrom3Priv,
    NetworkAbstraction.interpretTransition, AbstractProtocol3.transition1,
    AbstractProtocol3.transition2, AbstractProtocol3.transition3] at h1 h2 h3
  rw [ee1] at h1
  rw [ee2] at h2
  rw [ee3] at h3
  simp only [NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
    NetworkAbstraction.abstractCond, NetworkAbstraction.interpretTransition,
    wtr, f1, f2, f3]
  exact ⟨h1, h2, h3⟩

theorem composition3_refinesLocal_global
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3))
    (ctr : EnumeratedNetwork.Transition (JoinProgram3.X3 S1.Context S2.Context S3.Context)
        NN) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params)
    (h6 : match ctr with | .global _ => True | _ => False) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec vx.Tickp
        (ProofBuilder.InitAt params (vx.Init (tt.priv crypto) params))
      (vx.extra' crypto codec (tt.priv crypto))
        (vx.node' crypto codec (tt.priv crypto))
        (vx.Fair crypto codec (tt.priv crypto))

    let eprog :=
        ProgramCodec.program (ProofBuilder.networkProgram tt.prog) codec
    let eref := tt.ref crypto addr params codec
    SimpleInductive.SemirefinesLocal (NetworkAbstraction.innerSemirefinement
        (ProofBuilder.ContextStepAt tt.ContextStep crypto codec
            (tt.priv crypto))
        eref)
      (SimpleNetwork.spec eprog crypto addr params) (tspec codec) cst ctr := by
  obtain ⟨i1, i2, i3, p1, p2, p3, o1, o2, o3⟩ :=
    component_okFor t1 t2 t3 crypto codec params h1 h2 h3 h4 h5
  obtain ⟨-, -, -, ⟨-, -, rl1, -⟩, -, in1, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨-, -, -, ⟨-, -, rl2, -⟩, -, in2, -⟩ := o2 ⟨p2, i2⟩
  obtain ⟨-, -, -, ⟨-, -, rl3, -⟩, -, in3, -⟩ := o3 ⟨p3, i3⟩
  rcases ctr with g | ⟨dest, ctx, l⟩
  swap
  · exact absurd h6 id
  rintro tt vx tspec eprog eref ⟨hcond, hinv⟩
  obtain ⟨v1, v2, v3, x1, x2, x3, hp⟩ := hinv
  obtain ⟨hcp1, hcp2, hcp3⟩ :=
    contextStep_parts3 t1 t2 t3 crypto codec params cst (.global g) x1 x2 x3
      hcond
  by_cases hok : EnumeratedNetwork.TransitionOk cst
    (.global g : EnumeratedNetwork.Transition
        (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN)
  · obtain ⟨ok1, ok2, ok3, e1, e2, e3, epend⟩ :=
      step_commute_global t1 t2 t3 crypto codec cst
      (.global g) (t1.prog.handle (SumCodec3.codec1 codec))
      (t2.prog.handle (SumCodec3.codec2 codec))
      (t3.prog.handle (SumCodec3.codec3 codec)) eprog.handle trivial hok
    have hl1 : AbstractProtocol3.lockstep1 codec
        (.global g : EnumeratedNetwork.Transition
            (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN) =
          .global g := rfl
    have hl2 : AbstractProtocol3.lockstep2 codec
        (.global g : EnumeratedNetwork.Transition
            (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN) =
          .global g := rfl
    have hl3 : AbstractProtocol3.lockstep3 codec
        (.global g : EnumeratedNetwork.Transition
            (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN) =
          .global g := rfl
    rw [hl1] at ok1 e1
    rw [hl2] at ok2 e2
    rw [hl3] at ok3 e3
    rw [filterTransition_ok _ _ hok] at hcp1 hcp2 hcp3
    simp only [AbstractProtocol3.wrapTransition, hl1, hl2, hl3]
        at hcp1 hcp2 hcp3
    obtain ⟨w1, y1⟩ := rl1 _ (.global g) ⟨hcp1, v1⟩
    obtain ⟨w2, y2⟩ := rl2 _ (.global g) ⟨hcp2, v2⟩
    obtain ⟨w3, y3⟩ := rl3 _ (.global g) ⟨hcp3, v3⟩
    have z1 := in1 _ (.global g) ⟨v1, x1, hcp1⟩
    have z2 := in2 _ (.global g) ⟨v2, x2, hcp2⟩
    have z3 := in3 _ (.global g) ⟨v3, x3, hcp3⟩
    simp only [AbstractNetwork.nextHelper, NetworkAbstraction.interpretState,
      NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        NetworkAbstraction.interpretTransition,
      filterTransition_ok _ _ ok1, filterTransition_ok _ _ ok2,
        filterTransition_ok _ _ ok3,
      SimpleNetwork.spec, ProgramCodec.program,
        ProofBuilder.networkProgram, EnumeratedNetwork.next]
      at w1 w2 w3 y1 y2 y3 z1 z2 z3
    rw [← y1] at z1
    rw [← y2] at z2
    rw [← y3] at z3
    show eref.Invar (EnumeratedNetwork.nextState crypto addr eprog.handle cst _) ∧
      eref.st (EnumeratedNetwork.nextState crypto addr eprog.handle cst _) = _
    refine ⟨?_, ?_⟩
    · show _ ∧ _
      rw [e1, e2, e3]
      exact ⟨w1, w2, w3, z1, z2, z3, by rw [epend]; exact hp⟩
    · simp only [eref, tt, treeFrom3, treeFrom3Refinement,
        NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        NetworkAbstraction.interpretTransition, filterTransition_ok _ _ hok]
      rw [e1, e2, e3, y1, y2, y3]
      obtain ⟨ee1, ee2, ee3, -⟩ :=
        crossInvar_invert crypto codec cst _ _ _ _ _ _ _ _ _ _ _ _ x1 x2 x3
      have htk : g = .tick → t1.spec.vx.Tickp
            ((t1.ref crypto addr (params1 params) (SumCodec3.codec1 codec)).st
              (JoinNetwork3.projState1 codec cst)) ∧
          t2.spec.vx.Tickp
            ((t2.ref crypto addr (params2 params) (SumCodec3.codec2 codec)).st
              (JoinNetwork3.projState2 codec cst)) ∧
          t3.spec.vx.Tickp
            ((t3.ref crypto addr (params3 params) (SumCodec3.codec3 codec)).st
              (JoinNetwork3.projState3 codec cst)) := fun hg => by
        subst hg
        exact ⟨x1.2.2.2.2.2.1 (ok1 trivial), x2.2.2.2.2.2.1 (ok2 trivial),
          x3.2.2.2.2.2.1 (ok3 trivial)⟩
      apply Eq.symm
      exact next_global_concat crypto codec _ _ _ _ _ _ _
        (t1.spec.vx.node' crypto (SumCodec3.codec1 codec) (t1.priv crypto))
        (t2.spec.vx.node' crypto (SumCodec3.codec2 codec) (t2.priv crypto))
        (t3.spec.vx.node' crypto (SumCodec3.codec3 codec) (t3.priv crypto)) _ _
          _ g _ _ _ ee1 ee2 ee3 htk
  · have hg : g = .tick := by
      rcases g
      · exact absurd (fun h => h.elim) hok
      · rfl
      · exact absurd (fun h => h.elim) hok
    subst hg
    have hcs : EnumeratedNetwork.nextState crypto addr eprog.handle cst
        (.global .tick : EnumeratedNetwork.Transition
            (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN) = cst := by
      simp [EnumeratedNetwork.nextState, hok]
    have hf : NetworkAbstraction.filterTransition cst
        (.global .tick : EnumeratedNetwork.Transition
            (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN) =
          .global .noop := by
      have : ¬ EnumeratedNetwork.TickOk cst.sched cst.nodes.length :=
          fun h => hok (fun _ => h)
      simp [NetworkAbstraction.filterTransition, this]
    show eref.Invar (EnumeratedNetwork.nextState crypto addr eprog.handle cst _) ∧
      eref.st (EnumeratedNetwork.nextState crypto addr eprog.handle cst _) = _
    rw [hcs]
    refine ⟨⟨v1, v2, v3, x1, x2, x3, hp⟩, ?_⟩
    simp only [NetworkAbstraction.innerRefinement,
      NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
      NetworkAbstraction.interpretTransition, hf,
      tspec, ProofBuilder.abstractSpec, ProofBuilder.next]
    simp

theorem next_local_concat
    {NN M1 M2 M3 C1 C2 C3 S1 S2 S3 N1 N2 N3 T1 T2 T3 : Type}
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : JoinProgram3.X3 C1 C2 C3)
    (tk1 : ProofBuilder.AbstractState S1 N1 → Prop)
    (tk2 : ProofBuilder.AbstractState S2 N2 → Prop)
    (tk3 : ProofBuilder.AbstractState S3 N3 → Prop)
    (ex1 : ProofBuilder.AbstractState S1 N1 →
      AbstractNetwork.Transition C1 NN T1 → S1)
    (ex2 : ProofBuilder.AbstractState S2 N2 →
      AbstractNetwork.Transition C2 NN T2 → S2)
    (ex3 : ProofBuilder.AbstractState S3 N3 →
      AbstractNetwork.Transition C3 NN T3 → S3)
    (nd1 : ProofBuilder.AbstractState S1 N1 →
      AbstractNetwork.Transition C1 NN T1 → NodeID → N1 → N1)
    (nd2 : ProofBuilder.AbstractState S2 N2 →
      AbstractNetwork.Transition C2 NN T2 → NodeID → N2 → N2)
    (nd3 : ProofBuilder.AbstractState S3 N3 →
      AbstractNetwork.Transition C3 NN T3 → NodeID → N3 → N3)
    (s1 : ProofBuilder.AbstractState S1 N1)
    (s2 : ProofBuilder.AbstractState S2 N2)
    (s3 : ProofBuilder.AbstractState S3 N3)
    (dest : Nat) (ctx : JoinProgram3.X3 C1 C2 C3)
    (l : EnumeratedNetwork.LocalTransition NN)
    (a1 : T1) (a2 : T2) (a3 : T3) (h1 : s1.nodes.length = s2.nodes.length)
    (h2 : s1.nodes.length = s3.nodes.length)
    (h3 : ProofBuilder.honestNodes s1.nodes = ProofBuilder.honestNodes s2.nodes)
    (h4 : ProofBuilder.honestNodes s1.nodes = ProofBuilder.honestNodes s3.nodes)
    (h5 : s1.stable = s2.stable ∧ s1.stable = s3.stable)
    (h6 : s1.delay = s2.delay ∧ s1.delay = s3.delay)
    (h7 : s1.time = s2.time ∧ s1.time = s3.time) :
    let st := concatState3 s1 s2 s3
    let w := AbstractProtocol3.wrapTransition ctx0 st (.local_ dest ctx l)
    ProofBuilder.next (AbstractProtocol3.And_ tk1 tk2 tk3)
        (AbstractProtocol3.extra codec ctx0 ex1 ex2 ex3)
          (AbstractProtocol3.node codec ctx0 nd1 nd2 nd3)
        st ⟨.local_ dest ctx l, ⟨a1, a2, a3⟩⟩ =
      concatState3 (ProofBuilder.next tk1 ex1 nd1 s1
          ⟨AbstractProtocol3.lockstep1 codec w, a1⟩)
        (ProofBuilder.next tk2 ex2 nd2 s2
          ⟨AbstractProtocol3.lockstep2 codec w, a2⟩)
        (ProofBuilder.next tk3 ex3 nd3 s3
          ⟨AbstractProtocol3.lockstep3 codec w, a3⟩) := by
  intro st w
  obtain ⟨e1, e2, e3⟩ := invert_concatState3 s1 s2 s3 h1 h2 h3 h4 h5 h6 h7
  obtain ⟨d, c, hw⟩ :
      ∃ d c, AbstractProtocol3.wrapTransition ctx0 st (.local_ dest ctx l) =
      (.local_ d c l : EnumeratedNetwork.Transition (JoinProgram3.X3 C1 C2 C3) NN) := by
    simp only [AbstractProtocol3.wrapTransition]
    split <;> exact ⟨_, _, rfl⟩
  obtain ⟨⟨l1, hl1⟩, ⟨l2, hl2⟩, ⟨l3, hl3⟩⟩ := lockstep_local codec d c l
  simp only [w, hw, hl1, hl2, hl3]
  have hN : ∀ i, AbstractProtocol3.node codec ctx0 nd1 nd2 nd3 st
      ⟨.local_ dest ctx l, ⟨a1, a2, a3⟩⟩ i = fun n =>
      ⟨nd1 s1 ⟨.local_ d c.pp l1, a1⟩ i n.pp,
        nd2 s2 ⟨.local_ d c.p l2, a2⟩ i n.p,
        nd3 s3 ⟨.local_ d c.c l3, a3⟩ i n.c⟩ := by
    intro i
    funext n
    simp only [AbstractProtocol3.node, AbstractProtocol3.transition1,
      AbstractProtocol3.transition2, AbstractProtocol3.transition3, hw, hl1,
        hl2, hl3, st, e1, e2,
      e3]
  simp only [st] at hN
  simp only [ProofBuilder.next, AbstractProtocol3.extra,
    AbstractProtocol3.transition1,
    AbstractProtocol3.transition2, AbstractProtocol3.transition3,
    hw, hl1, hl2, hl3, e1, e2, e3, st]
  simp only [Bool.false_eq_true, false_and, ite_false]
  simp only [concatState3] at hN ⊢
  congr 1
  have hh3 := h3
  have hh4 := h4
  rw [ProofBuilder.honestNodes_eq_map, ProofBuilder.honestNodes_eq_map]
      at hh3 hh4
  have m1 := ProofBuilder.nextNodes_spec nd1 s1 ⟨.local_ d c.pp l1, a1⟩
  have m2 := ProofBuilder.nextNodes_spec nd2 s2 ⟨.local_ d c.p l2, a2⟩
  have m3 := ProofBuilder.nextNodes_spec nd3 s3 ⟨.local_ d c.c l3, a3⟩
  apply List.ext_getElem?
  intro i
  rw [nextNodes_getElem?, hN]
  rcases concatNodes3_cases s1.nodes s2.nodes s3.nodes h1 h2 hh3 hh4 i with
    ⟨hi, ⟨a, b, c', dd⟩ | ⟨v1, v2, v3, a, b, c', dd⟩⟩ | ⟨a, b, c', dd⟩
  · rw [dd, concatNodes3_getNone _ _ _ (by omega) (by omega) i (by omega)
      (Or.inl (by rw [nextNodes_getElem?, a]; rfl))]
    rfl
  · rw [dd, concatNodes3_getSome _ _ _ (by omega) (by omega) i _ _ _
      (by rw [nextNodes_getElem?, a]; rfl) (by rw [nextNodes_getElem?, b]; rfl)
      (by rw [nextNodes_getElem?, c']; rfl)]
    rfl
  · rw [dd, List.getElem?_eq_none]
    · rfl
    · rw [concatNodes3_length _ _ _ (by rw [m1, m2]; omega)
          (by rw [m1, m3]; omega), m1]
      have := List.getElem?_eq_none_iff.1 a
      omega

theorem crossInvar_agree
    {N1 N2 N3 M1 M2 M3 AS1 AS2 AS3 AN1 AN2 AN3 Q1 Q2 Q3 NN : Type}
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3))
    (s1 : ProofBuilder.AbstractState AS1 AN1)
    (s2 : ProofBuilder.AbstractState AS2 AN2)
    (s3 : ProofBuilder.AbstractState AS3 AN3)
    (tk1 : ProofBuilder.AbstractState AS1 AN1 → Prop)
    (tk2 : ProofBuilder.AbstractState AS2 AN2 → Prop)
    (tk3 : ProofBuilder.AbstractState AS3 AN3 → Prop)
    (qy1 : ProofBuilder.AbstractState AS1 AN1 → NodeID → Event → Q1 → Prop)
    (qy2 : ProofBuilder.AbstractState AS2 AN2 → NodeID → Event → Q2 → Prop)
    (qy3 : ProofBuilder.AbstractState AS3 AN3 → NodeID → Event → Q3 → Prop)
    (if1 : ProofBuilder.Interface N1 M1 Q1)
    (if2 : ProofBuilder.Interface N2 M2 Q2)
    (if3 : ProofBuilder.Interface N3 M3 Q3)
    (h6 : ProofBuilder.CrossInvar crypto tk1 qy1 if1 (SumCodec3.codec1 codec)
      (JoinNetwork3.projState1 codec cst) s1)
    (h7 : ProofBuilder.CrossInvar crypto tk2 qy2 if2 (SumCodec3.codec2 codec)
      (JoinNetwork3.projState2 codec cst) s2)
    (h8 : ProofBuilder.CrossInvar crypto tk3 qy3 if3 (SumCodec3.codec3 codec)
      (JoinNetwork3.projState3 codec cst) s3) :
    s1.nodes.length = s2.nodes.length ∧ s1.nodes.length = s3.nodes.length ∧
    ProofBuilder.honestNodes s1.nodes = ProofBuilder.honestNodes s2.nodes ∧
    ProofBuilder.honestNodes s1.nodes = ProofBuilder.honestNodes s3.nodes ∧
    (s1.stable = s2.stable ∧ s1.stable = s3.stable) ∧
    (s1.delay = s2.delay ∧ s1.delay = s3.delay) ∧
    (s1.time = s2.time ∧ s1.time = s3.time) := by
  obtain ⟨ph1, ph2, ph3, ah1, ah2, ah3⟩ :=
      JoinNetwork3.proj_nodes_honest cst.nodes
  obtain ⟨l1, hn1, st1, de1, ti1, -, -⟩ := h6
  obtain ⟨l2, hn2, st2, de2, ti2, -, -⟩ := h7
  obtain ⟨l3, hn3, st3, de3, ti3, -, -⟩ := h8
  simp only [JoinNetwork3.projState1, JoinNetwork3.projState2,
    JoinNetwork3.projState3,
    JoinNetwork3.scheduleFor, ← JoinNetwork3.projNodes1_spec,
      ← JoinNetwork3.projNodes2_spec,
    ← JoinNetwork3.projNodes3_spec, ah1, ah2,
      ah3] at l1 l2 l3 hn1 hn2 hn3 st1 st2 st3
  simp only [JoinNetwork3.projState1, JoinNetwork3.projState2,
    JoinNetwork3.projState3,
    JoinNetwork3.scheduleFor] at de1 de2 de3 ti1 ti2 ti3
  exact ⟨l1.symm.trans l2, l1.symm.trans l3, hn1.symm.trans hn2,
    hn1.symm.trans hn3, ⟨st1.symm.trans st2, st1.symm.trans st3⟩,
      ⟨de1.symm.trans de2, de1.symm.trans de3⟩,
    ⟨ti1.symm.trans ti2, ti1.symm.trans ti3⟩⟩

theorem honestNodes_is_some {A B : Type} (a : List (Option A))
    (b : List (Option B))
    (h : ProofBuilder.honestNodes a = ProofBuilder.honestNodes b) (i : Nat)
    (hi : i < a.length) : (a[i]!).isSome = (b[i]!).isSome := by
  rw [ProofBuilder.honestNodes_eq_map, ProofBuilder.honestNodes_eq_map] at h
  have hl : a.length = b.length := by simpa using congrArg List.length h
  have := congrArg (·[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (show i < b.length by omega), Option.map_some,
    Option.some.injEq] at this
  rw [getElem!_pos a i hi, getElem!_pos b i (by omega), this]

theorem lockstep_local_all {NN M1 M2 M3 C1 C2 C3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (dest : Nat)
    (l : EnumeratedNetwork.LocalTransition NN) : (∃ l1, ∀ ctx : JoinProgram3.X3 C1 C2 C3,
      AbstractProtocol3.lockstep1 codec (.local_ dest ctx l) =
        .local_ dest ctx.pp l1) ∧ (∃ l2, ∀ ctx : JoinProgram3.X3 C1 C2 C3,
      AbstractProtocol3.lockstep2 codec (.local_ dest ctx l) =
        .local_ dest ctx.p l2) ∧ (∃ l3, ∀ ctx : JoinProgram3.X3 C1 C2 C3,
      AbstractProtocol3.lockstep3 codec (.local_ dest ctx l) =
        .local_ dest ctx.c l3) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  rcases l with _ | time | ⟨created, src, msg, presigs⟩ <;>
  simp only [AbstractProtocol3.lockstep1, AbstractProtocol3.lockstep2,
    AbstractProtocol3.lockstep3] <;>
  first
  | exact ⟨_, fun _ => rfl⟩
  | (split <;> exact ⟨_, fun _ => rfl⟩)

theorem filterTransition_local {N C NN : Type} (st : EnumeratedNetwork.State N)
    (dest : Nat) (ctx : C) (l : EnumeratedNetwork.LocalTransition NN) :
    NetworkAbstraction.filterTransition st (.local_ dest ctx l) =
      .local_ dest ctx l := by
  simp [NetworkAbstraction.filterTransition]

theorem composition3_refinesLocal_local
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3))
    (ctr : EnumeratedNetwork.Transition (JoinProgram3.X3 S1.Context S2.Context S3.Context)
        NN) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params)
    (h6 : match ctr with | .local_ .. => True | _ => False) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec vx.Tickp
        (ProofBuilder.InitAt params (vx.Init (tt.priv crypto) params))
      (vx.extra' crypto codec (tt.priv crypto))
        (vx.node' crypto codec (tt.priv crypto))
        (vx.Fair crypto codec (tt.priv crypto))

    let eprog :=
        ProgramCodec.program (ProofBuilder.networkProgram tt.prog) codec
    let eref := tt.ref crypto addr params codec
    SimpleInductive.SemirefinesLocal (NetworkAbstraction.innerSemirefinement
        (ProofBuilder.ContextStepAt tt.ContextStep crypto codec
            (tt.priv crypto))
        eref)
      (SimpleNetwork.spec eprog crypto addr params) (tspec codec) cst ctr := by
  obtain ⟨i1, i2, i3, p1, p2, p3, o1, o2, o3⟩ :=
    component_okFor t1 t2 t3 crypto codec params h1 h2 h3 h4 h5
  obtain ⟨-, -, -, ⟨-, -, rl1, -⟩, -, in1, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨-, -, -, ⟨-, -, rl2, -⟩, -, in2, -⟩ := o2 ⟨p2, i2⟩
  obtain ⟨-, -, -, ⟨-, -, rl3, -⟩, -, in3, -⟩ := o3 ⟨p3, i3⟩
  rcases ctr with g | ⟨dest, ctx, l⟩
  · exact absurd h6 id
  rintro tt vx tspec eprog eref ⟨hcond, hinv⟩
  obtain ⟨v1, v2, v3, x1, x2, x3, hp⟩ := hinv
  obtain ⟨hcp1, hcp2, hcp3⟩ :=
    contextStep_parts3 t1 t2 t3 crypto codec params cst (.local_ dest ctx l) x1
      x2 x3 hcond
  obtain ⟨pend', sc1, sc2, sc3⟩ :=
    step_commute_local t1 t2 t3 crypto codec params cst
    (.local_ dest ctx l) h1 h2 h3 h4 h5 trivial hp
  obtain ⟨tok1, tok2, tok3, -⟩ :=
      transitionOk_agree codec cst (.local_ dest ctx l) trivial
  obtain ⟨ag1, ag2, ag3, ag4, ag5, ag6, ag7⟩ :=
    crossInvar_agree crypto codec cst _ _ _ _ _ _ _ _ _ _ _ _ x1 x2 x3
  obtain ⟨-, -, -, cl, ch, -, -, -⟩ :=
    crossInvar_invert crypto codec cst _ _ _ _ _ _ _ _ _ _ _ _ x1 x2 x3
  obtain ⟨⟨l1, hl1⟩, ⟨l2, hl2⟩, ⟨l3, hl3⟩⟩ :=
    lockstep_local_all (C1 := S1.Context) (C2 := S2.Context)
      (C3 := S3.Context) codec dest l
  obtain ⟨c, hc, hcx⟩ : ∃ c, AbstractProtocol3.wrapTransition (⟨t1.spec.vx.ctx0,
      t2.spec.vx.ctx0,
      t3.spec.vx.ctx0⟩ : JoinProgram3.X3 S1.Context S2.Context S3.Context)
      (concatState3
      ((t1.ref crypto addr (params1 params) (SumCodec3.codec1 codec)).st
        (JoinNetwork3.projState1 codec cst))
      ((t2.ref crypto addr (params2 params) (SumCodec3.codec2 codec)).st
        (JoinNetwork3.projState2 codec cst))
      ((t3.ref crypto addr (params3 params) (SumCodec3.codec3 codec)).st
        (JoinNetwork3.projState3 codec cst)))
      (.local_ dest ctx l : EnumeratedNetwork.Transition
          (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN) =
      .local_ dest c l ∧
        (EnumeratedNetwork.TransitionOk cst (.local_ dest ctx l) → c = ctx) := by
    simp only [AbstractProtocol3.wrapTransition]
    split
    · exact ⟨_, rfl, fun _ => rfl⟩
    next hn =>
      refine ⟨_, rfl, fun hok => absurd ⟨?_, ?_⟩ hn⟩
      · rw [cl]; exact hok.1
      · rw [honestNodes_is_some _ _ ch dest (by rw [cl]; exact hok.1)]; exact
            hok.2.1
  have hw1 : EnumeratedNetwork.nextState crypto addr (t1.prog.handle (SumCodec3.codec1 codec))
      (JoinNetwork3.projState1 codec cst) (.local_ dest ctx.pp l1) =
      EnumeratedNetwork.nextState crypto addr (t1.prog.handle (SumCodec3.codec1 codec))
      (JoinNetwork3.projState1 codec cst) (.local_ dest c.pp l1) := by
    by_cases hok : EnumeratedNetwork.TransitionOk cst (.local_ dest ctx l)
    · rw [hcx hok]
    · exact (nextState_ctx_insensitive crypto _ _ _ _ ⟨trivial, trivial⟩ rfl rfl
        (fun h => hok (tok1.2 (by rw [hl1]; exact h)))).2
  have hw2 : EnumeratedNetwork.nextState crypto addr (t2.prog.handle (SumCodec3.codec2 codec))
      (JoinNetwork3.projState2 codec cst) (.local_ dest ctx.p l2) =
      EnumeratedNetwork.nextState crypto addr (t2.prog.handle (SumCodec3.codec2 codec))
      (JoinNetwork3.projState2 codec cst) (.local_ dest c.p l2) := by
    by_cases hok : EnumeratedNetwork.TransitionOk cst (.local_ dest ctx l)
    · rw [hcx hok]
    · exact (nextState_ctx_insensitive crypto _ _ _ _ ⟨trivial, trivial⟩ rfl rfl
        (fun h => hok (tok2.2 (by rw [hl2]; exact h)))).2
  have hw3 : EnumeratedNetwork.nextState crypto addr (t3.prog.handle (SumCodec3.codec3 codec))
      (JoinNetwork3.projState3 codec cst) (.local_ dest ctx.c l3) =
      EnumeratedNetwork.nextState crypto addr (t3.prog.handle (SumCodec3.codec3 codec))
      (JoinNetwork3.projState3 codec cst) (.local_ dest c.c l3) := by
    by_cases hok : EnumeratedNetwork.TransitionOk cst (.local_ dest ctx l)
    · rw [hcx hok]
    · exact (nextState_ctx_insensitive crypto _ _ _ _ ⟨trivial, trivial⟩ rfl rfl
        (fun h => hok (tok3.2 (by rw [hl3]; exact h)))).2
  rw [hl1, hw1] at sc1
  rw [hl2, hw2] at sc2
  rw [hl3, hw3] at sc3
  rw [filterTransition_local, hc, hl1] at hcp1
  rw [filterTransition_local, hc, hl2] at hcp2
  rw [filterTransition_local, hc, hl3] at hcp3
  obtain ⟨y1a, y1b⟩ := rl1 _ (.local_ dest c.pp l1) ⟨hcp1, v1⟩
  obtain ⟨y2a, y2b⟩ := rl2 _ (.local_ dest c.p l2) ⟨hcp2, v2⟩
  obtain ⟨y3a, y3b⟩ := rl3 _ (.local_ dest c.c l3) ⟨hcp3, v3⟩
  have z1 := in1 _ (.local_ dest c.pp l1) ⟨v1, x1, hcp1⟩
  have z2 := in2 _ (.local_ dest c.p l2) ⟨v2, x2, hcp2⟩
  have z3 := in3 _ (.local_ dest c.c l3) ⟨v3, x3, hcp3⟩
  simp only [AbstractNetwork.nextHelper, NetworkAbstraction.interpretState,
    NetworkAbstraction.innerRefinement, NetworkAbstraction.innerSemirefinement,
      SimpleInductive.withCond, NetworkAbstraction.interpretTransition,
    filterTransition_local, SimpleNetwork.spec, ProgramCodec.program,
      ProofBuilder.networkProgram,
    EnumeratedNetwork.next] at y1a y2a y3a y1b y2b y3b z1 z2 z3
  rw [← y1b] at z1
  rw [← y2b] at z2
  rw [← y3b] at z3
  show eref.Invar
    (EnumeratedNetwork.nextState crypto addr ((treeFrom3 t1 t2 t3).prog.handle codec) cst _) ∧
    eref.st
      (EnumeratedNetwork.nextState crypto addr ((treeFrom3 t1 t2 t3).prog.handle codec) cst
        _) = _
  refine ⟨?_, ?_⟩
  · show _ ∧ _
    rw [sc1, sc2, sc3]
    exact ⟨y1a, y2a, y3a, z1, z2, z3, pend'⟩
  · simp only [eref, tt, treeFrom3, treeFrom3Refinement,
      NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
      NetworkAbstraction.interpretTransition, filterTransition_local]
    simp only [treeFrom3] at sc1 sc2 sc3
    rw [sc1, sc2, sc3, y1b, y2b, y3b, hc, hl1, hl2, hl3]
    have key := next_local_concat crypto codec (⟨t1.spec.vx.ctx0,
      t2.spec.vx.ctx0,
      t3.spec.vx.ctx0⟩ : JoinProgram3.X3 S1.Context S2.Context S3.Context)
      t1.spec.vx.Tickp
      t2.spec.vx.Tickp
      t3.spec.vx.Tickp
      (t1.spec.vx.extra' crypto (SumCodec3.codec1 codec) (t1.priv crypto))
      (t2.spec.vx.extra' crypto (SumCodec3.codec2 codec) (t2.priv crypto))
      (t3.spec.vx.extra' crypto (SumCodec3.codec3 codec) (t3.priv crypto))
      (t1.spec.vx.node' crypto (SumCodec3.codec1 codec) (t1.priv crypto))
      (t2.spec.vx.node' crypto (SumCodec3.codec2 codec) (t2.priv crypto))
      (t3.spec.vx.node' crypto (SumCodec3.codec3 codec) (t3.priv crypto))
        _ _ _ dest ctx l
      ((t1.ref crypto addr (params1 params) (SumCodec3.codec1 codec)).tr
        (JoinNetwork3.projState1 codec cst) (.local_ dest c.pp l1))
      ((t2.ref crypto addr (params2 params) (SumCodec3.codec2 codec)).tr
        (JoinNetwork3.projState2 codec cst) (.local_ dest c.p l2))
      ((t3.ref crypto addr (params3 params) (SumCodec3.codec3 codec)).tr
        (JoinNetwork3.projState3 codec cst) (.local_ dest c.c l3))
      ag1 ag2 ag3 ag4 ag5 ag6 ag7
    simp only [hc, hl1, hl2, hl3] at key
    exact key.symm

theorem composition3_refinesLocal
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3))
    (ctr : EnumeratedNetwork.Transition (JoinProgram3.X3 S1.Context S2.Context S3.Context)
        NN) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec vx.Tickp
        (ProofBuilder.InitAt params (vx.Init (tt.priv crypto) params))
      (vx.extra' crypto codec (tt.priv crypto))
        (vx.node' crypto codec (tt.priv crypto))
        (vx.Fair crypto codec (tt.priv crypto))

    let eprog :=
        ProgramCodec.program (ProofBuilder.networkProgram tt.prog) codec
    let eref := tt.ref crypto addr params codec
    SimpleInductive.SemirefinesLocal (NetworkAbstraction.innerSemirefinement
        (ProofBuilder.ContextStepAt tt.ContextStep crypto codec
            (tt.priv crypto))
        eref)
      (SimpleNetwork.spec eprog crypto addr params) (tspec codec) cst ctr := by
  rcases ctr with g | ⟨dest, ctx, l⟩
  · exact composition3_refinesLocal_global t1 t2 t3 crypto codec params cst _ h1
        h2 h3 h4 h5 trivial
  · exact composition3_refinesLocal_local t1 t2 t3 crypto codec params cst _ h1
        h2 h3 h4 h5 trivial

theorem task_step1 {P1 P2 P3 CT : Type} (l1 : Order.T P1) (l2 : Order.T P2)
    (l3 : Order.T P3) (m m' : P1) (c c' : CT) (F F1 CF CF1 : Prop)
    (h : F1 ∨ l1 m' m ∨ (¬ CF1 ∧ m = m' ∧ c = c')) (hF : F1 → F)
    (hC : ¬ CF1 → ¬ CF) :
    F ∨ PairOrder.F Orders.Nat_ (JoinNetwork3.Less3 l1 l2 l3)
      (0, .t1 m') (0, .t1 m) ∨ (¬ CF ∧
        ((0 : Nat), (JoinNetwork3.Sum3.t1 m : JoinNetwork3.Sum3 P1 P2 P3)) =
        (0, .t1 m') ∧ c = c') := by
  rcases h with h | h | ⟨a, rfl, rfl⟩
  · exact Or.inl (hF h)
  · exact Or.inr (Or.inl (Or.inr ⟨rfl, Or.inl h⟩))
  · exact Or.inr (Or.inr ⟨hC a, rfl, rfl⟩)

theorem task_step2 {P1 P2 P3 CT : Type} (l1 : Order.T P1) (l2 : Order.T P2)
    (l3 : Order.T P3) (m m' : P2) (c c' : CT) (F F1 CF CF1 : Prop)
    (h : F1 ∨ l2 m' m ∨ (¬ CF1 ∧ m = m' ∧ c = c')) (hF : F1 → F)
    (hC : ¬ CF1 → ¬ CF) :
    F ∨ PairOrder.F Orders.Nat_ (JoinNetwork3.Less3 l1 l2 l3)
      (0, .t2 m') (0, .t2 m) ∨ (¬ CF ∧
        ((0 : Nat), (JoinNetwork3.Sum3.t2 m : JoinNetwork3.Sum3 P1 P2 P3)) =
        (0, .t2 m') ∧ c = c') := by
  rcases h with h | h | ⟨a, rfl, rfl⟩
  · exact Or.inl (hF h)
  · exact Or.inr (Or.inl (Or.inr ⟨rfl, Or.inr (Or.inl h)⟩))
  · exact Or.inr (Or.inr ⟨hC a, rfl, rfl⟩)

theorem task_step3 {P1 P2 P3 CT : Type} (l1 : Order.T P1) (l2 : Order.T P2)
    (l3 : Order.T P3) (m m' : P3) (c c' : CT) (F F1 CF CF1 : Prop)
    (h : F1 ∨ l3 m' m ∨ (¬ CF1 ∧ m = m' ∧ c = c')) (hF : F1 → F)
    (hC : ¬ CF1 → ¬ CF) :
    F ∨ PairOrder.F Orders.Nat_ (JoinNetwork3.Less3 l1 l2 l3)
      (0, .t3 m') (0, .t3 m) ∨ (¬ CF ∧
        ((0 : Nat), (JoinNetwork3.Sum3.t3 m : JoinNetwork3.Sum3 P1 P2 P3)) =
        (0, .t3 m') ∧ c = c') := by
  rcases h with h | h | ⟨a, rfl, rfl⟩
  · exact Or.inl (hF h)
  · exact Or.inr (Or.inl (Or.inr ⟨rfl, Or.inr (Or.inr h)⟩))
  · exact Or.inr (Or.inr ⟨hC a, rfl, rfl⟩)

theorem composition3_refinesTask_global
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (atask : ProofBuilder.AbstractTask
        (JoinProgram3.U3 S1.Task S2.Task S3.Task))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3))
    (ctr : EnumeratedNetwork.Transition (JoinProgram3.X3 S1.Context S2.Context S3.Context)
        NN) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params)
    (h6 : match ctr with | .global _ => True | _ => False)
    (h7 : EnumeratedNetwork.TransitionOk cst ctr) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec vx.Tickp
        (ProofBuilder.InitAt params (vx.Init (tt.priv crypto) params))
      (vx.extra' crypto codec (tt.priv crypto))
        (vx.node' crypto codec (tt.priv crypto))
        (vx.Fair crypto codec (tt.priv crypto))

    let eprog :=
        ProgramCodec.program (ProofBuilder.networkProgram tt.prog) codec
    let eref := tt.ref crypto addr params codec
    SimpleInductive.SemirefinesTask (NetworkAbstraction.innerSemirefinement
        (ProofBuilder.ContextStepAt tt.ContextStep crypto codec
            (tt.priv crypto))
        eref)
      (SimpleNetwork.spec eprog crypto addr params) (tspec codec) atask cst ctr := by
  obtain ⟨i1, i2, i3, p1, p2, p3, o1, o2, o3⟩ :=
    component_okFor t1 t2 t3 crypto codec params h1 h2 h3 h4 h5
  obtain ⟨-, -, -, ⟨-, -, -, rt1⟩, -, -, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨-, -, -, ⟨-, -, -, rt2⟩, -, -, -⟩ := o2 ⟨p2, i2⟩
  obtain ⟨-, -, -, ⟨-, -, -, rt3⟩, -, -, -⟩ := o3 ⟨p3, i3⟩
  rcases ctr with g | ⟨dest, ctx, l⟩
  swap
  · exact absurd h6 id
  rintro tt vx tspec eprog eref ⟨hcond, hinv⟩
  obtain ⟨v1, v2, v3, x1, x2, x3, hp⟩ := hinv
  obtain ⟨hcp1, hcp2, hcp3⟩ :=
    contextStep_parts3 t1 t2 t3 crypto codec params cst (.global g) x1 x2 x3
      hcond
  rw [filterTransition_ok _ _ h7] at hcp1 hcp2 hcp3
  simp only [AbstractProtocol3.wrapTransition, AbstractProtocol3.lockstep1,
    AbstractProtocol3.lockstep2, AbstractProtocol3.lockstep3] at hcp1 hcp2 hcp3
  obtain ⟨ok1, ok2, ok3, e1, e2, e3, -⟩ :=
    step_commute_global (addr := addr) t1 t2 t3 crypto codec cst
    (.global g) (t1.prog.handle (SumCodec3.codec1 codec))
      (t2.prog.handle (SumCodec3.codec2 codec))
    (t3.prog.handle (SumCodec3.codec3 codec)) eprog.handle trivial h7
  have f1 := filterTransition_ok (JoinNetwork3.projState1 codec cst)
    (.global g : EnumeratedNetwork.Transition S1.Context NN) ok1
  have f2 := filterTransition_ok (JoinNetwork3.projState2 codec cst)
    (.global g : EnumeratedNetwork.Transition S2.Context NN) ok2
  have f3 := filterTransition_ok (JoinNetwork3.projState3 codec cst)
    (.global g : EnumeratedNetwork.Transition S3.Context NN) ok3
  have fpg := fun task => JoinNetwork3.fair_project_global codec cst
    (.global g : EnumeratedNetwork.Transition
        (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN) task trivial
  obtain ⟨ee1, ee2, ee3, -⟩ :=
    crossInvar_invert crypto codec cst _ _ _ _ _ _ _ _ _ _ _ _ x1 x2 x3
  rcases atask with _ | _ | (pp | p | c)
  · have r := rt1 .stabilizeF (JoinNetwork3.projState1 codec cst) (.global g)
      ⟨hcp1, v1⟩
    simp only [eref, tt, treeFrom3, treeFrom3Refinement,
        NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond]
    rw [show JoinNetwork3.projState1 codec
      ((SimpleNetwork.spec eprog crypto addr params).next cst (.global g)) =
         _ from e1]
    refine task_step1 _ _ _ _ _ _ _ _ _ _ _ r ?_ ?_
    · intro hf
      simp only [NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        NetworkAbstraction.interpretTransition,
        filterTransition_ok _ _ h7, f1, tspec, ProofBuilder.abstractSpec,
        ProofBuilder.Fair] at hf ⊢
      rcases g <;> simp at hf ⊢
    · exact fun hn hf => hn ((fpg _).1 hf)
  · have r := rt1 .tickF (JoinNetwork3.projState1 codec cst) (.global g)
      ⟨hcp1, v1⟩
    simp only [eref, tt, treeFrom3, treeFrom3Refinement,
        NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond]
    rw [show JoinNetwork3.projState1 codec
      ((SimpleNetwork.spec eprog crypto addr params).next cst (.global g)) =
         _ from e1]
    refine task_step1 _ _ _ _ _ _ _ _ _ _ _ r ?_ ?_
    · intro hf
      simp only [NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        NetworkAbstraction.interpretTransition,
        filterTransition_ok _ _ h7, f1, tspec, ProofBuilder.abstractSpec,
        ProofBuilder.Fair] at hf ⊢
      rcases g
      · simp at hf
      · refine ⟨trivial, ?_⟩
        simp only [vx, tt, treeFrom3, AbstractProtocol3.spec,
          AbstractProtocol3.And_, ee1, ee2, ee3]
        exact ⟨x1.2.2.2.2.2.1 (ok1 trivial), x2.2.2.2.2.2.1 (ok2 trivial),
          x3.2.2.2.2.2.1 (ok3 trivial)⟩
      · simp at hf
    · exact fun hn hf => hn ((fpg _).1 hf)
  · have r := rt1 (.extraF pp) (JoinNetwork3.projState1 codec cst) (.global g)
          ⟨hcp1, v1⟩
    simp only [eref, tt, treeFrom3, treeFrom3Refinement,
        NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond]
    rw [show JoinNetwork3.projState1 codec
      ((SimpleNetwork.spec eprog crypto addr params).next cst (.global g)) =
         _ from e1]
    refine task_step1 _ _ _ _ _ _ _ _ _ _ _ r ?_ ?_
    · intro hf
      simp only [NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        NetworkAbstraction.interpretTransition,
        filterTransition_ok _ _ h7, f1, tspec, ProofBuilder.abstractSpec,
        ProofBuilder.Fair] at hf ⊢
      simp only [vx, tt, treeFrom3, AbstractProtocol3.spec,
        AbstractProtocol3.Fair,
        AbstractProtocol3.transition1, treeFrom3Priv, ee1]
      exact hf
    · exact fun hn hf => hn ((fpg _).1 hf)
  · have r := rt2 (.extraF p) (JoinNetwork3.projState2 codec cst) (.global g)
      ⟨hcp2, v2⟩
    simp only [eref, tt, treeFrom3, treeFrom3Refinement,
        NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond]
    rw [show JoinNetwork3.projState2 codec
      ((SimpleNetwork.spec eprog crypto addr params).next cst (.global g)) =
         _ from e2]
    refine task_step2 _ _ _ _ _ _ _ _ _ _ _ r ?_ ?_
    · intro hf
      simp only [NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        NetworkAbstraction.interpretTransition,
        filterTransition_ok _ _ h7, f2, tspec, ProofBuilder.abstractSpec,
        ProofBuilder.Fair] at hf ⊢
      simp only [vx, tt, treeFrom3, AbstractProtocol3.spec,
        AbstractProtocol3.Fair,
        AbstractProtocol3.transition2, treeFrom3Priv, ee2]
      exact hf
    · exact fun hn hf => hn ((fpg _).2.1 hf)
  · have r := rt3 (.extraF c) (JoinNetwork3.projState3 codec cst) (.global g)
      ⟨hcp3, v3⟩
    simp only [eref, tt, treeFrom3, treeFrom3Refinement,
        NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond]
    rw [show JoinNetwork3.projState3 codec
      ((SimpleNetwork.spec eprog crypto addr params).next cst (.global g)) =
         _ from e3]
    refine task_step3 _ _ _ _ _ _ _ _ _ _ _ r ?_ ?_
    · intro hf
      simp only [NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        NetworkAbstraction.interpretTransition,
        filterTransition_ok _ _ h7, f3, tspec, ProofBuilder.abstractSpec,
        ProofBuilder.Fair] at hf ⊢
      simp only [vx, tt, treeFrom3, AbstractProtocol3.spec,
        AbstractProtocol3.Fair,
        AbstractProtocol3.transition3, treeFrom3Priv, ee3]
      exact hf
    · exact fun hn hf => hn ((fpg _).2.2 hf)

theorem composition3_refinesTask_local
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (atask : ProofBuilder.AbstractTask
        (JoinProgram3.U3 S1.Task S2.Task S3.Task))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3))
    (ctr : EnumeratedNetwork.Transition (JoinProgram3.X3 S1.Context S2.Context S3.Context)
        NN) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params)
    (h6 : match ctr with | .local_ .. => True | _ => False) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec vx.Tickp
        (ProofBuilder.InitAt params (vx.Init (tt.priv crypto) params))
      (vx.extra' crypto codec (tt.priv crypto))
        (vx.node' crypto codec (tt.priv crypto))
        (vx.Fair crypto codec (tt.priv crypto))

    let eprog :=
        ProgramCodec.program (ProofBuilder.networkProgram tt.prog) codec
    let eref := tt.ref crypto addr params codec
    SimpleInductive.SemirefinesTask (NetworkAbstraction.innerSemirefinement
        (ProofBuilder.ContextStepAt tt.ContextStep crypto codec
            (tt.priv crypto))
        eref)
      (SimpleNetwork.spec eprog crypto addr params) (tspec codec) atask cst ctr := by
  obtain ⟨i1, i2, i3, p1, p2, p3, o1, o2, o3⟩ :=
    component_okFor t1 t2 t3 crypto codec params h1 h2 h3 h4 h5
  obtain ⟨-, -, -, ⟨-, -, -, rt1⟩, -, -, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨-, -, -, ⟨-, -, -, rt2⟩, -, -, -⟩ := o2 ⟨p2, i2⟩
  obtain ⟨-, -, -, ⟨-, -, -, rt3⟩, -, -, -⟩ := o3 ⟨p3, i3⟩
  rcases ctr with g | ⟨dest, ctx, l⟩
  · exact absurd h6 id
  rintro tt vx tspec eprog eref ⟨hcond, hinv⟩
  obtain ⟨v1, v2, v3, x1, x2, x3, hp⟩ := hinv
  obtain ⟨hcp1, hcp2, hcp3⟩ :=
    contextStep_parts3 t1 t2 t3 crypto codec params cst (.local_ dest ctx l) x1
      x2 x3 hcond
  obtain ⟨pend', sc1, sc2, sc3⟩ :=
    step_commute_local t1 t2 t3 crypto codec params cst
    (.local_ dest ctx l) h1 h2 h3 h4 h5 trivial hp
  obtain ⟨tok1, tok2, tok3, -⟩ :=
      transitionOk_agree codec cst (.local_ dest ctx l) trivial
  obtain ⟨ag1, ag2, ag3, ag4, ag5, ag6, ag7⟩ :=
    crossInvar_agree crypto codec cst _ _ _ _ _ _ _ _ _ _ _ _ x1 x2 x3
  obtain ⟨-, -, -, cl, ch, -, -, -⟩ :=
    crossInvar_invert crypto codec cst _ _ _ _ _ _ _ _ _ _ _ _ x1 x2 x3
  obtain ⟨⟨l1, hl1⟩, ⟨l2, hl2⟩, ⟨l3, hl3⟩⟩ :=
    lockstep_local_all (C1 := S1.Context) (C2 := S2.Context)
      (C3 := S3.Context) codec dest l
  obtain ⟨c, hc, hcx⟩ : ∃ c, AbstractProtocol3.wrapTransition (⟨t1.spec.vx.ctx0,
      t2.spec.vx.ctx0,
      t3.spec.vx.ctx0⟩ : JoinProgram3.X3 S1.Context S2.Context S3.Context)
      (concatState3
      ((t1.ref crypto addr (params1 params) (SumCodec3.codec1 codec)).st
        (JoinNetwork3.projState1 codec cst))
      ((t2.ref crypto addr (params2 params) (SumCodec3.codec2 codec)).st
        (JoinNetwork3.projState2 codec cst))
      ((t3.ref crypto addr (params3 params) (SumCodec3.codec3 codec)).st
        (JoinNetwork3.projState3 codec cst)))
      (.local_ dest ctx l : EnumeratedNetwork.Transition
          (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN) =
      .local_ dest c l ∧
        (EnumeratedNetwork.TransitionOk cst (.local_ dest ctx l) → c = ctx) := by
    simp only [AbstractProtocol3.wrapTransition]
    split
    · exact ⟨_, rfl, fun _ => rfl⟩
    next hn =>
      refine ⟨_, rfl, fun hok => absurd ⟨?_, ?_⟩ hn⟩
      · rw [cl]; exact hok.1
      · rw [honestNodes_is_some _ _ ch dest (by rw [cl]; exact hok.1)]; exact
            hok.2.1
  have hw1 : EnumeratedNetwork.nextState crypto addr (t1.prog.handle (SumCodec3.codec1 codec))
      (JoinNetwork3.projState1 codec cst) (.local_ dest ctx.pp l1) =
      EnumeratedNetwork.nextState crypto addr (t1.prog.handle (SumCodec3.codec1 codec))
      (JoinNetwork3.projState1 codec cst) (.local_ dest c.pp l1) := by
    by_cases hok : EnumeratedNetwork.TransitionOk cst (.local_ dest ctx l)
    · rw [hcx hok]
    · exact (nextState_ctx_insensitive crypto _ _ _ _ ⟨trivial, trivial⟩ rfl rfl
        (fun h => hok (tok1.2 (by rw [hl1]; exact h)))).2
  have hw2 : EnumeratedNetwork.nextState crypto addr (t2.prog.handle (SumCodec3.codec2 codec))
      (JoinNetwork3.projState2 codec cst) (.local_ dest ctx.p l2) =
      EnumeratedNetwork.nextState crypto addr (t2.prog.handle (SumCodec3.codec2 codec))
      (JoinNetwork3.projState2 codec cst) (.local_ dest c.p l2) := by
    by_cases hok : EnumeratedNetwork.TransitionOk cst (.local_ dest ctx l)
    · rw [hcx hok]
    · exact (nextState_ctx_insensitive crypto _ _ _ _ ⟨trivial, trivial⟩ rfl rfl
        (fun h => hok (tok2.2 (by rw [hl2]; exact h)))).2
  have hw3 : EnumeratedNetwork.nextState crypto addr (t3.prog.handle (SumCodec3.codec3 codec))
      (JoinNetwork3.projState3 codec cst) (.local_ dest ctx.c l3) =
      EnumeratedNetwork.nextState crypto addr (t3.prog.handle (SumCodec3.codec3 codec))
      (JoinNetwork3.projState3 codec cst) (.local_ dest c.c l3) := by
    by_cases hok : EnumeratedNetwork.TransitionOk cst (.local_ dest ctx l)
    · rw [hcx hok]
    · exact (nextState_ctx_insensitive crypto _ _ _ _ ⟨trivial, trivial⟩ rfl rfl
        (fun h => hok (tok3.2 (by rw [hl3]; exact h)))).2
  rw [hl1, hw1] at sc1
  rw [hl2, hw2] at sc2
  rw [hl3, hw3] at sc3
  rw [filterTransition_local, hc, hl1] at hcp1
  rw [filterTransition_local, hc, hl2] at hcp2
  rw [filterTransition_local, hc, hl3] at hcp3
  obtain ⟨ee1, ee2, ee3, -⟩ :=
    crossInvar_invert crypto codec cst _ _ _ _ _ _ _ _ _ _ _ _ x1 x2 x3
  rcases atask with _ | _ | (pp | p | cc)
  · have r := rt1 .stabilizeF (JoinNetwork3.projState1 codec cst)
        (.local_ dest c.pp l1) ⟨hcp1, v1⟩
    simp only [eref, tt, treeFrom3, treeFrom3Refinement,
        NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond]
    rw [show JoinNetwork3.projState1 codec
      ((SimpleNetwork.spec eprog crypto addr params).next cst (.local_ dest ctx l)) =
         _ from sc1]
    refine task_step1 _ _ _ _ _ _ _ _ _ _ _ r ?_ ?_
    · intro hf
      simp only [NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        NetworkAbstraction.interpretTransition,
        filterTransition_local, ProofBuilder.abstractSpec,
        ProofBuilder.Fair] at hf ⊢
    · intro hn hf
      have := (JoinNetwork3.fair_project_local codec cst (.local_ dest ctx l)
        (.local_ dest c l) _ trivial trivial rfl rfl).1 hf
      rw [hl1] at this
      exact hn this
  · have r :=
        rt1 .tickF (JoinNetwork3.projState1 codec cst) (.local_ dest c.pp l1)
          ⟨hcp1, v1⟩
    simp only [eref, tt, treeFrom3, treeFrom3Refinement,
        NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond]
    rw [show JoinNetwork3.projState1 codec
      ((SimpleNetwork.spec eprog crypto addr params).next cst (.local_ dest ctx l)) =
         _ from sc1]
    refine task_step1 _ _ _ _ _ _ _ _ _ _ _ r ?_ ?_
    · intro hf
      simp only [NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        NetworkAbstraction.interpretTransition,
        filterTransition_local, tspec, ProofBuilder.abstractSpec,
        ProofBuilder.Fair] at hf ⊢
      exact hf.1.elim
    · intro hn hf
      have := (JoinNetwork3.fair_project_local codec cst (.local_ dest ctx l)
        (.local_ dest c l) _ trivial trivial rfl rfl).1 hf
      rw [hl1] at this
      exact hn this
  · have r := rt1 (.extraF pp) (JoinNetwork3.projState1 codec cst)
        (.local_ dest c.pp l1) ⟨hcp1, v1⟩
    simp only [eref, tt, treeFrom3, treeFrom3Refinement,
        NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond]
    rw [show JoinNetwork3.projState1 codec
      ((SimpleNetwork.spec eprog crypto addr params).next cst (.local_ dest ctx l)) =
         _ from sc1]
    refine task_step1 _ _ _ _ _ _ _ _ _ _ _ r ?_ ?_
    · intro hf
      simp only [NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        NetworkAbstraction.interpretTransition,
        filterTransition_local, tspec, ProofBuilder.abstractSpec,
        ProofBuilder.Fair] at hf ⊢
      simp only [vx, tt, treeFrom3, AbstractProtocol3.spec,
        AbstractProtocol3.Fair,
        AbstractProtocol3.transition1, treeFrom3Priv, ee1]
      convert hf using 3
      all_goals first
        | rfl
        | (rw [← hl1]; exact congrArg _ hc)
    · intro hn hf
      have := (JoinNetwork3.fair_project_local codec cst (.local_ dest ctx l)
        (.local_ dest c l) _ trivial trivial rfl rfl).1 hf
      rw [hl1] at this
      exact hn this
  · have r := rt2 (.extraF p) (JoinNetwork3.projState2 codec cst)
        (.local_ dest c.p l2) ⟨hcp2, v2⟩
    simp only [eref, tt, treeFrom3, treeFrom3Refinement,
        NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond]
    rw [show JoinNetwork3.projState2 codec
      ((SimpleNetwork.spec eprog crypto addr params).next cst (.local_ dest ctx l)) =
         _ from sc2]
    refine task_step2 _ _ _ _ _ _ _ _ _ _ _ r ?_ ?_
    · intro hf
      simp only [NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        NetworkAbstraction.interpretTransition,
        filterTransition_local, tspec, ProofBuilder.abstractSpec,
        ProofBuilder.Fair] at hf ⊢
      simp only [vx, tt, treeFrom3, AbstractProtocol3.spec,
        AbstractProtocol3.Fair,
        AbstractProtocol3.transition2, treeFrom3Priv, ee2]
      convert hf using 3
      all_goals first
        | rfl
        | (rw [← hl2]; exact congrArg _ hc)
    · intro hn hf
      have := (JoinNetwork3.fair_project_local codec cst (.local_ dest ctx l)
        (.local_ dest c l) _ trivial trivial rfl rfl).2.1 hf
      rw [hl2] at this
      exact hn this
  · have r := rt3 (.extraF cc) (JoinNetwork3.projState3 codec cst)
        (.local_ dest c.c l3) ⟨hcp3, v3⟩
    simp only [eref, tt, treeFrom3, treeFrom3Refinement,
        NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond]
    rw [show JoinNetwork3.projState3 codec
      ((SimpleNetwork.spec eprog crypto addr params).next cst (.local_ dest ctx l)) =
         _ from sc3]
    refine task_step3 _ _ _ _ _ _ _ _ _ _ _ r ?_ ?_
    · intro hf
      simp only [NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        NetworkAbstraction.interpretTransition,
        filterTransition_local, tspec, ProofBuilder.abstractSpec,
        ProofBuilder.Fair] at hf ⊢
      simp only [vx, tt, treeFrom3, AbstractProtocol3.spec,
        AbstractProtocol3.Fair,
        AbstractProtocol3.transition3, treeFrom3Priv, ee3]
      convert hf using 3
      all_goals first
        | rfl
        | (rw [← hl3]; exact congrArg _ hc)
    · intro hn hf
      have := (JoinNetwork3.fair_project_local codec cst (.local_ dest ctx l)
        (.local_ dest c l) _ trivial trivial rfl rfl).2.2 hf
      rw [hl3] at this
      exact hn this

theorem nextState_noop {N C NN : Type} (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (h : EnumeratedNetwork.Handler N C NN) (st : EnumeratedNetwork.State N) :
    EnumeratedNetwork.nextState crypto addr h st (JoinNetwork3.noopFor C NN) = st := by
  unfold EnumeratedNetwork.nextState JoinNetwork3.noopFor
  split <;> rfl

theorem filter_noop {N C NN : Type} (st : EnumeratedNetwork.State N) :
    NetworkAbstraction.filterTransition st
      (.global .noop : EnumeratedNetwork.Transition C NN) = .global .noop :=
  filterTransition_ok _ _ (fun h => h.elim)

theorem composition3_refinesTask_global_stutter
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (atask : ProofBuilder.AbstractTask
        (JoinProgram3.U3 S1.Task S2.Task S3.Task))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3))
    (ctr : EnumeratedNetwork.Transition (JoinProgram3.X3 S1.Context S2.Context S3.Context)
        NN) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params)
    (h6 : match ctr with | .global _ => True | _ => False)
    (h7 : ¬ EnumeratedNetwork.TransitionOk cst ctr) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec vx.Tickp
        (ProofBuilder.InitAt params (vx.Init (tt.priv crypto) params))
      (vx.extra' crypto codec (tt.priv crypto))
        (vx.node' crypto codec (tt.priv crypto))
        (vx.Fair crypto codec (tt.priv crypto))

    let eprog :=
        ProgramCodec.program (ProofBuilder.networkProgram tt.prog) codec
    let eref := tt.ref crypto addr params codec
    SimpleInductive.SemirefinesTask (NetworkAbstraction.innerSemirefinement
        (ProofBuilder.ContextStepAt tt.ContextStep crypto codec
            (tt.priv crypto))
        eref)
      (SimpleNetwork.spec eprog crypto addr params) (tspec codec) atask cst ctr := by
  obtain ⟨i1, i2, i3, p1, p2, p3, o1, o2, o3⟩ :=
    component_okFor t1 t2 t3 crypto codec params h1 h2 h3 h4 h5
  obtain ⟨-, -, -, ⟨-, -, -, rt1⟩, -, -, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨-, -, -, ⟨-, -, -, rt2⟩, -, -, -⟩ := o2 ⟨p2, i2⟩
  obtain ⟨-, -, -, ⟨-, -, -, rt3⟩, -, -, -⟩ := o3 ⟨p3, i3⟩
  rcases ctr with g | ⟨dest, ctx, l⟩
  swap
  · exact absurd h6 id
  have hg : g = .tick := by
    rcases g
    · exact absurd (fun h => h.elim) h7
    · rfl
    · exact absurd (fun h => h.elim) h7
  subst hg
  have htk : ¬ EnumeratedNetwork.TickOk cst.sched cst.nodes.length :=
      fun h => h7 (fun _ => h)
  rintro tt vx tspec eprog eref ⟨hcond, hinv⟩
  obtain ⟨v1, v2, v3, x1, x2, x3, hp⟩ := hinv
  have hcs : EnumeratedNetwork.nextState crypto addr eprog.handle cst
      (.global .tick : EnumeratedNetwork.Transition
          (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN) = cst := by
    simp [EnumeratedNetwork.nextState, h7]
  have hf0 : NetworkAbstraction.filterTransition cst
      (.global .tick : EnumeratedNetwork.Transition
          (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN) =
      JoinNetwork3.noopFor _ NN := by
    simp [NetworkAbstraction.filterTransition, htk, JoinNetwork3.noopFor]
  obtain ⟨hcp1, hcp2, hcp3⟩ :=
    contextStep_parts3 t1 t2 t3 crypto codec params cst (.global .tick) x1 x2
      x3 hcond
  rw [hf0] at hcp1 hcp2 hcp3
  simp only [JoinNetwork3.noopFor, AbstractProtocol3.wrapTransition,
    AbstractProtocol3.lockstep1, AbstractProtocol3.lockstep2,
    AbstractProtocol3.lockstep3] at hcp1 hcp2 hcp3
  have fpn := fun task => JoinNetwork3.fair_project_global_noop codec cst
    (.global .tick : EnumeratedNetwork.Transition
        (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN) task
      trivial trivial htk
  obtain ⟨ee1, ee2, ee3, -⟩ :=
    crossInvar_invert crypto codec cst _ _ _ _ _ _ _ _ _ _ _ _ x1 x2 x3
  rcases atask with _ | _ | (pp | p | cc)
  · have r := rt1 .stabilizeF (JoinNetwork3.projState1 codec cst)
        (JoinNetwork3.noopFor S1.Context NN) ⟨hcp1, v1⟩
    simp only [eref, tt, treeFrom3, treeFrom3Refinement,
        NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond]
    rw
        [show (SimpleNetwork.spec eprog crypto addr params).next cst
          (.global .tick) = cst from hcs]
    rw
      [show (SimpleNetwork.spec
        (ProgramCodec.program (ProofBuilder.networkProgram t1.prog)
      (SumCodec3.codec1 codec)) crypto addr (params1 params)).next
         (JoinNetwork3.projState1 codec cst)
      (JoinNetwork3.noopFor S1.Context NN) =
        JoinNetwork3.projState1 codec cst from
      nextState_noop crypto (addr := addr) (t1.prog.handle (SumCodec3.codec1 codec)) _] at r
    refine task_step1 _ _ _ _ _ _ _ _ _ _ _ r ?_ ?_
    · intro hf
      simp only [NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        NetworkAbstraction.interpretTransition,
        filter_noop, ProofBuilder.abstractSpec, ProofBuilder.Fair,
        JoinNetwork3.noopFor] at hf ⊢

    · exact fun hn hf => hn ((fpn _).1 hf)
  · have r := rt1 .tickF (JoinNetwork3.projState1 codec cst)
        (JoinNetwork3.noopFor S1.Context NN) ⟨hcp1, v1⟩
    simp only [eref, tt, treeFrom3, treeFrom3Refinement,
        NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond]
    rw
        [show (SimpleNetwork.spec eprog crypto addr params).next cst
          (.global .tick) = cst from hcs]
    rw
      [show (SimpleNetwork.spec
        (ProgramCodec.program (ProofBuilder.networkProgram t1.prog)
      (SumCodec3.codec1 codec)) crypto addr (params1 params)).next
         (JoinNetwork3.projState1 codec cst)
      (JoinNetwork3.noopFor S1.Context NN) =
        JoinNetwork3.projState1 codec cst from
      nextState_noop crypto (addr := addr) (t1.prog.handle (SumCodec3.codec1 codec)) _] at r
    refine task_step1 _ _ _ _ _ _ _ _ _ _ _ r ?_ ?_
    · intro hf
      simp only [NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        NetworkAbstraction.interpretTransition,
        filter_noop, hf0, tspec, ProofBuilder.abstractSpec, ProofBuilder.Fair,
        JoinNetwork3.noopFor] at hf ⊢
      exact hf.1.elim

    · exact fun hn hf => hn ((fpn _).1 hf)
  · have r := rt1 (.extraF pp) (JoinNetwork3.projState1 codec cst)
        (JoinNetwork3.noopFor S1.Context NN) ⟨hcp1, v1⟩
    simp only [eref, tt, treeFrom3, treeFrom3Refinement,
        NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond]
    rw
        [show (SimpleNetwork.spec eprog crypto addr params).next cst
          (.global .tick) = cst from hcs]
    rw
      [show (SimpleNetwork.spec
        (ProgramCodec.program (ProofBuilder.networkProgram t1.prog)
      (SumCodec3.codec1 codec)) crypto addr (params1 params)).next
         (JoinNetwork3.projState1 codec cst)
      (JoinNetwork3.noopFor S1.Context NN) =
        JoinNetwork3.projState1 codec cst from
      nextState_noop crypto (addr := addr) (t1.prog.handle (SumCodec3.codec1 codec)) _] at r
    refine task_step1 _ _ _ _ _ _ _ _ _ _ _ r ?_ ?_
    · intro hf
      simp only [NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        NetworkAbstraction.interpretTransition,
        filter_noop, hf0, tspec, ProofBuilder.abstractSpec, ProofBuilder.Fair,
        JoinNetwork3.noopFor] at hf ⊢
      simp only [vx, tt, treeFrom3, AbstractProtocol3.spec,
        AbstractProtocol3.Fair,
        AbstractProtocol3.transition1, treeFrom3Priv, ee1]
      exact hf
    · exact fun hn hf => hn ((fpn _).1 hf)
  · have r := rt2 (.extraF p) (JoinNetwork3.projState2 codec cst)
        (JoinNetwork3.noopFor S2.Context NN) ⟨hcp2, v2⟩
    simp only [eref, tt, treeFrom3, treeFrom3Refinement,
        NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond]
    rw
        [show (SimpleNetwork.spec eprog crypto addr params).next cst
          (.global .tick) = cst from hcs]
    rw
      [show (SimpleNetwork.spec
        (ProgramCodec.program (ProofBuilder.networkProgram t2.prog)
      (SumCodec3.codec2 codec)) crypto addr (params2 params)).next
         (JoinNetwork3.projState2 codec cst)
      (JoinNetwork3.noopFor S2.Context NN) =
        JoinNetwork3.projState2 codec cst from
      nextState_noop crypto (addr := addr) (t2.prog.handle (SumCodec3.codec2 codec)) _] at r
    refine task_step2 _ _ _ _ _ _ _ _ _ _ _ r ?_ ?_
    · intro hf
      simp only [NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        NetworkAbstraction.interpretTransition,
        filter_noop, hf0, tspec, ProofBuilder.abstractSpec, ProofBuilder.Fair,
        JoinNetwork3.noopFor] at hf ⊢
      simp only [vx, tt, treeFrom3, AbstractProtocol3.spec,
        AbstractProtocol3.Fair,
        AbstractProtocol3.transition2, treeFrom3Priv, ee2]
      exact hf
    · exact fun hn hf => hn ((fpn _).2.1 hf)
  · have r := rt3 (.extraF cc) (JoinNetwork3.projState3 codec cst)
        (JoinNetwork3.noopFor S3.Context NN) ⟨hcp3, v3⟩
    simp only [eref, tt, treeFrom3, treeFrom3Refinement,
        NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond]
    rw
        [show (SimpleNetwork.spec eprog crypto addr params).next cst
          (.global .tick) = cst from hcs]
    rw
      [show (SimpleNetwork.spec
        (ProgramCodec.program (ProofBuilder.networkProgram t3.prog)
      (SumCodec3.codec3 codec)) crypto addr (params3 params)).next
         (JoinNetwork3.projState3 codec cst)
      (JoinNetwork3.noopFor S3.Context NN) =
        JoinNetwork3.projState3 codec cst from
      nextState_noop crypto (addr := addr) (t3.prog.handle (SumCodec3.codec3 codec)) _] at r
    refine task_step3 _ _ _ _ _ _ _ _ _ _ _ r ?_ ?_
    · intro hf
      simp only [NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        NetworkAbstraction.interpretTransition,
        filter_noop, hf0, tspec, ProofBuilder.abstractSpec, ProofBuilder.Fair,
        JoinNetwork3.noopFor] at hf ⊢
      simp only [vx, tt, treeFrom3, AbstractProtocol3.spec,
        AbstractProtocol3.Fair,
        AbstractProtocol3.transition3, treeFrom3Priv, ee3]
      exact hf
    · exact fun hn hf => hn ((fpn _).2.2 hf)

theorem composition3_refinesTask
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (atask : ProofBuilder.AbstractTask
        (JoinProgram3.U3 S1.Task S2.Task S3.Task))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3))
    (ctr : EnumeratedNetwork.Transition (JoinProgram3.X3 S1.Context S2.Context S3.Context)
        NN) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec vx.Tickp
        (ProofBuilder.InitAt params (vx.Init (tt.priv crypto) params))
      (vx.extra' crypto codec (tt.priv crypto))
        (vx.node' crypto codec (tt.priv crypto))
        (vx.Fair crypto codec (tt.priv crypto))

    let eprog :=
        ProgramCodec.program (ProofBuilder.networkProgram tt.prog) codec
    let eref := tt.ref crypto addr params codec
    SimpleInductive.SemirefinesTask (NetworkAbstraction.innerSemirefinement
        (ProofBuilder.ContextStepAt tt.ContextStep crypto codec
            (tt.priv crypto))
        eref)
      (SimpleNetwork.spec eprog crypto addr params) (tspec codec) atask cst ctr := by
  rcases ctr with g | ⟨dest, ctx, l⟩
  · by_cases hok : EnumeratedNetwork.TransitionOk cst
        (.global g : EnumeratedNetwork.Transition
            (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN)
    · exact composition3_refinesTask_global t1 t2 t3 crypto codec params atask
        cst _ h1 h2 h3 h4 h5 trivial hok
    · exact composition3_refinesTask_global_stutter t1 t2 t3 crypto codec params
        atask cst _ h1 h2 h3 h4 h5 trivial hok
  · exact composition3_refinesTask_local t1 t2 t3 crypto codec params atask cst
      _ h1 h2 h3 h4 h5 trivial

theorem composition3_refines
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec vx.Tickp
        (ProofBuilder.InitAt params (vx.Init (tt.priv crypto) params))
      (vx.extra' crypto codec (tt.priv crypto))
        (vx.node' crypto codec (tt.priv crypto))
        (vx.Fair crypto codec (tt.priv crypto))

    let prog := ProofBuilder.networkProgram tt.prog
    let eprog := ProgramCodec.program prog codec
    let eref := tt.ref crypto addr params codec
    SimpleInductive.Semirefines (NetworkAbstraction.innerSemirefinement
        (ProofBuilder.ContextStepAt tt.ContextStep crypto codec
            (tt.priv crypto))
        eref)
      (SimpleNetwork.spec eprog crypto addr params) (tspec codec) :=
  ⟨composition3_refines_wellFounded t1 t2 t3 crypto codec params h1 h2 h3 h4 h5,
    fun cst => composition3_refinesInit t1 t2 t3 crypto codec params cst
      h1 h2 h3 h4 h5,
    fun cst ctr => composition3_refinesLocal t1 t2 t3 crypto codec params cst
      ctr h1 h2 h3 h4 h5,
    fun atask cst ctr =>
      composition3_refinesTask t1 t2 t3 crypto codec params atask cst ctr
          h1 h2 h3 h4 h5⟩

theorem init_project {PP1 PP2 PP3 N1 N2 N3 M1 M2 M3 : Type}
    (i1 : Runtime.Initializer PP1 N1) (i2 : Runtime.Initializer PP2 N2)
    (i3 : Runtime.Initializer PP3 N3)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3))
    (h : EnumeratedNetwork.Init (ProgramBuilderSum3.init3 i1 i2 i3) params cst) :
    EnumeratedNetwork.Init i1 (params1 params) (JoinNetwork3.projState1 codec cst) ∧
    EnumeratedNetwork.Init i2 (params2 params) (JoinNetwork3.projState2 codec cst) ∧
    EnumeratedNetwork.Init i3 (params3 params) (JoinNetwork3.projState3 codec cst) := by
  obtain ⟨⟨hti, hsg, hpe, hdo⟩, hnodes⟩ := h
  have hsg' : cst.sched.signed = ∅ := Finset.card_eq_zero.1 hsg
  have hpe' : cst.sched.pendingm = ∅ := Finset.card_eq_zero.1 hpe
  obtain ⟨n1, n2, n3⟩ := initNodes_project i1 i2 i3 params
  refine ⟨⟨⟨hti, ?_, ?_, hdo⟩, ?_⟩, ⟨⟨hti, ?_, ?_, hdo⟩, ?_⟩,
      ⟨⟨hti, ?_, ?_, hdo⟩, ?_⟩⟩
  all_goals try
    (simp [JoinNetwork3.projState1, JoinNetwork3.projState2, JoinNetwork3.projState3,
        JoinNetwork3.scheduleFor, hsg', hpe', NetworkAbstraction.signedFilter,
        JoinNetwork3.pendingFor]; done)
  · simp only [JoinNetwork3.projState1]; rw [← n1, hnodes]
  · simp only [JoinNetwork3.projState2]; rw [← n2, hnodes]
  · simp only [JoinNetwork3.projState3]; rw [← n3, hnodes]

theorem composition3_invarOkInit
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let txinvar := ProofBuilder.CrossInvar crypto vx.Tickp
      (vx.Qyp crypto codec (tt.priv crypto)) tt.prog.iface
    let prog := ProofBuilder.networkProgram tt.prog
    let eref := tt.ref crypto addr params codec
    NetworkAbstraction.InvarOkInit crypto codec params eref.st
      prog.init txinvar := by
  obtain ⟨i1, i2, i3, p1, p2, p3, o1, o2, o3⟩ :=
    component_okFor t1 t2 t3 crypto codec params h1 h2 h3 h4 h5
  obtain ⟨-, -, -, -, ioi1, -, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨-, -, -, -, ioi2, -, -⟩ := o2 ⟨p2, i2⟩
  obtain ⟨-, -, -, -, ioi3, -, -⟩ := o3 ⟨p3, i3⟩
  intro tt vx txinvar prog eref cst hII
  have hI := hII.1
  obtain ⟨hI1, hI2, hI3⟩ :=
      init_project t1.prog.init t2.prog.init t3.prog.init codec params cst hI
  exact crossInvar3 t1 t2 t3 crypto codec params cst _ _ _ h1 h2 h3 h4 h5
    (ioi1 _ ⟨hI1, hI1.1⟩) (ioi2 _ ⟨hI2, hI2.1⟩) (ioi3 _ ⟨hI3, hI3.1⟩)

theorem invarOkNext_from_refinesLocal
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3))
    (ctr : EnumeratedNetwork.Transition (JoinProgram3.X3 S1.Context S2.Context S3.Context)
        NN) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec vx.Tickp
        (ProofBuilder.InitAt params (vx.Init (tt.priv crypto) params))
      (vx.extra' crypto codec (tt.priv crypto))
        (vx.node' crypto codec (tt.priv crypto))
        (vx.Fair crypto codec (tt.priv crypto))

    let txinvar := ProofBuilder.CrossInvar crypto vx.Tickp
        (vx.Qyp crypto codec (tt.priv crypto)) tt.prog.iface
    let eprog :=
        ProgramCodec.program (ProofBuilder.networkProgram tt.prog) codec
    let eref := tt.ref crypto addr params codec
    NetworkAbstraction.InvarOkNextAt crypto addr codec eref.st eref.tr eref.Invar
      (tspec codec).next eprog.handle txinvar
      (ProofBuilder.ContextStepAt tt.ContextStep crypto codec (tt.priv crypto))
      cst ctr := by
  intro tt vx tspec txinvar eprog eref hh
  obtain ⟨hinv, -, hcond⟩ := hh
  obtain ⟨⟨w1, w2, w3, z1, z2, z3, -⟩, heq⟩ :=
    composition3_refinesLocal t1 t2 t3 crypto codec params cst ctr h1
      h2 h3 h4 h5 ⟨hcond, hinv⟩
  have heq' : eref.st (EnumeratedNetwork.next crypto addr eprog.handle cst ctr) =
      (tspec codec).next (eref.st cst)
        (NetworkAbstraction.interpretTransition eref.tr cst ctr) :=
    heq
  show txinvar codec (EnumeratedNetwork.next crypto addr eprog.handle cst
    (NetworkAbstraction.filterTransition cst ctr))
    ((tspec codec).next (eref.st cst)
        (NetworkAbstraction.interpretTransition eref.tr cst ctr))
  rw [NetworkAbstraction.next_filterTransition, ← heq']
  exact crossInvar3 t1 t2 t3 crypto codec params _ _ _ _ h1 h2 h3 h4 h5 z1 z2 z3

theorem composition3_invarOkNext
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec vx.Tickp
        (ProofBuilder.InitAt params (vx.Init (tt.priv crypto) params))
      (vx.extra' crypto codec (tt.priv crypto))
        (vx.node' crypto codec (tt.priv crypto))
        (vx.Fair crypto codec (tt.priv crypto))

    let txinvar := ProofBuilder.CrossInvar crypto vx.Tickp
        (vx.Qyp crypto codec (tt.priv crypto)) tt.prog.iface
    let prog := ProofBuilder.networkProgram tt.prog
    let eprog := ProgramCodec.program prog codec
    let eref := tt.ref crypto addr params codec
    NetworkAbstraction.InvarOkNext crypto addr codec eref.st eref.tr eref.Invar
      (tspec codec).next eprog.handle txinvar
      (ProofBuilder.ContextStepAt tt.ContextStep crypto codec
        (tt.priv crypto)) := by
  intro tt vx tspec txinvar prog eprog eref cst ctr
  exact invarOkNext_from_refinesLocal t1 t2 t3 crypto codec params cst
      ctr h1 h2 h3 h4 h5

theorem composition3_programHandleValid
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let prog := ProofBuilder.networkProgram tt.prog
    let eprog := ProgramCodec.program prog codec
    NetworkAbstraction.ProgramHandleValid eprog.handle crypto codec
      vx.Eqvctx := by
  obtain ⟨i1, i2, i3, p1, p2, p3, o1, o2, o3⟩ :=
    component_okFor t1 t2 t3 crypto codec params h1 h2 h3 h4 h5
  obtain ⟨-, -, -, -, -, -, v1⟩ := o1 ⟨p1, i1⟩
  obtain ⟨-, -, -, -, -, -, v2⟩ := o2 ⟨p2, i2⟩
  obtain ⟨-, -, -, -, -, -, v3⟩ := o3 ⟨p3, i3⟩
  intro tt vx prog eprog node inputb ctx honest signed time
  rcases inputb with ⟨isys, env, cx, evt⟩
  have hc1 :=
    fun env => handle_canonical (t1.prog.handle (SumCodec3.codec1 codec)) crypto
    _ _
    node.1.1 cx.pp ctx.pp (ProgramBuilderSum3.eventFor codec.dec 1 evt) honest
      signed
    (NetworkAbstraction.signedFilter codec signed) time env v1
    (JoinNetwork3.signedFilter_absorb1 codec signed)
  have hc2 :=
    fun env => handle_canonical (t2.prog.handle (SumCodec3.codec2 codec)) crypto
    _ _ node.1.2 cx.p ctx.p (ProgramBuilderSum3.eventFor codec.dec 2 evt) honest
      signed
    (NetworkAbstraction.signedFilter codec signed) time env v2
    (JoinNetwork3.signedFilter_absorb2 codec signed)
  have hc3 :=
    fun env => handle_canonical (t3.prog.handle (SumCodec3.codec3 codec)) crypto
    _ _ node.2 cx.c ctx.c (ProgramBuilderSum3.eventFor codec.dec 3 evt) honest
      signed
    (NetworkAbstraction.signedFilter codec signed) time env v3
    (JoinNetwork3.signedFilter_absorb3 codec signed)
  simp only at hc1 hc2 hc3
  generalize t1.prog.handle (SumCodec3.codec1 codec) node.1.1
    { sys := EnumeratedNetwork.procedures crypto honest signed time, env :=
        ∅, ctx := cx.pp,
      evt := ProgramBuilderSum3.eventFor codec.dec 1 evt } = B1 at hc1
  generalize t2.prog.handle (SumCodec3.codec2 codec) node.1.2
    { sys := EnumeratedNetwork.procedures crypto honest signed time, env :=
        ∅, ctx := cx.p,
      evt := ProgramBuilderSum3.eventFor codec.dec 2 evt } = B2 at hc2
  generalize t3.prog.handle (SumCodec3.codec3 codec) node.2
    { sys := EnumeratedNetwork.procedures crypto honest signed time, env :=
        ∅, ctx := cx.c,
      evt := ProgramBuilderSum3.eventFor codec.dec 3 evt } = B3 at hc3
  simp only [NetworkAbstraction.ProgramHandleValidAt, eprog, prog, tt,
    ProgramCodec.program,
    ProofBuilder.networkProgram, treeFrom3, ProgramBuilderSum3.fold3,
    ProgramBuilderSum3.handle3]
  have A1 := fun e => (hc1 e).1
  have A2 := fun e => (hc2 e).1
  have A3 := fun e => (hc3 e).1
  have V1 := fun e => (hc1 e).2.1
  have V2 := fun e => (hc2 e).2.1
  have V3 := fun e => (hc3 e).2.1
  have T1 := (hc1 ∅).2.2.1
  have T2 := (hc2 ∅).2.2.1
  have T3 := (hc3 ∅).2.2.1
  have D1 := fun e => (hc1 e).2.2.2
  have D2 := fun e => (hc2 e).2.2.2
  have D3 := fun e => (hc3 e).2.2.2
  have hv : ({ EnumeratedNetwork.procedures crypto honest signed time with
      verify := EnumeratedNetwork.verifyKey crypto honest
                (NetworkAbstraction.signedFilter codec signed) } :
      EnumeratedNetwork.API NN) =
      EnumeratedNetwork.procedures crypto honest
          (NetworkAbstraction.signedFilter codec signed) time := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [A1, A2, A3, Finset.empty_union, Finset.union_assoc]
  · simp only [A1, A2, A3, Finset.empty_union]
    have u := (projection_encoding_valid codec B1.2).1 T1
    have u2 := (projection_encoding_valid codec B2.2).2.1 T2
    have u3 := (projection_encoding_valid codec B3.2).2.2 T3
    exact sum_encoding_valid _ _ _ (sum_encoding_valid _ _ _ u u2) u3
  · simp only [hv, A1, A2, A3, V1, V2, V3]
  · intro he
    obtain ⟨e1, e2, e3⟩ := he
    simp only [A1, A2, A3, D1 _ e1, D2 _ e2, D3 _ e3]

theorem composition3
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec vx.Tickp
        (ProofBuilder.InitAt params (vx.Init (tt.priv crypto) params))
      (vx.extra' crypto codec (tt.priv crypto))
        (vx.node' crypto codec (tt.priv crypto))
        (vx.Fair crypto codec (tt.priv crypto))

    let txinvar := ProofBuilder.CrossInvar crypto vx.Tickp
        (vx.Qyp crypto codec (tt.priv crypto)) tt.prog.iface
    NetworkAbstraction.SoundnessConditionsP crypto addr codec vx.Eqvctx params
      (tt.ref crypto addr params)
      (ProofBuilder.networkProgram tt.prog)
      tspec txinvar
      (ProofBuilder.ContextStepAt tt.ContextStep crypto codec
          (tt.priv crypto)) :=
  ⟨composition3_refines t1 t2 t3 crypto codec params h1 h2 h3 h4 h5,
    composition3_invarOkInit t1 t2 t3 crypto codec params h1 h2 h3 h4 h5,
    composition3_invarOkNext t1 t2 t3 crypto codec params h1 h2 h3 h4 h5,
    composition3_programHandleValid t1 t2 t3 crypto codec params h1 h2 h3 h4 h5⟩

theorem build_treeFrom3
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) :
    ProofBuilderImplementation.Ok (treeFrom3 t1 t2 t3) := by
  refine ⟨SumCodec3.fold3Codec_invertible _ _ _ h1.1 h2.1 h3.1,
    ProgramBuilderSum3.inertUnderTimeout_from3 _ _ _ h1.2.1 h2.2.1 h3.2.1,
    ProgramBuilderSum3.emptyIsInit_from3 _ _ _ h1.2.2.1 h2.2.2.1 h3.2.2.1, ?_⟩
  intro crypto addr codec params hh
  obtain ⟨hp, hi⟩ := hh
  obtain ⟨q1, q2⟩ :=
      query_conjuncts3 t1 t2 t3 crypto codec params h1 h2 h3 hi hp
  exact ⟨q1, queryEquivalence3 t1 t2 t3 crypto codec params h1 h2 h3 hi hp, q2,
    composition3 t1 t2 t3 crypto codec params h1 h2 h3 hi hp⟩

end ProofBuilderAux3
