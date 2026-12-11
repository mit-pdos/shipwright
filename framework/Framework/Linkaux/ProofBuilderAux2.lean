import Framework.Link.Implementation
import Framework.Linkaux.JoinNetwork2Sum
import Framework.Linkaux.Spec2Proof

open Runtime (NodeID Event)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical
open NetworkAbstraction (handle_canonical signedFilter_idem signedFilter_union)
open EnumeratedNetwork (initNodes_get schedHandle_pending_subset sealMessages_union
    transmitMessages_union)
open JoinNetwork2 (computeParams0_get computeParams1_get)
open AbstractProtocolImplementation (nextNodes_getElem?)
open JoinNetworkImplementation (sum_encoding_valid nextState_noop)

namespace ProofBuilderAux2

theorem codec_agree {M1 M2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) :
    SumCodec2.codec1 codec = AbstractProtocol2Sum.codec1 codec ∧
    SumCodec2.codec2 codec = AbstractProtocol2Sum.codec2 codec :=
  ⟨rfl, rfl⟩

def concatNodes2 {AN1 AN2 : Type} (n1 : List (Option AN1))
    (n2 : List (Option AN2)) : List (Option (JoinProgram2Sum.X2 AN1 AN2)) :=
  if h : n1.length = n2.length then
    Dafny.Seq.gen n1.length (fun i : Fin n1.length =>
      match n1[i], n2[i.val]'(by have := i.isLt; omega) with
      | some v1, some v2 => some ⟨v1, v2⟩
      | _, _ => none)
  else
    []

def concatState2 {AS1 AS2 AN1 AN2 : Type}
    (s1 : ProofBuilder.AbstractState AS1 AN1)
    (s2 : ProofBuilder.AbstractState AS2 AN2) :
    ProofBuilder.AbstractState (JoinProgram2Sum.X2 AS1 AS2)
    (JoinProgram2Sum.X2 AN1 AN2) :=
  { stable := s1.stable,
    delay := s1.delay,
    time := s1.time,
    extra := ⟨s1.extra, s2.extra⟩,
    nodes := concatNodes2 s1.nodes s2.nodes }

def treeFrom2Priv {PC1 PC2 NN : Type} (priv1 : Cryptosystem NN → PC1)
    (priv2 : Cryptosystem NN → PC2) (crypto : Cryptosystem NN) :
    JoinProgram2Sum.X2 PC1 PC2 :=
  ⟨priv1 crypto, priv2 crypto⟩

def params1 {PP1 PP2 : Type} (params : List (Option (PP1 × PP2))) :
    List (Option PP1) :=
  JoinNetwork2.computeParams0 params

def params2 {PP1 PP2 : Type} (params : List (Option (PP1 × PP2))) :
    List (Option PP2) :=
  JoinNetwork2.computeParams1 params

noncomputable def treeFrom2Refinement
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} (t1 : ProofBuilder.Tree N1 NN O1 S1)
    (t2 : ProofBuilder.Tree N2 NN O2 S2) (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (params : List (Option (PP1 × PP2))) :
    NetworkAbstraction.AbstractRefinement (N1 × N2) (JoinProgram2Sum.U2 M1 M2)
    (JoinProgram2Sum.X2 S1.Context S2.Context) NN (ProofBuilder.AbstractState
        (JoinProgram2Sum.X2 S1.ExtraState S2.ExtraState)
        (JoinProgram2Sum.X2 S1.Node S2.Node))
    (JoinProgram2Sum.X2 S1.ExtraTransition S2.ExtraTransition)
    (ProofBuilder.AbstractTask (JoinProgram2Sum.U2 S1.Task S2.Task))
    (Nat × JoinNetwork2.Sum2 O1 O2) :=
  fun (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) =>
    let r1 := t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)
    let r2 := t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)

    { Less := PairOrder.F Orders.Nat_ (JoinNetwork2.Less r1.Less r2.Less),

      st := fun (cst : EnumeratedNetwork.State (N1 × N2)) =>
        concatState2 (r1.st (JoinNetwork2Sum.projState1 codec cst))
          (r2.st (JoinNetwork2Sum.projState2 codec cst)),

      tr := fun (cst : EnumeratedNetwork.State (N1 × N2))
          (ctr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 S1.Context S2.Context)
              NN) =>
        let q1 := JoinNetwork2Sum.projState1 codec cst
        let q2 := JoinNetwork2Sum.projState2 codec cst
        let ctx0 : JoinProgram2Sum.X2 S1.Context S2.Context :=
          ⟨t1.spec.vx.ctx0, t2.spec.vx.ctx0⟩
        let ftr := NetworkAbstraction.filterTransition cst ctr
        let wtr := AbstractProtocol2Sum.wrapTransition ctx0
          (concatState2 (r1.st q1) (r2.st q2)) ftr
        (⟨r1.tr q1 (AbstractProtocol2Sum.lockstep1 codec wtr),
          r2.tr q2 (AbstractProtocol2Sum.lockstep2 codec wtr)⟩ :
          JoinProgram2Sum.X2 S1.ExtraTransition S2.ExtraTransition),

      measure := fun (atask : ProofBuilder.AbstractTask
          (JoinProgram2Sum.U2 S1.Task S2.Task))
          (cst : EnumeratedNetwork.State (N1 × N2)) =>
        match atask with
        | .extraF (.second vc) =>
          let res :=
              r2.measure (.extraF vc) (JoinNetwork2Sum.projState2 codec cst)
          ((0, .t1 res.1), res.2)
        | .stabilizeF =>
          let atask1 : ProofBuilder.AbstractTask S1.Task := .stabilizeF
          let res := r1.measure atask1 (JoinNetwork2Sum.projState1 codec cst)
          ((0, .t0 res.1), res.2)
        | .tickF =>
          let atask1 : ProofBuilder.AbstractTask S1.Task := .tickF
          let res := r1.measure atask1 (JoinNetwork2Sum.projState1 codec cst)
          ((0, .t0 res.1), res.2)
        | .extraF (.first eb) =>
          let atask1 : ProofBuilder.AbstractTask S1.Task := .extraF eb
          let res := r1.measure atask1 (JoinNetwork2Sum.projState1 codec cst)
          ((0, .t0 res.1), res.2),

      Invar := fun (cst : EnumeratedNetwork.State (N1 × N2)) =>
        let q1 := JoinNetwork2Sum.projState1 codec cst
        let q2 := JoinNetwork2Sum.projState2 codec cst
        r1.Invar q1 ∧
        r2.Invar q2 ∧
        ProofBuilder.CrossInvar crypto t1.spec.vx.Tickp
          (t1.spec.vx.Qyp crypto (SumCodec2.codec1 codec) (t1.priv crypto))
            t1.prog.iface
          (SumCodec2.codec1 codec) q1 (r1.st q1) ∧
        ProofBuilder.CrossInvar crypto t2.spec.vx.Tickp
          (t2.spec.vx.Qyp crypto (SumCodec2.codec2 codec) (t2.priv crypto))
            t2.prog.iface
          (SumCodec2.codec2 codec) q2 (r2.st q2) ∧
        (∀ evt, evt ∈ cst.sched.pendingm → (codec.dec evt.msg).isSome) }

noncomputable def treeFrom2 {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} (t1 : ProofBuilder.Tree N1 NN O1 S1)
    (t2 : ProofBuilder.Tree N2 NN O2 S2) :
    ProofBuilder.Tree (N1 × N2) NN (Nat × JoinNetwork2.Sum2 O1 O2)
    (AbstractProtocol2Sum.sig S1 S2) :=
  { prog := ProgramBuilderSum2.fold2 ⟨t1.prog, t2.prog⟩,
    spec := { ParamsOk := ProofBuilder.TreeFrom2ParamsOk t1.spec.ParamsOk
               t2.spec.ParamsOk,
              vx := AbstractProtocol2Sum.spec t1.spec.vx t2.spec.vx },
    priv := treeFrom2Priv t1.priv t2.priv,
    ref := treeFrom2Refinement t1 t2,
    ImplParamsOk := fun dir =>
      ProofBuilder.TreeFrom2ParamsOk (t1.ImplParamsOk dir)
          (t2.ImplParamsOk dir),
    ContextStep := AbstractProtocol2Sum.contextStep t1.spec.vx t2.spec.vx
      t1.ContextStep t2.ContextStep }

theorem treeFrom2_impl_at {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} (t1 : ProofBuilder.Tree N1 NN O1 S1)
    (t2 : ProofBuilder.Tree N2 NN O2 S2) {dir : Runtime.Directory}
    {params : List (Option (PP1 × PP2))}
    (h1 : t1.ImplParamsOk dir (JoinNetwork2.computeParams0 params))
    (h2 : t2.ImplParamsOk dir (JoinNetwork2.computeParams1 params)) :
    (treeFrom2 t1 t2).ImplParamsOk dir params :=
  ⟨h1, h2⟩

theorem relation2 {Q1 Q2 : Type} (eqv1 : Q1 → Q1 → Prop) (eqv2 : Q2 → Q2 → Prop)
    (h1 : Equivalence_.Relation eqv1) (h2 : Equivalence_.Relation eqv2) :
    Equivalence_.Relation (AbstractProtocol2Sum.Equivalence eqv1 eqv2) := by
  obtain ⟨s1, t1⟩ := h1
  obtain ⟨s2, t2⟩ := h2
  refine ⟨fun x y => ?_, fun x y z => ?_⟩
  · simp only [AbstractProtocol2Sum.Equivalence]
    rw [s1, s2]
  · simp only [AbstractProtocol2Sum.Equivalence]
    rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    exact ⟨t1 _ _ _ ⟨a1, b1⟩, t2 _ _ _ ⟨a2, b2⟩⟩

theorem component_okFor {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    Codec.Invertible (SumCodec2.codec1 codec) ∧
    Codec.Invertible (SumCodec2.codec2 codec) ∧
      t1.Admits (crypto.directory addr) (params1 params) ∧
    t2.Admits (crypto.directory addr) (params2 params) ∧
    ProofBuilderImplementation.OkFor t1 crypto addr (SumCodec2.codec1 codec)
    (params1 params) ∧
    ProofBuilderImplementation.OkFor t2 crypto addr (SumCodec2.codec2 codec)
    (params2 params) := by
  have i1 := SumCodec2.codec1_invertible codec h3
  have i2 := SumCodec2.codec2_invertible codec h3
  simp only [treeFrom2, ProofBuilder.Tree.Admits,
      ProofBuilder.TreeFrom2ParamsOk] at h4
  obtain ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ := h4
  exact ⟨i1, i2, ⟨p1, q1⟩, ⟨p2, q2⟩, h1.2.2.2 _ _ _ _, h2.2.2.2 _ _ _ _⟩

theorem query_conjuncts2 {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    let tt := treeFrom2 t1 t2
    let vx := tt.spec.vx
    Equivalence_.Relation vx.Eqvqy ∧
    ProofBuilder.QueryValidCompatible vx.Eqvqy
      (vx.Qyp crypto codec (tt.priv crypto)) := by
  obtain ⟨i1, i2, p1, p2, o1, o2⟩ :=
    component_okFor t1 t2 crypto codec params h1 h2 h3 h4
  obtain ⟨r1, -, c1, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨r2, -, c2, -⟩ := o2 ⟨p2, i2⟩
  refine ⟨relation2 _ _ r1 r2, ?_⟩
  intro st id evt qy qy' hq
  obtain ⟨q1, q2⟩ := hq
  have e1 := c1 (AbstractProtocol2Sum.state1 st) id evt qy.first qy'.first q1
  have e2 := c2 (AbstractProtocol2Sum.state2 st) id evt qy.second qy'.second q2
  exact and_congr e1 e2

theorem queryEquivalence2 {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    let tt := treeFrom2 t1 t2
    let vx := tt.spec.vx
    ProofBuilder.QueryEquivalence crypto codec vx.Eqvqy tt.prog.iface := by
  obtain ⟨i1, i2, p1, p2, o1, o2⟩ :=
    component_okFor t1 t2 crypto codec params h1 h2 h3 h4
  obtain ⟨⟨s1, t1'⟩, e1, -, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨⟨s2, t2'⟩, e2, -, -⟩ := o2 ⟨p2, i2⟩
  intro tt vx node evt honest signed time
  have a1 := e1 node.1 evt honest signed time
  have b1 :=
      e1 node.1 evt honest (NetworkAbstraction.signedFilter codec signed) time
  have a2 := e2 node.2 evt honest signed time
  have b2 :=
      e2 node.2 evt honest (NetworkAbstraction.signedFilter codec signed) time
  simp only [ProofBuilder.QueryEquivalenceAt,
    JoinNetwork2Sum.signedFilter_absorb1,
    JoinNetwork2Sum.signedFilter_absorb2] at a1 b1 a2 b2
  simp only [ProofBuilder.QueryEquivalenceAt, treeFrom2,
    AbstractProtocol2Sum.spec,
    AbstractProtocol2Sum.Equivalence, ProgramBuilderSum2.fold2,
    ProgramBuilderSum2.interface2, tt, vx]
  exact ⟨t1' _ _ _ ⟨a1, (s1 _ _).1 b1⟩, t2' _ _ _ ⟨a2, (s2 _ _).1 b2⟩⟩

theorem projection_tag_separate {M1 M2 : Type} [DecidableEq M1] [DecidableEq M2]
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (data : EnumeratedNetwork.Message)
    (h : Codec.Invertible codec) :
    (NetworkAbstraction.ValidEncoding (SumCodec2.codec1 codec) data →
      ((SumCodec2.codec1 codec).dec data).isSome ∧
      ((SumCodec2.codec2 codec).dec data).isNone) ∧
    (NetworkAbstraction.ValidEncoding (SumCodec2.codec2 codec) data →
      ((SumCodec2.codec1 codec).dec data).isNone ∧
      ((SumCodec2.codec2 codec).dec data).isSome) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    have hx := h (.first x)
    simp only [Codec.invertibleFor, beq_iff_eq] at hx
    simp [SumCodec2.codec1, SumCodec2.codec2, SumCodec2.encode1,
      SumCodec2.decode1, SumCodec2.decode2, hx]
  · rintro ⟨x, rfl⟩
    have hx := h (.second x)
    simp only [Codec.invertibleFor, beq_iff_eq] at hx
    simp [SumCodec2.codec1, SumCodec2.codec2, SumCodec2.encode2,
      SumCodec2.decode1, SumCodec2.decode2, hx]

theorem buffer_keep {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    {MA MX : Type} (ca : Codec.Bytes MA) (cx : Codec.Bytes MX)
    (b : Buffer) (src time : Nat)
    (hv : NetworkAbstraction.TransmissionEncodingValidBuffer ca b)
    (hs : ∀ data, NetworkAbstraction.ValidEncoding ca data →
        (cx.dec data).isSome) :
    JoinNetwork2Sum.pendingFor cx (EnumeratedNetwork.transmitMessages crypto addr b src time) =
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
    simp only [JoinNetwork2Sum.pendingFor, hf]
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
    JoinNetwork2Sum.pendingFor cx (EnumeratedNetwork.transmitMessages crypto addr b src time)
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
    simp only [JoinNetwork2Sum.pendingFor, hf, Finset.image_empty]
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
    {MA M1 M2 : Type} (ca : Codec.Bytes MA)
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (b : Buffer) (src time : Nat)
    (hv : NetworkAbstraction.TransmissionEncodingValidBuffer ca b)
    (hs : ∀ data, NetworkAbstraction.ValidEncoding ca data →
      ((SumCodec2.codec1 codec).dec data).isSome ∨
      ((SumCodec2.codec2 codec).dec data).isSome) :
    ∀ evt, evt ∈ EnumeratedNetwork.transmitMessages crypto addr b src time →
      (codec.dec evt.msg).isSome := by
  intro evt he
  rw [EnumeratedNetwork.mem_transmitMessages] at he
  obtain ⟨tx, htx, _, -, rfl⟩ := he
  have := hs _ (hv tx htx).1
  simp only [SumCodec2.codec1, SumCodec2.codec2, SumCodec2.decode1,
    SumCodec2.decode2] at this
  revert this
  rcases codec.dec tx.msg with _ | ⟨x⟩ | ⟨x⟩ <;> simp

theorem buffer_projection1 {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    {M1 M2 : Type} [DecidableEq M1] [DecidableEq M2]
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (b : Buffer)
    (src : Nat) (time : Nat) (h1 : Codec.Invertible codec)
    (h2 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec2.codec1 codec) b) :
    JoinNetwork2Sum.pendingFor (SumCodec2.codec1 codec)
      (EnumeratedNetwork.transmitMessages crypto addr b src time) =
      EnumeratedNetwork.transmitMessages crypto addr b src time ∧
    JoinNetwork2Sum.pendingFor (SumCodec2.codec2 codec)
      (EnumeratedNetwork.transmitMessages crypto addr b src time) = ∅ ∧
    NetworkAbstraction.signedFilter (SumCodec2.codec1 codec)
      (EnumeratedNetwork.sealMessages b src) = EnumeratedNetwork.sealMessages b src ∧
    NetworkAbstraction.signedFilter (SumCodec2.codec2 codec)
    (EnumeratedNetwork.sealMessages b src) = ∅ ∧
    (∀ evt, evt ∈ EnumeratedNetwork.transmitMessages crypto addr b src time →
        (codec.dec evt.msg).isSome) := by
  have hs := fun data => (projection_tag_separate codec data h1).1
  obtain ⟨a1, a3⟩ := buffer_keep crypto _ (SumCodec2.codec1 codec) b src time h2
    (fun d hd => (hs d hd).1)
  obtain ⟨a2, a4⟩ := buffer_drop crypto _ (SumCodec2.codec2 codec) b src time h2
    (fun d hd => (hs d hd).2)
  exact ⟨a1, a2, a3, a4,
    buffer_decodes crypto _ codec b src time h2
      (fun d hd => Or.inl (hs d hd).1)⟩

theorem buffer_projection2 {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    {M1 M2 : Type} [DecidableEq M1] [DecidableEq M2]
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (b : Buffer)
    (src : Nat) (time : Nat) (h1 : Codec.Invertible codec)
    (h2 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec2.codec2 codec) b) :
    JoinNetwork2Sum.pendingFor (SumCodec2.codec1 codec)
      (EnumeratedNetwork.transmitMessages crypto addr b src time) = ∅ ∧
    JoinNetwork2Sum.pendingFor (SumCodec2.codec2 codec)
      (EnumeratedNetwork.transmitMessages crypto addr b src time) =
      EnumeratedNetwork.transmitMessages crypto addr b src time ∧
    NetworkAbstraction.signedFilter (SumCodec2.codec1 codec)
    (EnumeratedNetwork.sealMessages b src) = ∅ ∧
    NetworkAbstraction.signedFilter (SumCodec2.codec2 codec)
      (EnumeratedNetwork.sealMessages b src) = EnumeratedNetwork.sealMessages b src ∧
    (∀ evt, evt ∈ EnumeratedNetwork.transmitMessages crypto addr b src time →
        (codec.dec evt.msg).isSome) := by
  have hs := fun data => (projection_tag_separate codec data h1).2
  obtain ⟨a1, a3⟩ := buffer_drop crypto _ (SumCodec2.codec1 codec) b src time h2
    (fun d hd => (hs d hd).1)
  obtain ⟨a2, a4⟩ := buffer_keep crypto _ (SumCodec2.codec2 codec) b src time h2
    (fun d hd => (hs d hd).2)
  exact ⟨a1, a2, a3, a4,
    buffer_decodes crypto _ codec b src time h2
      (fun d hd => Or.inr (hs d hd).2)⟩

theorem projection_encoding_valid {M1 M2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (buf : Buffer) :
    (NetworkAbstraction.TransmissionEncodingValidBuffer
      (SumCodec2.codec1 codec) buf →
      NetworkAbstraction.TransmissionEncodingValidBuffer codec buf) ∧
    (NetworkAbstraction.TransmissionEncodingValidBuffer
      (SumCodec2.codec2 codec) buf →
      NetworkAbstraction.TransmissionEncodingValidBuffer codec buf) := by
  refine ⟨?_, ?_⟩ <;> intro hv tx htx <;> obtain ⟨⟨x, hx⟩, hs⟩ := hv tx htx
  · exact ⟨⟨_, hx⟩, fun i hi => by obtain ⟨y, hy⟩ := hs i hi; exact ⟨_, hy⟩⟩
  · exact ⟨⟨_, hx⟩, fun i hi => by obtain ⟨y, hy⟩ := hs i hi; exact ⟨_, hy⟩⟩

theorem concatNodes2_getSome {AN1 AN2 : Type} (no1 : List (Option AN1))
    (no2 : List (Option AN2)) (h1 : no1.length = no2.length) (i : Nat)
    (v1 : AN1) (v2 : AN2)
    (e1 : no1[i]? = some (some v1)) (e2 : no2[i]? = some (some v2)) :
    (concatNodes2 no1 no2)[i]? = some (some ⟨v1, v2⟩) := by
  have hi : i < no1.length := by
    rcases Nat.lt_or_ge i no1.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at e1
  rw [List.getElem?_eq_some_iff] at e1 e2
  obtain ⟨_, e1⟩ := e1
  obtain ⟨_, e2⟩ := e2
  have hi2 : i < no2.length := by omega
  simp [concatNodes2, h1, Dafny.Seq.gen, hi2, e1, e2]

theorem concatNodes2_getNone {AN1 AN2 : Type} (no1 : List (Option AN1))
    (no2 : List (Option AN2)) (h1 : no1.length = no2.length) (i : Nat)
    (hi : i < no1.length) (e : no1[i]? = some none ∨ no2[i]? = some none) :
    (concatNodes2 no1 no2)[i]? = some none := by
  have hi2 : i < no2.length := by omega
  simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2,
    Option.some.injEq] at e
  simp only [concatNodes2, h1, dite_true, Dafny.Seq.gen,
    List.getElem?_ofFn, hi2, Fin.getElem_fin, Option.some.injEq, Fin.val_cast]
  rcases e with e | e <;> simp [e]

theorem nodes1_get {N1 N2 : Type}
    (nodes : List (Option (JoinProgram2Sum.X2 N1 N2))) (i : Nat) :
    (AbstractProtocol2Sum.nodes1 nodes)[i]? =
      nodes[i]?.map (Option.map (·.first)) := by
  by_cases hi : i < nodes.length
  · simp only [AbstractProtocol2Sum.nodes1, Dafny.Seq.gen,
      List.getElem?_ofFn, hi,
      dite_true, List.getElem?_eq_getElem hi, Option.map_some, Fin.getElem_fin]
    split <;> simp_all
  · simp [AbstractProtocol2Sum.nodes1, Dafny.Seq.gen, hi]

theorem nodes2_get {N1 N2 : Type}
    (nodes : List (Option (JoinProgram2Sum.X2 N1 N2))) (i : Nat) :
    (AbstractProtocol2Sum.nodes2 nodes)[i]? =
      nodes[i]?.map (Option.map (·.second)) := by
  by_cases hi : i < nodes.length
  · simp only [AbstractProtocol2Sum.nodes2, Dafny.Seq.gen,
      List.getElem?_ofFn, hi,
      dite_true, List.getElem?_eq_getElem hi, Option.map_some, Fin.getElem_fin]
    split <;> simp_all
  · simp [AbstractProtocol2Sum.nodes2, Dafny.Seq.gen, hi]

theorem invert_concatNodes2 {AN1 AN2 : Type} (no1 : List (Option AN1))
    (no2 : List (Option AN2)) (h1 : no1.length = no2.length)
    (h3 : no1.map Option.isSome = no2.map Option.isSome) :
    AbstractProtocol2Sum.nodes1 (concatNodes2 no1 no2) = no1 ∧
    AbstractProtocol2Sum.nodes2 (concatNodes2 no1 no2) = no2 := by
  have hl : (concatNodes2 no1 no2).length = no1.length := by
    simp [concatNodes2, h1]
  have key : ∀ i, (i < no1.length ∧
      ((no1[i]? = some none ∧ no2[i]? = some none ∧
        (concatNodes2 no1 no2)[i]? = some none) ∨
      (∃ v1 v2, no1[i]? = some (some v1) ∧ no2[i]? = some (some v2) ∧
        (concatNodes2 no1 no2)[i]? = some (some ⟨v1, v2⟩))))
      ∨
        (no1[i]? = none ∧ no2[i]? = none ∧
          (concatNodes2 no1 no2)[i]? = none) := by
    intro i
    by_cases hi : i < no1.length
    · left
      refine ⟨hi, ?_⟩
      have k1 := congrArg (·[i]?) h3
      simp only [List.getElem?_map] at k1
      obtain ⟨o1, eo1⟩ : ∃ o, no1[i]? = some o :=
          ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨o2, eo2⟩ : ∃ o, no2[i]? = some o :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [eo1, eo2] at k1
      rcases o1 with _ | v1
      · left
        rcases o2 with _ | v2 <;> simp at k1
        exact ⟨eo1, eo2, concatNodes2_getNone _ _ h1 i hi (Or.inl eo1)⟩
      · right
        rcases o2 with _ | v2 <;> simp at k1
        exact ⟨v1, v2, eo1, eo2, concatNodes2_getSome _ _ h1 i v1 v2 eo1 eo2⟩
    · right
      refine
        ⟨List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by omega)⟩
  refine ⟨?_, ?_⟩ <;> apply List.ext_getElem? <;> intro i <;>
    simp only [nodes1_get, nodes2_get] <;>
    rcases key
      i with ⟨_, ⟨a, b, d⟩ | ⟨v1, v2, a, b, d⟩⟩ | ⟨a, b, d⟩ <;> simp [a, b, d]

theorem invert_concatState2 {AS1 AS2 AN1 AN2 : Type}
    (s1 : ProofBuilder.AbstractState AS1 AN1)
    (s2 : ProofBuilder.AbstractState AS2 AN2)
    (h1 : s1.nodes.length = s2.nodes.length)
    (h2 : ProofBuilder.honestNodes s1.nodes = ProofBuilder.honestNodes s2.nodes)
    (h3 : s1.stable = s2.stable) (h4 : s1.delay = s2.delay)
    (h5 : s1.time = s2.time) :
    AbstractProtocol2Sum.state1 (concatState2 s1 s2) = s1 ∧
    AbstractProtocol2Sum.state2 (concatState2 s1 s2) = s2 := by
  obtain ⟨st1, nd1, ti1, ex1, no1⟩ := s1
  obtain ⟨st2, nd2, ti2, ex2, no2⟩ := s2
  simp only at h1 h2 h3 h4 h5
  subst h3 h4 h5
  rw [ProofBuilder.honestNodes_eq_map, ProofBuilder.honestNodes_eq_map] at h2
  obtain ⟨e1, e2⟩ := invert_concatNodes2 no1 no2 h1 h2
  simp only [AbstractProtocol2Sum.state1, AbstractProtocol2Sum.state2,
    concatState2, e1, e2, and_self]

theorem projNodes1_get {N1 N2 : Type} (nodes : List (Option (N1 × N2)))
    (i : Nat) : (JoinNetwork2Sum.projNodes1 nodes)[i]? =
      nodes[i]?.map (Option.map (·.1)) := by
  by_cases hi : i < nodes.length
  · simp only [JoinNetwork2Sum.projNodes1, Dafny.Seq.gen,
      List.getElem?_ofFn, hi, dite_true,
      List.getElem?_eq_getElem hi, Option.map_some, Fin.getElem_fin]
    split <;> simp_all
  · simp [JoinNetwork2Sum.projNodes1, Dafny.Seq.gen, hi]

theorem projNodes2_get {N1 N2 : Type} (nodes : List (Option (N1 × N2)))
    (i : Nat) : (JoinNetwork2Sum.projNodes2 nodes)[i]? =
      nodes[i]?.map (Option.map (·.2)) := by
  by_cases hi : i < nodes.length
  · simp only [JoinNetwork2Sum.projNodes2, Dafny.Seq.gen,
      List.getElem?_ofFn, hi, dite_true,
      List.getElem?_eq_getElem hi, Option.map_some, Fin.getElem_fin]
    split <;> simp_all
  · simp [JoinNetwork2Sum.projNodes2, Dafny.Seq.gen, hi]

theorem initNodes_project {PP1 PP2 N1 N2 : Type}
    (i1 : Runtime.Initializer PP1 N1) (i2 : Runtime.Initializer PP2 N2)
    (params : List (Option (PP1 × PP2))) : JoinNetwork2Sum.projNodes1
      (EnumeratedNetwork.initNodes (ProgramBuilderSum2.init2 i1 i2) params) =
      EnumeratedNetwork.initNodes i1 (params1 params) ∧ JoinNetwork2Sum.projNodes2
      (EnumeratedNetwork.initNodes (ProgramBuilderSum2.init2 i1 i2) params) =
      EnumeratedNetwork.initNodes i2 (params2 params) := by
  refine ⟨?_, ?_⟩ <;> apply List.ext_getElem? <;> intro i <;>
    simp only [projNodes1_get, projNodes2_get, initNodes_get, params1, params2,
      computeParams0_get, computeParams1_get] <;>
    rcases params[i]? with _ | _ | _ <;> simp [ProgramBuilderSum2.init2]

theorem projNodes1_bang {N1 N2 : Type} (nodes : List (Option (N1 × N2)))
    (i : Nat) (hi : i < nodes.length) :
    (JoinNetwork2Sum.projNodes1 nodes)[i]! = (nodes[i]!).map (·.1) := by
  have h' : i < (JoinNetwork2Sum.projNodes1 nodes).length := by
    rw [← JoinNetwork2Sum.projNodes1_spec]; exact hi
  have := projNodes1_get nodes i
  rw [List.getElem?_eq_getElem h', List.getElem?_eq_getElem hi] at this
  simp only [Option.map_some, Option.some.injEq] at this
  rw [getElem!_pos (JoinNetwork2Sum.projNodes1 nodes) i h',
      getElem!_pos nodes i hi, this]

theorem projNodes1_bang_get {N1 N2 : Type} (nodes : List (Option (N1 × N2)))
    (i : Nat) (hi : i < nodes.length) (h' : (nodes[i]!).isSome) :
    ∀ h, ((JoinNetwork2Sum.projNodes1 nodes)[i]!).get h =
      (nodes[i]!.get h').1 := by
  intro h
  simp only [projNodes1_bang nodes i hi, Option.get_map]

theorem projNodes2_bang {N1 N2 : Type} (nodes : List (Option (N1 × N2)))
    (i : Nat) (hi : i < nodes.length) :
    (JoinNetwork2Sum.projNodes2 nodes)[i]! = (nodes[i]!).map (·.2) := by
  have h' : i < (JoinNetwork2Sum.projNodes2 nodes).length := by
    rw [← JoinNetwork2Sum.projNodes2_spec]; exact hi
  have := projNodes2_get nodes i
  rw [List.getElem?_eq_getElem h', List.getElem?_eq_getElem hi] at this
  simp only [Option.map_some, Option.some.injEq] at this
  rw [getElem!_pos (JoinNetwork2Sum.projNodes2 nodes) i h',
      getElem!_pos nodes i hi, this]

theorem projNodes2_bang_get {N1 N2 : Type} (nodes : List (Option (N1 × N2)))
    (i : Nat) (hi : i < nodes.length) (h' : (nodes[i]!).isSome) :
    ∀ h, ((JoinNetwork2Sum.projNodes2 nodes)[i]!).get h =
      (nodes[i]!.get h').2 := by
  intro h
  simp only [projNodes2_bang nodes i hi, Option.get_map]

theorem nodes1_honest {N1 N2 : Type}
    (nodes : List (Option (JoinProgram2Sum.X2 N1 N2))) :
    ProofBuilder.honestNodes (AbstractProtocol2Sum.nodes1 nodes) =
      ProofBuilder.honestNodes nodes := by
  rw [ProofBuilder.honestNodes_eq_map, ProofBuilder.honestNodes_eq_map]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, nodes1_get]
  rcases nodes[i]? with _ | _ | _ <;> simp

theorem crossInvar_invert {N1 N2 M1 M2 AS1 AS2 AN1 AN2 Q1 Q2 NN : Type}
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (cst : EnumeratedNetwork.State (N1 × N2)) (s1 : ProofBuilder.AbstractState AS1 AN1)
    (s2 : ProofBuilder.AbstractState AS2 AN2)
    (tk1 : ProofBuilder.AbstractState AS1 AN1 → Prop)
    (tk2 : ProofBuilder.AbstractState AS2 AN2 → Prop)
    (qy1 : ProofBuilder.AbstractState AS1 AN1 → NodeID → Event → Q1 → Prop)
    (qy2 : ProofBuilder.AbstractState AS2 AN2 → NodeID → Event → Q2 → Prop)
    (if1 : ProofBuilder.Interface N1 M1 Q1)
    (if2 : ProofBuilder.Interface N2 M2 Q2)
    (h6 : ProofBuilder.CrossInvar crypto tk1 qy1 if1 (SumCodec2.codec1 codec)
      (JoinNetwork2Sum.projState1 codec cst) s1)
    (h7 : ProofBuilder.CrossInvar crypto tk2 qy2 if2 (SumCodec2.codec2 codec)
      (JoinNetwork2Sum.projState2 codec cst) s2) :
    AbstractProtocol2Sum.state1 (concatState2 s1 s2) = s1 ∧
    AbstractProtocol2Sum.state2 (concatState2 s1 s2) = s2 ∧
    (concatState2 s1 s2).nodes.length = cst.nodes.length ∧
    ProofBuilder.honestNodes (concatState2 s1 s2).nodes =
      ProofBuilder.honestNodes cst.nodes ∧
    (concatState2 s1 s2).stable = cst.sched.stable ∧
    (concatState2 s1 s2).delay = cst.sched.delay ∧
    (concatState2 s1 s2).time = cst.sched.time := by
  obtain ⟨ph1, ph2, ah1, ah2⟩ := JoinNetwork2Sum.proj_nodes_honest cst.nodes
  obtain ⟨l1, hn1, st1, de1, ti1, -, -⟩ := h6
  obtain ⟨l2, hn2, st2, de2, ti2, -, -⟩ := h7
  simp only [JoinNetwork2Sum.projState1, JoinNetwork2Sum.projState2,
    JoinNetwork2Sum.scheduleFor, ← JoinNetwork2Sum.projNodes1_spec,
    ← JoinNetwork2Sum.projNodes2_spec, ah1,
      ah2] at l1 l2 hn1 hn2 st1 st2 de1 de2 ti1 ti2
  obtain ⟨e1, e2⟩ := invert_concatState2 s1 s2 (l1.symm.trans l2)
    (hn1.symm.trans hn2) (st1.symm.trans st2) (de1.symm.trans de2)
      (ti1.symm.trans ti2)
  refine ⟨e1, e2, ?_, ?_, st1.symm, de1.symm, ti1.symm⟩
  · simp [concatState2, concatNodes2, ← l1, ← l2]
  · have := congrArg (fun s => ProofBuilder.honestNodes s.nodes) e1
    simp only [AbstractProtocol2Sum.state1, nodes1_honest] at this
    rw [hn1, this]

theorem crossInvar2 {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (cst : EnumeratedNetwork.State (N1 × N2))
    (s1 : ProofBuilder.AbstractState S1.ExtraState S1.Node)
    (s2 : ProofBuilder.AbstractState S2.ExtraState S2.Node)
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params)
      (h5 : ProofBuilder.CrossInvar crypto t1.spec.vx.Tickp
      (t1.spec.vx.Qyp crypto (SumCodec2.codec1 codec) (t1.priv crypto))
        t1.prog.iface (SumCodec2.codec1 codec)
      (JoinNetwork2Sum.projState1 codec cst) s1)
    (h6 : ProofBuilder.CrossInvar crypto t2.spec.vx.Tickp
      (t2.spec.vx.Qyp crypto (SumCodec2.codec2 codec) (t2.priv crypto))
        t2.prog.iface (SumCodec2.codec2 codec)
      (JoinNetwork2Sum.projState2 codec cst) s2) :
    let tt := treeFrom2 t1 t2
    let vx := tt.spec.vx
    ProofBuilder.CrossInvar crypto vx.Tickp
      (vx.Qyp crypto codec (tt.priv crypto)) tt.prog.iface codec cst
      (concatState2 s1 s2) := by
  obtain ⟨i1, i2, p1, p2, o1, o2⟩ :=
    component_okFor t1 t2 crypto codec params h1 h2 h3 h4
  obtain ⟨⟨sy1, tr1⟩, qe1, qv1, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨⟨sy2, tr2⟩, qe2, qv2, -⟩ := o2 ⟨p2, i2⟩
  obtain ⟨ph1, ph2, ah1, ah2⟩ := JoinNetwork2Sum.proj_nodes_honest cst.nodes
  obtain ⟨l1, hn1, st1, de1, ti1, tk1, if1⟩ := h5
  obtain ⟨l2, hn2, st2, de2, ti2, tk2, if2⟩ := h6
  simp only [JoinNetwork2Sum.projState1, JoinNetwork2Sum.projState2,
    JoinNetwork2Sum.scheduleFor, ← JoinNetwork2Sum.projNodes1_spec,
    ← JoinNetwork2Sum.projNodes2_spec, ah1,
      ah2] at l1 l2 hn1 hn2 st1 st2 de1 de2 ti1 ti2
  obtain ⟨e1, e2⟩ := invert_concatState2 s1 s2 (l1.symm.trans l2)
    (hn1.symm.trans hn2) (st1.symm.trans st2) (de1.symm.trans de2)
      (ti1.symm.trans ti2)
  have hl : (concatNodes2 s1.nodes s2.nodes).length = cst.nodes.length := by
    simp [concatNodes2, ← l1, ← l2]
  intro tt vx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hl.symm
  · have := congrArg (fun s => ProofBuilder.honestNodes s.nodes) e1
    simp only [AbstractProtocol2Sum.state1, nodes1_honest] at this
    rw [hn1, ← this]
  · exact st1
  · exact de1
  · exact ti1
  · intro htk
    have k1 := tk1 (by
      have := JoinNetwork2Sum.tickOk_project (SumCodec2.codec1 codec)
          cst.sched _ htk
      simpa [JoinNetwork2Sum.projState1, ← JoinNetwork2Sum.projNodes1_spec]
          using this)
    have k2 := tk2 (by
      have := JoinNetwork2Sum.tickOk_project (SumCodec2.codec2 codec)
          cst.sched _ htk
      simpa [JoinNetwork2Sum.projState2, ← JoinNetwork2Sum.projNodes2_spec]
          using this)
    show AbstractProtocol2Sum.And _ _ _
    simp only [AbstractProtocol2Sum.And, e1, e2]
    exact ⟨k1, k2⟩
  · intro id evt hid
    simp only [tt, vx, treeFrom2, ProgramBuilderSum2.fold2,
      ProgramBuilderSum2.interface2, AbstractProtocol2Sum.spec,
      AbstractProtocol2Sum.QueryOk, treeFrom2Priv, e1, e2,
      EnumeratedNetwork.procedures]
    have hid1 : id < (JoinNetwork2Sum.projNodes1 cst.nodes).length ∧
        ((JoinNetwork2Sum.projNodes1 cst.nodes)[id]!).isSome := by
      rw [← JoinNetwork2Sum.projNodes1_spec, projNodes1_bang _ _ hid.1,
          Option.isSome_map]
      exact hid
    have hid2 : id < (JoinNetwork2Sum.projNodes2 cst.nodes).length ∧
        ((JoinNetwork2Sum.projNodes2 cst.nodes)[id]!).isSome := by
      rw [← JoinNetwork2Sum.projNodes2_spec, projNodes2_bang _ _ hid.1,
          Option.isSome_map]
      exact hid
    have a1 := if1 id evt hid1
    have a2 := if2 id evt hid2
    simp only [JoinNetwork2Sum.projState1, JoinNetwork2Sum.projState2,
      JoinNetwork2Sum.scheduleFor, ph1, ph2,
      projNodes1_bang_get cst.nodes id hid.1 hid.2,
        projNodes2_bang_get cst.nodes id hid.1 hid.2,
      EnumeratedNetwork.procedures] at a1 a2
    have q1 :=
      qe1 (cst.nodes[id]!.get hid.2).1 evt (EnumeratedNetwork.honestNodes cst.nodes)
      cst.sched.signed
        (if id ∈ cst.sched.donet then cst.sched.donet.get! id else 0)
    have q2 :=
      qe2 (cst.nodes[id]!.get hid.2).2 evt (EnumeratedNetwork.honestNodes cst.nodes)
      cst.sched.signed
        (if id ∈ cst.sched.donet then cst.sched.donet.get! id else 0)
    simp only [ProofBuilder.QueryEquivalenceAt, EnumeratedNetwork.procedures] at q1 q2
    exact ⟨(qv1 _ _ _ _ _ q1).2 a1, (qv2 _ _ _ _ _ q2).2 a2⟩

theorem composition2_refines_wellFounded
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    Order.WellFounded ((treeFrom2 t1 t2).ref crypto addr params codec).Less := by
  obtain ⟨i1, i2, p1, p2, o1, o2⟩ :=
    component_okFor t1 t2 crypto codec params h1 h2 h3 h4
  obtain ⟨-, -, -, ⟨w1, -, -, -⟩, -, -, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨-, -, -, ⟨w2, -, -, -⟩, -, -, -⟩ := o2 ⟨p2, i2⟩
  exact PairOrder.f_spec _ _
    ⟨Orders.nat_spec, JoinNetwork2Implementation.less_wellFounded _ _ w1 w2⟩

theorem composition2_refinesInit {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (cst : EnumeratedNetwork.State (N1 × N2))
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    let tt := treeFrom2 t1 t2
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
  obtain ⟨i1, i2, p1, p2, o1, o2⟩ :=
    component_okFor t1 t2 crypto codec params h1 h2 h3 h4
  obtain ⟨-, -, -, ⟨-, ri1, -, -⟩, ioi1, -, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨-, -, -, ⟨-, ri2, -, -⟩, ioi2, -, -⟩ := o2 ⟨p2, i2⟩
  intro tt vx tspec eprog eref hinit
  obtain ⟨⟨hti, hsg, hpe, hdo⟩, hnodes⟩ := hinit
  have hsg' : cst.sched.signed = ∅ := Finset.card_eq_zero.1 hsg
  have hpe' : cst.sched.pendingm = ∅ := Finset.card_eq_zero.1 hpe
  obtain ⟨n1, n2⟩ := initNodes_project t1.prog.init t2.prog.init params
  have hI1 : EnumeratedNetwork.Init t1.prog.init (params1 params)
      (JoinNetwork2Sum.projState1 codec cst) := by
    refine ⟨⟨hti, ?_, ?_, hdo⟩, ?_⟩
    · simp [JoinNetwork2Sum.projState1, JoinNetwork2Sum.scheduleFor, hsg',
        NetworkAbstraction.signedFilter]
    · simp [JoinNetwork2Sum.projState1, JoinNetwork2Sum.scheduleFor, hpe',
        JoinNetwork2Sum.pendingFor]
    · simp only [JoinNetwork2Sum.projState1]
      rw [← n1, hnodes]
      rfl
  have hI2 : EnumeratedNetwork.Init t2.prog.init (params2 params)
      (JoinNetwork2Sum.projState2 codec cst) := by
    refine ⟨⟨hti, ?_, ?_, hdo⟩, ?_⟩
    · simp [JoinNetwork2Sum.projState2, JoinNetwork2Sum.scheduleFor, hsg',
        NetworkAbstraction.signedFilter]
    · simp [JoinNetwork2Sum.projState2, JoinNetwork2Sum.scheduleFor, hpe',
        JoinNetwork2Sum.pendingFor]
    · simp only [JoinNetwork2Sum.projState2]
      rw [← n2, hnodes]
      rfl
  obtain ⟨v1, a1⟩ := ri1 _ hI1
  obtain ⟨v2, a2⟩ := ri2 _ hI2
  have x1 := ioi1 _ ⟨hI1, hI1.1⟩
  have x2 := ioi2 _ ⟨hI2, hI2.1⟩
  obtain ⟨e1, e2, -, hh, -, -, et⟩ :=
      crossInvar_invert crypto codec cst _ _ _ _ _ _ _ _ x1 x2
  refine ⟨⟨v1, v2, x1, x2, ?_⟩, ?_⟩
  · intro evt he
    rw [hpe'] at he
    simp at he
  · refine ⟨et.trans hti, ?_, ?_⟩
    ·
      simp only [eref, tt, treeFrom2, treeFrom2Refinement,
          NetworkAbstraction.innerRefinement]
      rw [hh, hnodes]
      exact ProofBuilder.honestNodes_initNodes _ _
    refine ⟨fun _ _ _ => rfl, ?_⟩
    show AbstractProtocol2Sum.And _ _ _
    simp only [AbstractProtocol2Sum.And]
    simp only [eref, tt, treeFrom2, treeFrom2Refinement,
        NetworkAbstraction.innerRefinement]
    rw [e1, e2]
    exact ⟨a1.2.2, a2.2.2⟩

theorem event_agree {M1 M2 C1 C2 NN : Type} (crypto : Cryptosystem NN)
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 C1 C2) NN)
    (h : match ctr with | .local_ .. => True | _ => False) :
    ProgramBuilderSum2.eventFor codec.dec 1
      (EnumeratedNetwork.transitionEvent crypto ctr) = EnumeratedNetwork.transitionEvent crypto
        (AbstractProtocol2Sum.lockstep1 codec ctr) ∧
    ProgramBuilderSum2.eventFor codec.dec 2
      (EnumeratedNetwork.transitionEvent crypto ctr) = EnumeratedNetwork.transitionEvent crypto
        (AbstractProtocol2Sum.lockstep2 codec ctr) := by
  rcases ctr with g | ⟨dest, ctx, l⟩
  · exact absurd h id
  rcases l with _ | time | ⟨created, src, msg, presigs⟩
  · simp [ProgramBuilderSum2.eventFor, EnumeratedNetwork.transitionEvent,
      AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2]
  · simp [ProgramBuilderSum2.eventFor, EnumeratedNetwork.transitionEvent,
      AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2]
  · simp only [ProgramBuilderSum2.eventFor, EnumeratedNetwork.transitionEvent,
      AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2]
    rcases hd : codec.dec msg with _ | (v | v) <;>
      simp [ProgramBuilderSum2.tagOf]

theorem transitionOk_agree {N1 N2 M1 M2 C1 C2 NN : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (cst : EnumeratedNetwork.State (N1 × N2))
    (ctr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 C1 C2) NN)
    (h : match ctr with | .local_ .. => True | _ => False) :
    (EnumeratedNetwork.TransitionOk cst ctr ↔
      EnumeratedNetwork.TransitionOk (JoinNetwork2Sum.projState1 codec cst)
        (AbstractProtocol2Sum.lockstep1 codec ctr)) ∧
    (EnumeratedNetwork.TransitionOk cst ctr ↔
      EnumeratedNetwork.TransitionOk (JoinNetwork2Sum.projState2 codec cst)
        (AbstractProtocol2Sum.lockstep2 codec ctr)) ∧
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
  refine ⟨?_, ?_, ?_⟩
  · have := k (((JoinNetwork2Sum.projNodes1 cst.nodes)[dest]!).isSome = true)
      (fun hd => by rw [projNodes1_bang _ _ hd, Option.isSome_map])
    rcases l with _ | time | ⟨created, src, msg, presigs⟩ <;>
      simp only [EnumeratedNetwork.TransitionOk, AbstractProtocol2Sum.lockstep1,
        JoinNetwork2Sum.projState1, JoinNetwork2Sum.scheduleFor,
        ← JoinNetwork2Sum.projNodes1_spec] at this ⊢
    · exact this
    · exact this
    · rcases hd : codec.dec msg with _ | (v | v) <;> exact this
  · have := k (((JoinNetwork2Sum.projNodes2 cst.nodes)[dest]!).isSome = true)
      (fun hd => by rw [projNodes2_bang _ _ hd, Option.isSome_map])
    rcases l with _ | time | ⟨created, src, msg, presigs⟩ <;>
      simp only [EnumeratedNetwork.TransitionOk, AbstractProtocol2Sum.lockstep2,
        JoinNetwork2Sum.projState2, JoinNetwork2Sum.scheduleFor,
        ← JoinNetwork2Sum.projNodes2_spec] at this ⊢
    · exact this
    · exact this
    · rcases hd : codec.dec msg with _ | (v | v) <;> exact this
  · intro hok
    exact hok.2.1

theorem mem_pendingFor {M : Type} (c : Codec.Bytes M)
    (p : Finset EnumeratedNetwork.MessageEvent) (e : EnumeratedNetwork.MessageEvent) :
    e ∈ JoinNetwork2Sum.pendingFor c p ↔ e ∈ p ∧ (c.dec e.msg).isSome := by
  simp only [JoinNetwork2Sum.pendingFor, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e', ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨e, ⟨h1, h2⟩, rfl⟩

theorem pendingFor_remove_absent {M : Type} (c : Codec.Bytes M)
    (p : Finset EnumeratedNetwork.MessageEvent)
    (e : EnumeratedNetwork.MessageEvent) (h : (c.dec e.msg) = none) :
    JoinNetwork2Sum.pendingFor c p \ {e} = JoinNetwork2Sum.pendingFor c p := by
  rw [Finset.sdiff_singleton_eq_erase]
  apply Finset.erase_eq_of_notMem
  rw [mem_pendingFor]
  simp [h]

set_option linter.unusedSimpArgs false in
theorem schedHandle_project {N1 N2 M1 M2 C1 C2 NN : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (cst : EnumeratedNetwork.State (N1 × N2))
    (ctr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 C1 C2) NN)
    (h : match ctr with | .local_ .. => True | _ => False) :
    JoinNetwork2Sum.scheduleFor (SumCodec2.codec1 codec)
      (EnumeratedNetwork.schedHandle cst.sched ctr) = EnumeratedNetwork.schedHandle
        (JoinNetwork2Sum.scheduleFor (SumCodec2.codec1 codec) cst.sched)
        (AbstractProtocol2Sum.lockstep1 codec ctr) ∧
    JoinNetwork2Sum.scheduleFor (SumCodec2.codec2 codec)
      (EnumeratedNetwork.schedHandle cst.sched ctr) = EnumeratedNetwork.schedHandle
        (JoinNetwork2Sum.scheduleFor (SumCodec2.codec2 codec) cst.sched)
        (AbstractProtocol2Sum.lockstep2 codec ctr) := by
  rcases ctr with g | ⟨dest, ctx, l⟩
  · exact absurd h id
  rcases l with _ | time | ⟨created, src, msg, presigs⟩
  · simp [EnumeratedNetwork.schedHandle, AbstractProtocol2Sum.lockstep1,
      AbstractProtocol2Sum.lockstep2]
  · refine ⟨?_, ?_⟩ <;>
    simp only [EnumeratedNetwork.schedHandle, AbstractProtocol2Sum.lockstep1,
      AbstractProtocol2Sum.lockstep2, JoinNetwork2Sum.scheduleFor] <;>
    split_ifs <;> simp_all
  · refine ⟨?_, ?_⟩ <;>
    simp only [EnumeratedNetwork.schedHandle, AbstractProtocol2Sum.lockstep1,
      AbstractProtocol2Sum.lockstep2, JoinNetwork2Sum.scheduleFor,
      JoinNetwork2Sum.pendingFor_remove] <;>
    rcases hd : codec.dec msg with _ | (v | v) <;>
    simp only [ite_true, ite_false, Bool.false_eq_true] <;>
    rw [pendingFor_remove_absent] <;>
    simp [SumCodec2.codec1, SumCodec2.codec2, SumCodec2.decode1,
      SumCodec2.decode2, hd]

theorem schedTransmit_project {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    {M1 M2 : Type} [DecidableEq M1] [DecidableEq M2]
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (sched : EnumeratedNetwork.Schedule)
    (b1 : Buffer) (b2 : Buffer) (src : Nat) (h1 : Codec.Invertible codec)
    (h2 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec2.codec1 codec) b1)
    (h3 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec2.codec2 codec) b2) :
    JoinNetwork2Sum.scheduleFor (SumCodec2.codec1 codec)
        (EnumeratedNetwork.schedTransmit crypto addr sched (b1 ∪ b2) src) = EnumeratedNetwork.schedTransmit crypto
        addr (JoinNetwork2Sum.scheduleFor (SumCodec2.codec1 codec) sched)
        b1 src ∧ JoinNetwork2Sum.scheduleFor (SumCodec2.codec2 codec)
        (EnumeratedNetwork.schedTransmit crypto addr sched (b1 ∪ b2) src) = EnumeratedNetwork.schedTransmit crypto
        addr (JoinNetwork2Sum.scheduleFor (SumCodec2.codec2 codec) sched)
        b2 src := by
  obtain ⟨a11, a12, a13, a14, -⟩ :=
      buffer_projection1 crypto (addr := addr) codec b1 src sched.time h1 h2
  obtain ⟨a21, a22, a23, a24, -⟩ :=
      buffer_projection2 crypto (addr := addr) codec b2 src sched.time h1 h3
  refine ⟨?_, ?_⟩ <;>
  simp only [EnumeratedNetwork.schedTransmit, sealMessages_union,
    transmitMessages_union] <;>
  split <;>
  simp only [JoinNetwork2Sum.scheduleFor, signedFilter_union,
    JoinNetwork2Sum.pendingFor_union, Finset.union_empty, Finset.empty_union,
      Bool.false_eq_true,
    ↓reduceIte, *]

theorem step_commute_global {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} (t1 : ProofBuilder.Tree N1 NN O1 S1)
    (t2 : ProofBuilder.Tree N2 NN O2 S2) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (cst : EnumeratedNetwork.State (N1 × N2))
    (ctr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN)
    (h1 : EnumeratedNetwork.Handler N1 S1.Context NN)
    (h2 : EnumeratedNetwork.Handler N2 S2.Context NN)
    (H : EnumeratedNetwork.Handler (N1 × N2) (JoinProgram2Sum.X2 S1.Context S2.Context)
        NN) (hg : match ctr with | .global _ => True | _ => False)
    (hok : EnumeratedNetwork.TransitionOk cst ctr) :
    EnumeratedNetwork.TransitionOk (JoinNetwork2Sum.projState1 codec cst)
      (AbstractProtocol2Sum.lockstep1 codec ctr) ∧
    EnumeratedNetwork.TransitionOk (JoinNetwork2Sum.projState2 codec cst)
      (AbstractProtocol2Sum.lockstep2 codec ctr) ∧
    JoinNetwork2Sum.projState1 codec (EnumeratedNetwork.nextState crypto addr H cst ctr) =
      EnumeratedNetwork.nextState crypto addr h1 (JoinNetwork2Sum.projState1 codec cst)
        (AbstractProtocol2Sum.lockstep1 codec ctr) ∧
    JoinNetwork2Sum.projState2 codec (EnumeratedNetwork.nextState crypto addr H cst ctr) =
      EnumeratedNetwork.nextState crypto addr h2 (JoinNetwork2Sum.projState2 codec cst)
        (AbstractProtocol2Sum.lockstep2 codec ctr) ∧
    (EnumeratedNetwork.nextState crypto addr H cst ctr).sched.pendingm =
      cst.sched.pendingm := by
  rcases ctr with g | ⟨dest, ctx, l⟩
  swap
  · exact absurd hg id
  have ok1 : EnumeratedNetwork.TransitionOk (JoinNetwork2Sum.projState1 codec cst)
      (AbstractProtocol2Sum.lockstep1 codec
        (.global g : EnumeratedNetwork.Transition
            (JoinProgram2Sum.X2 S1.Context S2.Context) NN)) := by
    intro ht
    have := JoinNetwork2Sum.tickOk_project (SumCodec2.codec1 codec)
        cst.sched _ (hok ht)
    simpa [JoinNetwork2Sum.projState1, ← JoinNetwork2Sum.projNodes1_spec]
        using this
  have ok2 : EnumeratedNetwork.TransitionOk (JoinNetwork2Sum.projState2 codec cst)
      (AbstractProtocol2Sum.lockstep2 codec
        (.global g : EnumeratedNetwork.Transition
            (JoinProgram2Sum.X2 S1.Context S2.Context) NN)) := by
    intro ht
    have := JoinNetwork2Sum.tickOk_project (SumCodec2.codec2 codec)
        cst.sched _ (hok ht)
    simpa [JoinNetwork2Sum.projState2, ← JoinNetwork2Sum.projNodes2_spec]
        using this
  refine ⟨ok1, ok2, ?_⟩
  simp only [EnumeratedNetwork.nextState, hok, ok1, ok2]
  rcases g <;>
    simp [AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2,
    JoinNetwork2Sum.projState1, JoinNetwork2Sum.projState2,
      JoinNetwork2Sum.scheduleFor]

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

theorem lockstep_local {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (dest : Nat)
    (ctx : JoinProgram2Sum.X2 C1 C2) (l : EnumeratedNetwork.LocalTransition NN) :
    (∃ l1, AbstractProtocol2Sum.lockstep1 codec (.local_ dest ctx l) =
      .local_ dest ctx.first l1) ∧
    (∃ l2, AbstractProtocol2Sum.lockstep2 codec (.local_ dest ctx l) =
      .local_ dest ctx.second l2) := by
  refine ⟨?_, ?_⟩ <;>
  rcases l with _ | time | ⟨created, src, msg, presigs⟩ <;>
  simp only [AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2] <;>
  first
  | exact ⟨_, rfl⟩
  | (split <;> exact ⟨_, rfl⟩)

theorem step_commute_local {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (cst : EnumeratedNetwork.State (N1 × N2))
    (ctr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN)
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params)
    (h5 : match ctr with | .local_ .. => True | _ => False)
    (h6 : ∀ evt, evt ∈ cst.sched.pendingm → (codec.dec evt.msg).isSome) :
    (let tt := treeFrom2 t1 t2
     let H := tt.prog.handle codec
     let cst'' := EnumeratedNetwork.nextState crypto addr H cst ctr
     ∀ evt, evt ∈ cst''.sched.pendingm → (codec.dec evt.msg).isSome) ∧
    (let tt := treeFrom2 t1 t2
     let H := tt.prog.handle codec
     let h1 := t1.prog.handle (SumCodec2.codec1 codec)
     let h2 := t2.prog.handle (SumCodec2.codec2 codec)
     let cst' := EnumeratedNetwork.nextState crypto addr H cst ctr
     JoinNetwork2Sum.projState1 codec cst' =
       EnumeratedNetwork.nextState crypto addr h1 (JoinNetwork2Sum.projState1 codec cst)
         (AbstractProtocol2Sum.lockstep1 codec ctr) ∧
     JoinNetwork2Sum.projState2 codec cst' =
       EnumeratedNetwork.nextState crypto addr h2 (JoinNetwork2Sum.projState2 codec cst)
         (AbstractProtocol2Sum.lockstep2 codec ctr)) := by
  obtain ⟨i1, i2, p1, p2, o1, o2⟩ :=
    component_okFor t1 t2 crypto codec params h1 h2 h3 h4
  obtain ⟨-, -, -, -, -, -, v1⟩ := o1 ⟨p1, i1⟩
  obtain ⟨-, -, -, -, -, -, v2⟩ := o2 ⟨p2, i2⟩
  rcases ctr with g | ⟨dest, ctx, l⟩
  · exact absurd h5 id
  obtain ⟨tok1, tok2, -⟩ :=
      transitionOk_agree codec cst (.local_ dest ctx l) trivial
  obtain ⟨sh1, sh2⟩ :=
      schedHandle_project codec cst (.local_ dest ctx l) trivial
  obtain ⟨ev1, ev2⟩ := event_agree crypto codec (.local_ dest ctx l) trivial
  obtain ⟨⟨l1, hl1⟩, ⟨l2, hl2⟩⟩ := lockstep_local codec dest ctx l
  rw [hl1] at tok1 sh1 ev1 ⊢
  rw [hl2] at tok2 sh2 ev2 ⊢
  by_cases hok : EnumeratedNetwork.TransitionOk cst (.local_ dest ctx l)
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hok.2.1
    have hd : dest < cst.nodes.length := hok.1
    have hn1 :
        (JoinNetwork2Sum.projState1 codec cst).nodes[dest]! = some n.1 := by
      simp only [JoinNetwork2Sum.projState1, projNodes1_bang _ _ hd, hn,
          Option.map_some]
    have hn2 :
        (JoinNetwork2Sum.projState2 codec cst).nodes[dest]! = some n.2 := by
      simp only [JoinNetwork2Sum.projState2, projNodes2_bang _ _ hd, hn,
          Option.map_some]
    obtain ⟨ph1, ph2, -, -⟩ := JoinNetwork2Sum.proj_nodes_honest cst.nodes
    simp only
    rw [JoinNetwork2Implementation.nextState_local_ok crypto _ _ cst dest
      ctx l hok n hn,
      JoinNetwork2Implementation.nextState_local_ok crypto _ _ _ dest ctx.first l1
        (tok1.1 hok) _ hn1,
      JoinNetwork2Implementation.nextState_local_ok crypto _ _ _ dest ctx.second
        l2 (tok2.1 hok) _ hn2]
    have sg1 : (JoinNetwork2Sum.scheduleFor (SumCodec2.codec1 codec)
        cst.sched).signed =
        NetworkAbstraction.signedFilter (SumCodec2.codec1 codec)
          cst.sched.signed := rfl
    have sg2 : (JoinNetwork2Sum.scheduleFor (SumCodec2.codec2 codec)
        cst.sched).signed =
        NetworkAbstraction.signedFilter (SumCodec2.codec2 codec)
          cst.sched.signed := rfl
    have dn1 :
        (JoinNetwork2Sum.scheduleFor (SumCodec2.codec1 codec) cst.sched).donet =
        cst.sched.donet := rfl
    have dn2 :
        (JoinNetwork2Sum.scheduleFor (SumCodec2.codec2 codec) cst.sched).donet =
        cst.sched.donet := rfl
    simp only [JoinNetwork2Implementation.localInput,
      JoinNetwork2Sum.projState1,
      JoinNetwork2Sum.projState2, ph1, ph2, sg1, sg2, dn1, dn2, ← ev1,
        ← ev2, treeFrom2,
      ProgramBuilderSum2.fold2, ProgramBuilderSum2.handle2]
    generalize
        (if dest ∈ cst.sched.donet then cst.sched.donet.get! dest else 0) = T
    generalize EnumeratedNetwork.transitionEvent crypto
        (EnumeratedNetwork.Transition.local_ dest ctx l) = E
    obtain ⟨-, b1, c1, -⟩ :=
      handle_canonical (t1.prog.handle (SumCodec2.codec1 codec)) crypto
      _ _ n.1 ctx.first ctx.first (ProgramBuilderSum2.eventFor codec.dec 1 E)
      (EnumeratedNetwork.honestNodes cst.nodes) cst.sched.signed _ T ∅ v1
      (signedFilter_idem _ _)
    obtain ⟨a2, -, -, -⟩ :=
      handle_canonical (t2.prog.handle (SumCodec2.codec2 codec)) crypto
      _ _ n.2 ctx.second ctx.second (ProgramBuilderSum2.eventFor codec.dec 2 E)
      (EnumeratedNetwork.honestNodes cst.nodes) cst.sched.signed cst.sched.signed T
      (t1.prog.handle (SumCodec2.codec1 codec) n.1
        { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes cst.nodes)
            cst.sched.signed T,
          env := ∅, ctx := ctx.first, evt :=
            ProgramBuilderSum2.eventFor codec.dec 1 E }).2
      v2 rfl
    obtain ⟨-, b2, c2, -⟩ :=
      handle_canonical (t2.prog.handle (SumCodec2.codec2 codec)) crypto
      _ _ n.2 ctx.second ctx.second (ProgramBuilderSum2.eventFor codec.dec 2 E)
      (EnumeratedNetwork.honestNodes cst.nodes) cst.sched.signed _ T ∅ v2
      (signedFilter_idem _ _)
    rw [b1, b2, a2]
    simp only [Finset.empty_union]
    generalize (t1.prog.handle (SumCodec2.codec1 codec) n.1
      { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes cst.nodes)
          cst.sched.signed T,
        env := ∅, ctx := ctx.first, evt :=
          ProgramBuilderSum2.eventFor codec.dec 1 E }) = X1
      at c1 ⊢
    generalize (t2.prog.handle (SumCodec2.codec2 codec) n.2
      { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes cst.nodes)
          cst.sched.signed T,
        env := ∅, ctx := ctx.second, evt :=
          ProgramBuilderSum2.eventFor codec.dec 2 E }) = X2
      at c2 ⊢
    obtain ⟨u1, u2⟩ :=
        JoinNetwork2Sum.proj_nodes_update cst.nodes dest (X1.1, X2.1) hd
    obtain ⟨s1, s2⟩ := schedTransmit_project crypto codec
      (EnumeratedNetwork.schedHandle cst.sched (EnumeratedNetwork.Transition.local_ dest ctx l))
        X1.2 X2.2 dest h3
      c1 c2
    refine ⟨?_, ?_, ?_⟩
    · intro evt he
      simp only [EnumeratedNetwork.schedTransmit] at he
      split at he
      · rcases Finset.mem_union.1 he with he | he
        · exact h6 evt (schedHandle_pending_subset _ _ he)
        rw [transmitMessages_union] at he
        rcases Finset.mem_union.1 he with he | he
        · exact (buffer_projection1 crypto (addr := addr) codec X1.2 dest _ h3 c1).2.2.2.2 evt he
        · exact (buffer_projection2 crypto (addr := addr) codec X2.2 dest _ h3 c2).2.2.2.2 evt he
      · exact h6 evt (schedHandle_pending_subset _ _ he)
    · rw [u1, s1, sh1]
    · rw [u2, s2, sh2]
  · have n1 := fun h => hok (tok1.2 h)
    have n2 := fun h => hok (tok2.2 h)
    simp only
    rw [nextState_not_ok_local _ _ _ _ trivial hok, nextState_not_ok_local _ _
      _ _ trivial n1, nextState_not_ok_local _ _ _ _ trivial n2]
    refine ⟨fun evt he => h6 evt (schedHandle_pending_subset _ _ he), ?_, ?_⟩
    · simp only [JoinNetwork2Sum.projState1, sh1]
    · simp only [JoinNetwork2Sum.projState2, sh2]

theorem concatNodes2_get? {AN1 AN2 : Type} (no1 : List (Option AN1))
    (no2 : List (Option AN2)) (h1 : no1.length = no2.length) (i : Nat) :
    (concatNodes2 no1 no2)[i]? =
      (no1[i]?).bind (fun o1 => (no2[i]?).map (fun o2 =>
      match o1, o2 with
      | some v1, some v2 => some (⟨v1, v2⟩ : JoinProgram2Sum.X2 AN1 AN2)
      | _, _ => none)) := by
  by_cases hi : i < no1.length
  · have hi2 : i < no2.length := by omega
    simp only [concatNodes2, h1, dite_true, Dafny.Seq.gen,
      List.getElem?_ofFn, hi2,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2,
        Option.bind_some,
      Option.map_some, Fin.getElem_fin, Fin.val_cast]
  · have hi2 : ¬ i < no2.length := by omega
    simp [concatNodes2, h1, Dafny.Seq.gen, hi2]

theorem transition_local {M1 M2 C1 C2 NN AS1 AS2 AN1 AN2 AT1 AT2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctx0 : JoinProgram2Sum.X2 C1 C2)
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 AS1 AS2)
        (JoinProgram2Sum.X2 AN1 AN2))
    (dest : Nat) (c : JoinProgram2Sum.X2 C1 C2) (l : EnumeratedNetwork.LocalTransition NN)
    (a : JoinProgram2Sum.X2 AT1 AT2) :
    (∃ c' l', (AbstractProtocol2Sum.transition1 codec ctx0 st
      ⟨.local_ dest c l, a⟩).base = .local_ dest c' l') ∧
    (∃ c' l', (AbstractProtocol2Sum.transition2 codec ctx0 st
      ⟨.local_ dest c l, a⟩).base = .local_ dest c' l') := by
  constructor <;>
  simp only [AbstractProtocol2Sum.transition1, AbstractProtocol2Sum.transition2,
    AbstractProtocol2Sum.wrapTransition] <;>
  split <;> cases l <;>
  simp only [AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2] <;>
  (repeat' split) <;> exact ⟨_, _, rfl⟩

theorem next_concat2 {M1 M2 C1 C2 NN AS1 AS2 AN1 AN2 AT1 AT2 : Type}
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctx0 : JoinProgram2Sum.X2 C1 C2)
    (tickp1 : ProofBuilder.AbstractState AS1 AN1 → Prop)
    (tickp2 : ProofBuilder.AbstractState AS2 AN2 → Prop)
    (extra1' : ProofBuilder.AbstractState AS1 AN1 →
      AbstractNetwork.Transition C1 NN AT1 → AS1)
    (extra2' : ProofBuilder.AbstractState AS2 AN2 →
      AbstractNetwork.Transition C2 NN AT2 → AS2)
    (node1' : ProofBuilder.AbstractState AS1 AN1 →
      AbstractNetwork.Transition C1 NN AT1 → NodeID → AN1 → AN1)
    (node2' : ProofBuilder.AbstractState AS2 AN2 →
      AbstractNetwork.Transition C2 NN AT2 → NodeID → AN2 → AN2)
    (s1 : ProofBuilder.AbstractState AS1 AN1)
    (s2 : ProofBuilder.AbstractState AS2 AN2)
    (tr : AbstractNetwork.Transition (JoinProgram2Sum.X2 C1 C2) NN
        (JoinProgram2Sum.X2 AT1 AT2)) (h12 : ProofBuilder.honestNodes s1.nodes =
        ProofBuilder.honestNodes s2.nodes)
    (hS1 : AbstractProtocol2Sum.state1 (concatState2 s1 s2) = s1)
    (hS2 : AbstractProtocol2Sum.state2 (concatState2 s1 s2) = s2)
    (htick : tr.base = .global .tick → tickp1 s1 ∧ tickp2 s2) :
    ProofBuilder.next (AbstractProtocol2Sum.And tickp1 tickp2)
        (AbstractProtocol2Sum.extra codec ctx0 extra1' extra2')
        (AbstractProtocol2Sum.node codec ctx0 node1' node2')
        (concatState2 s1 s2) tr =
      concatState2 (ProofBuilder.next tickp1 extra1' node1' s1
            (AbstractProtocol2Sum.transition1 codec ctx0
              (concatState2 s1 s2) tr))
        (ProofBuilder.next tickp2 extra2' node2' s2
            (AbstractProtocol2Sum.transition2 codec ctx0
              (concatState2 s1 s2) tr)) := by
  have hl := AbstractProtocol2Implementation.honestNodes_eq_length h12
  obtain ⟨base, a⟩ := tr
  cases base with
  | global g =>
    have e1 : (AbstractProtocol2Sum.transition1 codec ctx0 (concatState2 s1 s2)
        ⟨.global g, a⟩).base = (.global g : EnumeratedNetwork.Transition C1 NN) := rfl
    have e2 : (AbstractProtocol2Sum.transition2 codec ctx0 (concatState2 s1 s2)
        ⟨.global g, a⟩).base = (.global g : EnumeratedNetwork.Transition C2 NN) := rfl
    cases g with
    | stabilize =>
      simp only [ProofBuilder.next, e1, e2, AbstractProtocol2Sum.extra,
        AbstractProtocol2Sum.And, hS1, hS2]
      simp [concatState2]
    | tick =>
      obtain ⟨k1, k2⟩ := htick rfl
      simp only [ProofBuilder.next, e1, e2, AbstractProtocol2Sum.extra,
        AbstractProtocol2Sum.And, hS1, hS2]
      simp [concatState2, k1, k2]
    | noop =>
      simp only [ProofBuilder.next, e1, e2]
      simp
  | local_ dest c l =>
    obtain ⟨⟨c1, l1, e1⟩, ⟨c2, l2, e2⟩⟩ :=
        transition_local codec ctx0 (concatState2 s1 s2) dest c l a
    simp only [ProofBuilder.next, e1, e2, AbstractProtocol2Sum.extra, hS1, hS2,
      Bool.false_eq_true, false_and, ↓reduceIte]
    have hn : ProofBuilder.nextNodes
          (AbstractProtocol2Sum.node codec ctx0 node1' node2')
          (concatState2 s1 s2) ⟨.local_ dest c l, a⟩ = concatNodes2
          (ProofBuilder.nextNodes node1' s1
            (AbstractProtocol2Sum.transition1 codec ctx0 (concatState2 s1 s2)
              ⟨.local_ dest c l, a⟩))
          (ProofBuilder.nextNodes node2' s2
            (AbstractProtocol2Sum.transition2 codec ctx0 (concatState2 s1 s2)
              ⟨.local_ dest c l, a⟩)) := by
      apply List.ext_getElem?
      intro i
      have hm :=
        congrArg (·[i]?) ((ProofBuilder.honestNodes_eq_map _).symm.trans
        (h12.trans (ProofBuilder.honestNodes_eq_map _)))
      simp only [List.getElem?_map] at hm
      rw [nextNodes_getElem?, concatNodes2_get? _ _
        (by simp [ProofBuilder.nextNodes_spec, hl]),
        nextNodes_getElem?, nextNodes_getElem?]
      simp only [concatState2]
      rw [concatNodes2_get? _ _ hl]
      rcases hx1 : s1.nodes[i]? with _ | _ | v1 <;> rcases hx2 : s2.nodes[i]? with _ | _ | v2 <;>
        simp only [hx1, hx2, Option.map_none, Option.map_some,
                                                                                            Option.isSome_none,
          Option.isSome_some, Option.some.injEq, reduceCtorEq] at hm ⊢ <;>
        try rfl
      simp only [Option.bind_some, Option.map_some, AbstractProtocol2Sum.node]
      have hS1' := hS1
      have hS2' := hS2
      simp only [concatState2] at hS1' hS2'
      rw [hS1', hS2']
    rw [hn]
    simp only [concatState2]

noncomputable def wTr {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} (t1 : ProofBuilder.Tree N1 NN O1 S1)
    (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members) (params : List (Option (PP1 × PP2)))
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (cst : EnumeratedNetwork.State (N1 × N2))
    (ctr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN) :
    EnumeratedNetwork.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN :=
  AbstractProtocol2Sum.wrapTransition (⟨t1.spec.vx.ctx0,
      t2.spec.vx.ctx0⟩ : JoinProgram2Sum.X2 S1.Context S2.Context)
    (((treeFrom2 t1 t2).ref crypto addr params codec).st cst)
    (NetworkAbstraction.filterTransition cst ctr)

theorem filterTransition_id {N C NN : Type} (st : EnumeratedNetwork.State N)
    (tr : EnumeratedNetwork.Transition C NN)
    (h : EnumeratedNetwork.TickOk st.sched st.nodes.length ∨ tr ≠ .global .tick) :
    NetworkAbstraction.filterTransition st tr = tr := by
  unfold NetworkAbstraction.filterTransition
  split_ifs with h'
  · rcases h with h | h
    · exact absurd h h'.1
    · exact absurd h'.2 h
  · rfl

theorem filterTransition_ne_tick {N C NN : Type} (st : EnumeratedNetwork.State N)
    (tr : EnumeratedNetwork.Transition C NN)
    (h : ¬ EnumeratedNetwork.TickOk st.sched st.nodes.length) :
    NetworkAbstraction.filterTransition st tr ≠ .global .tick := by
  unfold NetworkAbstraction.filterTransition
  split_ifs with h'
  · simp
  · intro htr; exact h' ⟨h, htr⟩

theorem wrapTransition_ne_tick {NN C S N : Type} (ctx0 : C)
    (st : ProofBuilder.AbstractState S N) (tr : EnumeratedNetwork.Transition C NN)
    (h : tr ≠ .global .tick) :
    AbstractProtocol2Sum.wrapTransition ctx0 st tr ≠ .global .tick := by
  cases tr with
  | global g => exact h
  | local_ d c l =>
    simp only [AbstractProtocol2Sum.wrapTransition]
    split <;> simp

theorem lockstep_tick {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (tr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 C1 C2) NN) :
    (AbstractProtocol2Sum.lockstep1 codec tr = .global .tick →
        tr = .global .tick) ∧
    (AbstractProtocol2Sum.lockstep2 codec tr = .global .tick →
        tr = .global .tick) := by
  rcases tr with g | ⟨d, c, l⟩
  · exact ⟨fun h => by simpa [AbstractProtocol2Sum.lockstep1] using h,
      fun h => by simpa [AbstractProtocol2Sum.lockstep2] using h⟩
  · obtain ⟨⟨l1, e1⟩, ⟨l2, e2⟩⟩ := lockstep_local codec d c l
    rw [e1, e2]
    simp

theorem filter_lockstep {N1 N2 M1 M2 C1 C2 NN S N : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (cst : EnumeratedNetwork.State (N1 × N2))
    (ctx0 : JoinProgram2Sum.X2 C1 C2) (ast : ProofBuilder.AbstractState S N)
    (ctr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 C1 C2) NN) :
    NetworkAbstraction.filterTransition (JoinNetwork2Sum.projState1 codec cst)
        (AbstractProtocol2Sum.lockstep1 codec
          (AbstractProtocol2Sum.wrapTransition
          ctx0 ast (NetworkAbstraction.filterTransition cst ctr))) =
      AbstractProtocol2Sum.lockstep1 codec (AbstractProtocol2Sum.wrapTransition
          ctx0 ast (NetworkAbstraction.filterTransition cst ctr)) ∧
    NetworkAbstraction.filterTransition (JoinNetwork2Sum.projState2 codec cst)
        (AbstractProtocol2Sum.lockstep2 codec
          (AbstractProtocol2Sum.wrapTransition
          ctx0 ast (NetworkAbstraction.filterTransition cst ctr))) =
      AbstractProtocol2Sum.lockstep2 codec (AbstractProtocol2Sum.wrapTransition
          ctx0 ast (NetworkAbstraction.filterTransition cst ctr)) := by
  by_cases hT : EnumeratedNetwork.TickOk cst.sched cst.nodes.length
  · have k1 : EnumeratedNetwork.TickOk (JoinNetwork2Sum.projState1 codec cst).sched
        (JoinNetwork2Sum.projState1 codec cst).nodes.length := by
      have :=
          JoinNetwork2Sum.tickOk_project (SumCodec2.codec1 codec) cst.sched _ hT
      simpa [JoinNetwork2Sum.projState1, ← JoinNetwork2Sum.projNodes1_spec]
          using this
    have k2 : EnumeratedNetwork.TickOk (JoinNetwork2Sum.projState2 codec cst).sched
        (JoinNetwork2Sum.projState2 codec cst).nodes.length := by
      have :=
          JoinNetwork2Sum.tickOk_project (SumCodec2.codec2 codec) cst.sched _ hT
      simpa [JoinNetwork2Sum.projState2, ← JoinNetwork2Sum.projNodes2_spec]
          using this
    exact ⟨filterTransition_id _ _ (Or.inl k1),
        filterTransition_id _ _ (Or.inl k2)⟩
  · have hw :=
        wrapTransition_ne_tick ctx0 ast _ (filterTransition_ne_tick cst ctr hT)
    exact ⟨filterTransition_id _ _
      (Or.inr (fun h => hw ((lockstep_tick codec _).1 h))),
      filterTransition_id _ _
        (Or.inr (fun h => hw ((lockstep_tick codec _).2 h)))⟩

theorem transition_eq {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} (t1 : ProofBuilder.Tree N1 NN O1 S1)
    (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (params : List (Option (PP1 × PP2)))
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (cst : EnumeratedNetwork.State (N1 × N2))
    (ctr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN) :
    AbstractProtocol2Sum.transition1 codec (⟨t1.spec.vx.ctx0, t2.spec.vx.ctx0⟩ :
            JoinProgram2Sum.X2 S1.Context S2.Context)
        (((treeFrom2 t1 t2).ref crypto addr params codec).st cst)
        (NetworkAbstraction.interpretTransition
          ((treeFrom2 t1 t2).ref crypto addr params codec).tr
          cst ctr) = NetworkAbstraction.interpretTransition
        (t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).tr
        (JoinNetwork2Sum.projState1 codec cst)
        (AbstractProtocol2Sum.lockstep1 codec
            (wTr t1 t2 crypto addr params codec cst ctr)) ∧
    AbstractProtocol2Sum.transition2 codec (⟨t1.spec.vx.ctx0, t2.spec.vx.ctx0⟩ :
            JoinProgram2Sum.X2 S1.Context S2.Context)
        (((treeFrom2 t1 t2).ref crypto addr params codec).st cst)
        (NetworkAbstraction.interpretTransition
          ((treeFrom2 t1 t2).ref crypto addr params codec).tr
          cst ctr) = NetworkAbstraction.interpretTransition
        (t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)).tr
        (JoinNetwork2Sum.projState2 codec cst)
        (AbstractProtocol2Sum.lockstep2 codec
            (wTr t1 t2 crypto addr params codec cst ctr)) := by
  obtain ⟨f1, f2⟩ := filter_lockstep codec cst
    (⟨t1.spec.vx.ctx0,
      t2.spec.vx.ctx0⟩ : JoinProgram2Sum.X2 S1.Context S2.Context)
    (((treeFrom2 t1 t2).ref crypto addr params codec).st cst) ctr
  constructor
  · simp only [NetworkAbstraction.interpretTransition, wTr, f1]
    rfl
  · simp only [NetworkAbstraction.interpretTransition, wTr, f2]
    rfl

theorem nextState_notok_global {N C NN : Type} (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (h : EnumeratedNetwork.Handler N C NN) (st : EnumeratedNetwork.State N)
    (g : EnumeratedNetwork.GlobalTransition)
    (hn : ¬ EnumeratedNetwork.TransitionOk st (.global g : EnumeratedNetwork.Transition C NN)) :
    EnumeratedNetwork.nextState crypto addr h st (.global g) = st := by
  simp only [EnumeratedNetwork.nextState, hn, not_false_eq_true, ↓reduceDIte]

theorem lockstep_ctx {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (d : Nat)
    (c c' : JoinProgram2Sum.X2 C1 C2) (l : EnumeratedNetwork.LocalTransition NN) :
    (∃ l1, AbstractProtocol2Sum.lockstep1 codec (.local_ d c l) =
      .local_ d c.first l1 ∧
      AbstractProtocol2Sum.lockstep1 codec (.local_ d c' l) =
        .local_ d c'.first l1) ∧
    (∃ l2, AbstractProtocol2Sum.lockstep2 codec (.local_ d c l) =
      .local_ d c.second l2 ∧
      AbstractProtocol2Sum.lockstep2 codec (.local_ d c' l) =
        .local_ d c'.second l2) := by
  rcases l with _ | t | ⟨cr, s, m, ps⟩
  · exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
  · exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
  · simp only [AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2]
    rcases codec.dec
        m with _ | ⟨x⟩ | ⟨x⟩ <;> exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

theorem step_project {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (cst : EnumeratedNetwork.State (N1 × N2))
    (ctr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN)
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params)
      (hx1 : ProofBuilder.CrossInvar crypto t1.spec.vx.Tickp
      (t1.spec.vx.Qyp crypto (SumCodec2.codec1 codec) (t1.priv crypto))
        t1.prog.iface (SumCodec2.codec1 codec)
      (JoinNetwork2Sum.projState1 codec cst)
      ((t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).st
        (JoinNetwork2Sum.projState1 codec cst)))
    (hx2 : ProofBuilder.CrossInvar crypto t2.spec.vx.Tickp
      (t2.spec.vx.Qyp crypto (SumCodec2.codec2 codec) (t2.priv crypto))
        t2.prog.iface (SumCodec2.codec2 codec)
      (JoinNetwork2Sum.projState2 codec cst)
      ((t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)).st
        (JoinNetwork2Sum.projState2 codec cst)))
    (hpend : ∀ evt, evt ∈ cst.sched.pendingm → (codec.dec evt.msg).isSome) :
    (∀ evt,
      evt ∈ (EnumeratedNetwork.nextState crypto addr ((treeFrom2 t1 t2).prog.handle codec) cst
      ctr).sched.pendingm → (codec.dec evt.msg).isSome) ∧
    JoinNetwork2Sum.projState1 codec
        (EnumeratedNetwork.nextState crypto addr ((treeFrom2 t1 t2).prog.handle codec) cst
            ctr) =
      EnumeratedNetwork.nextState crypto addr (t1.prog.handle (SumCodec2.codec1 codec))
        (JoinNetwork2Sum.projState1 codec cst)
        (AbstractProtocol2Sum.lockstep1 codec
            (wTr t1 t2 crypto addr params codec cst ctr)) ∧
    JoinNetwork2Sum.projState2 codec
        (EnumeratedNetwork.nextState crypto addr ((treeFrom2 t1 t2).prog.handle codec) cst
            ctr) =
      EnumeratedNetwork.nextState crypto addr (t2.prog.handle (SumCodec2.codec2 codec))
        (JoinNetwork2Sum.projState2 codec cst)
        (AbstractProtocol2Sum.lockstep2 codec
            (wTr t1 t2 crypto addr params codec cst ctr)) := by
  rcases ctr with g | ⟨d, c, l⟩
  · by_cases hok : EnumeratedNetwork.TransitionOk cst
        (EnumeratedNetwork.Transition.global
            (Context := JoinProgram2Sum.X2 S1.Context S2.Context)
            (Nonce := NN) g)
    · have hf : NetworkAbstraction.filterTransition cst
          (EnumeratedNetwork.Transition.global
              (Context := JoinProgram2Sum.X2 S1.Context S2.Context)
              (Nonce := NN) g) =
          .global g := by
        apply filterTransition_id
        cases g
        · right; simp
        · left; exact hok trivial
        · right; simp
      have hw : wTr t1 t2 crypto addr params codec cst (.global g) = .global g := by
        simp only [wTr, hf, AbstractProtocol2Sum.wrapTransition]
      obtain ⟨-, -, e1, e2, ep⟩ :=
        step_commute_global t1 t2 crypto codec cst (.global g)
        (t1.prog.handle (SumCodec2.codec1 codec))
          (t2.prog.handle (SumCodec2.codec2 codec))
        ((treeFrom2 t1 t2).prog.handle codec) trivial hok
      rw [hw, ep]
      exact ⟨hpend, e1, e2⟩
    · have hg : g = .tick := by cases g <;> simp_all [EnumeratedNetwork.TransitionOk]
      subst hg
      have hT : ¬ EnumeratedNetwork.TickOk cst.sched cst.nodes.length :=
          fun h => hok (fun _ => h)
      have hf : NetworkAbstraction.filterTransition cst
          (EnumeratedNetwork.Transition.global
              (Context := JoinProgram2Sum.X2 S1.Context S2.Context)
              (Nonce := NN) .tick) =
          .global .noop := by
        unfold NetworkAbstraction.filterTransition
        simp only [hT, not_false_eq_true, and_self, ↓reduceIte]
      have hw : wTr t1 t2 crypto addr params codec cst (.global .tick) =
          .global .noop := by
        simp only [wTr, hf, AbstractProtocol2Sum.wrapTransition]
      rw [hw, nextState_notok_global _ _ _ _ hok]
      simp only [AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2,
        nextState_noop]
      exact ⟨hpend, trivial, trivial⟩
  · obtain ⟨pd, e1, e2⟩ :=
      step_commute_local t1 t2 crypto codec params cst (.local_ d c l) h1 h2
      h3 h4 trivial hpend
    have hf : NetworkAbstraction.filterTransition cst (.local_ d c l) =
        .local_ d c l := filterTransition_id _ _ (Or.inr (by simp))
    obtain ⟨tok1, tok2, -⟩ :=
        transitionOk_agree codec cst (.local_ d c l) trivial
    by_cases hok : EnumeratedNetwork.TransitionOk cst (.local_ d c l)
    · obtain ⟨-, -, hl, hh, -, -, -⟩ :=
          crossInvar_invert crypto codec cst _ _ _ _ _ _ _ _ hx1 hx2
      have hl :
          (((treeFrom2 t1 t2).ref crypto addr params codec).st cst).nodes.length =
          cst.nodes.length := hl
      have hh : ProofBuilder.honestNodes
          (((treeFrom2 t1 t2).ref crypto addr params codec).st cst).nodes =
          ProofBuilder.honestNodes cst.nodes := hh
      have hd : d <
          (((treeFrom2 t1 t2).ref crypto addr params codec).st cst).nodes.length :=
          by rw [hl]; exact hok.1
      have hs : ((((treeFrom2 t1 t2).ref crypto addr params codec).st
          cst).nodes[d]!).isSome := by
        have := AbstractProtocol2Implementation.honestNodes_eq_isSome
            hh d hd (hl ▸ hd)
        rw [getElem!_pos _ d hd]
        rw [this, ← getElem!_pos cst.nodes d (hl ▸ hd)]
        exact hok.2.1
      have hw : wTr t1 t2 crypto addr params codec cst (.local_ d c l) =
          .local_ d c l := by
        simp only [wTr, hf, AbstractProtocol2Sum.wrapTransition]
        simp only [hd, hs, and_self, ↓reduceIte]
      rw [hw]
      exact ⟨pd, e1, e2⟩
    · obtain ⟨c', hw⟩ :
          ∃ c', wTr t1 t2 crypto addr params codec cst (.local_ d c l) =
          .local_ d c' l := by
        simp only [wTr, hf, AbstractProtocol2Sum.wrapTransition]
        split
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      obtain ⟨⟨l1, a1, b1⟩, ⟨l2, a2, b2⟩⟩ := lockstep_ctx codec d c c' l
      rw [hw]
      refine ⟨pd, ?_, ?_⟩
      · rw [e1, a1, b1]
        exact (nextState_ctx_insensitive crypto _ _ (.local_ d c.first l1)
          (.local_ d c'.first l1) ⟨trivial, trivial⟩ rfl rfl
            (by rw [← a1]; exact fun h => hok (tok1.2 h))).2
      · rw [e2, a2, b2]
        exact (nextState_ctx_insensitive crypto _ _ (.local_ d c.second l2)
          (.local_ d c'.second l2) ⟨trivial, trivial⟩ rfl rfl
            (by rw [← a2]; exact fun h => hok (tok2.2 h))).2

theorem contextStep_parts2 {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (cst : EnumeratedNetwork.State (N1 × N2))
    (ctr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN)
    (x1 : ProofBuilder.CrossInvar crypto t1.spec.vx.Tickp
      (t1.spec.vx.Qyp crypto (SumCodec2.codec1 codec) (t1.priv crypto))
        t1.prog.iface (SumCodec2.codec1 codec)
      (JoinNetwork2Sum.projState1 codec cst)
      ((t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).st
        (JoinNetwork2Sum.projState1 codec cst)))
    (x2 : ProofBuilder.CrossInvar crypto t2.spec.vx.Tickp
      (t2.spec.vx.Qyp crypto (SumCodec2.codec2 codec) (t2.priv crypto))
        t2.prog.iface (SumCodec2.codec2 codec)
      (JoinNetwork2Sum.projState2 codec cst)
      ((t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)).st
        (JoinNetwork2Sum.projState2 codec cst)))
    (hcond : ProofBuilder.ContextStepAt (treeFrom2 t1 t2).ContextStep crypto
      codec ((treeFrom2 t1 t2).priv crypto)
      (((treeFrom2 t1 t2).ref crypto addr params codec).st cst)
      (NetworkAbstraction.interpretTransition
        ((treeFrom2 t1 t2).ref crypto addr params codec).tr cst ctr)) :
    (NetworkAbstraction.innerSemirefinement
      (ProofBuilder.ContextStepAt t1.ContextStep crypto (SumCodec2.codec1 codec)
        (t1.priv crypto))
      (t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec))).Cond
      (JoinNetwork2Sum.projState1 codec cst)
      (AbstractProtocol2Sum.lockstep1 codec
        (wTr t1 t2 crypto addr params codec cst ctr)) ∧
    (NetworkAbstraction.innerSemirefinement
      (ProofBuilder.ContextStepAt t2.ContextStep crypto (SumCodec2.codec2 codec)
        (t2.priv crypto))
      (t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec))).Cond
      (JoinNetwork2Sum.projState2 codec cst)
      (AbstractProtocol2Sum.lockstep2 codec
        (wTr t1 t2 crypto addr params codec cst ctr)) := by
  obtain ⟨hS1, hS2, -⟩ :=
      crossInvar_invert crypto codec cst _ _ _ _ _ _ _ _ x1 x2
  obtain ⟨ta1, ta2⟩ := transition_eq t1 t2 crypto params codec cst ctr
  obtain ⟨h1, h2⟩ := AbstractProtocol2Sum.contextStep_parts t1.spec.vx
    t2.spec.vx t1.ContextStep t2.ContextStep crypto codec _ _ _ hcond
  rw [ta1] at h1
  rw [ta2] at h2
  have est : ((treeFrom2 t1 t2).ref crypto addr params codec).st cst =
      concatState2 ((t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).st
          (JoinNetwork2Sum.projState1 codec cst))
        ((t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)).st
          (JoinNetwork2Sum.projState2 codec cst)) := rfl
  rw [est, hS1] at h1
  rw [est, hS2] at h2
  exact ⟨h1, h2⟩

theorem composition2_refinesLocal {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (cst : EnumeratedNetwork.State (N1 × N2))
    (ctr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN)
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    let tt := treeFrom2 t1 t2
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
  obtain ⟨i1, i2, p1, p2, o1, o2⟩ :=
    component_okFor t1 t2 crypto codec params h1 h2 h3 h4
  obtain ⟨-, -, -, ⟨-, -, rl1, -⟩, -, ion1, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨-, -, -, ⟨-, -, rl2, -⟩, -, ion2, -⟩ := o2 ⟨p2, i2⟩
  intro tt vx tspec eprog eref
  simp only [SimpleInductive.SemirefinesLocal]
  rintro ⟨hcond, hinv⟩
  obtain ⟨v1, v2, x1, x2, pd⟩ := hinv
  obtain ⟨hcp1, hcp2⟩ :=
    contextStep_parts2 t1 t2 crypto codec params cst ctr x1 x2 hcond
  obtain ⟨pd', e1, e2⟩ :=
      step_project t1 t2 crypto codec params cst ctr h1 h2 h3 h4 x1 x2 pd
  obtain ⟨ta1, ta2⟩ := transition_eq t1 t2 crypto params codec cst ctr
  obtain ⟨f1, f2⟩ := filter_lockstep codec cst
    (⟨t1.spec.vx.ctx0,
      t2.spec.vx.ctx0⟩ : JoinProgram2Sum.X2 S1.Context S2.Context)
    (((treeFrom2 t1 t2).ref crypto addr params codec).st cst) ctr
  have f1' :
      NetworkAbstraction.filterTransition (JoinNetwork2Sum.projState1 codec cst)
      (AbstractProtocol2Sum.lockstep1 codec
          (wTr t1 t2 crypto addr params codec cst ctr)) =
      AbstractProtocol2Sum.lockstep1 codec
        (wTr t1 t2 crypto addr params codec cst ctr) := f1
  have f2' :
      NetworkAbstraction.filterTransition (JoinNetwork2Sum.projState2 codec cst)
      (AbstractProtocol2Sum.lockstep2 codec
          (wTr t1 t2 crypto addr params codec cst ctr)) =
      AbstractProtocol2Sum.lockstep2 codec
        (wTr t1 t2 crypto addr params codec cst ctr) := f2
  clear f1 f2
  obtain ⟨hS1, hS2, -, -, -, -, -⟩ :=
      crossInvar_invert crypto codec cst _ _ _ _ _ _ _ _ x1 x2
  have h12 : ProofBuilder.honestNodes
      ((t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).st
        (JoinNetwork2Sum.projState1 codec cst)).nodes =
      ProofBuilder.honestNodes
      ((t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)).st
        (JoinNetwork2Sum.projState2 codec cst)).nodes := by
    obtain ⟨-, -, ah1, ah2⟩ := JoinNetwork2Sum.proj_nodes_honest cst.nodes
    obtain ⟨-, a, -⟩ := x1
    obtain ⟨-, b, -⟩ := x2
    simp only [JoinNetwork2Sum.projState1, JoinNetwork2Sum.projState2, ah1, ah2]
        at a b
    exact a.symm.trans b
  have htick : (NetworkAbstraction.interpretTransition
      ((treeFrom2 t1 t2).ref crypto addr params
      codec).tr cst ctr).base = .global .tick →
      t1.spec.vx.Tickp
        ((t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).st
          (JoinNetwork2Sum.projState1 codec cst)) ∧
      t2.spec.vx.Tickp
        ((t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)).st
          (JoinNetwork2Sum.projState2 codec cst)) := by
    intro ht
    have hT : EnumeratedNetwork.TickOk cst.sched cst.nodes.length := by
      by_contra hT
      exact filterTransition_ne_tick cst ctr hT ht
    obtain ⟨-, -, -, -, -, k1, -⟩ := x1
    obtain ⟨-, -, -, -, -, k2, -⟩ := x2
    refine ⟨k1 ?_, k2 ?_⟩
    · have :=
          JoinNetwork2Sum.tickOk_project (SumCodec2.codec1 codec) cst.sched _ hT
      simpa [JoinNetwork2Sum.projState1, ← JoinNetwork2Sum.projNodes1_spec]
          using this
    · have :=
          JoinNetwork2Sum.tickOk_project (SumCodec2.codec2 codec) cst.sched _ hT
      simpa [JoinNetwork2Sum.projState2, ← JoinNetwork2Sum.projNodes2_spec]
          using this
  have hN := next_concat2 crypto codec
    (⟨t1.spec.vx.ctx0,
      t2.spec.vx.ctx0⟩ : JoinProgram2Sum.X2 S1.Context S2.Context)
    t1.spec.vx.Tickp t2.spec.vx.Tickp
    (t1.spec.vx.extra' crypto (SumCodec2.codec1 codec) (t1.priv crypto))
      (t2.spec.vx.extra' crypto (SumCodec2.codec2 codec) (t2.priv crypto))
    (t1.spec.vx.node' crypto (SumCodec2.codec1 codec) (t1.priv crypto))
      (t2.spec.vx.node' crypto (SumCodec2.codec2 codec) (t2.priv crypto))
    _ _ _ h12 hS1 hS2 htick
  have est : ((treeFrom2 t1 t2).ref crypto addr params codec).st cst =
      concatState2 ((t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).st
          (JoinNetwork2Sum.projState1 codec cst))
        ((t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)).st
          (JoinNetwork2Sum.projState2 codec cst)) := rfl
  rw [est] at ta1 ta2
  rw [ta1, ta2] at hN
  generalize wTr t1 t2 crypto addr params codec cst ctr =
      w at e1 e2 f1' f2' hN hcp1 hcp2
  have A1 := rl1 (JoinNetwork2Sum.projState1 codec cst)
    (AbstractProtocol2Sum.lockstep1 codec w) ⟨hcp1, v1⟩
  have A2 := rl2 (JoinNetwork2Sum.projState2 codec cst)
    (AbstractProtocol2Sum.lockstep2 codec w) ⟨hcp2, v2⟩
  have B1 := ion1 (JoinNetwork2Sum.projState1 codec cst)
    (AbstractProtocol2Sum.lockstep1 codec w) ⟨v1, x1, hcp1⟩
  have B2 := ion2 (JoinNetwork2Sum.projState2 codec cst)
    (AbstractProtocol2Sum.lockstep2 codec w) ⟨v2, x2, hcp2⟩
  have A1' : (t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).Invar
        (EnumeratedNetwork.nextState crypto addr (t1.prog.handle (SumCodec2.codec1 codec))
          (JoinNetwork2Sum.projState1 codec cst)
            (AbstractProtocol2Sum.lockstep1 codec w)) ∧
      (t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).st
        (EnumeratedNetwork.nextState crypto addr (t1.prog.handle (SumCodec2.codec1 codec))
          (JoinNetwork2Sum.projState1 codec cst)
            (AbstractProtocol2Sum.lockstep1 codec w)) =
      ProofBuilder.next t1.spec.vx.Tickp
        (t1.spec.vx.extra' crypto (SumCodec2.codec1 codec) (t1.priv crypto))
        (t1.spec.vx.node' crypto (SumCodec2.codec1 codec) (t1.priv crypto))
        ((t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).st
          (JoinNetwork2Sum.projState1 codec cst))
        (NetworkAbstraction.interpretTransition
          (t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).tr
          (JoinNetwork2Sum.projState1 codec cst)
            (AbstractProtocol2Sum.lockstep1 codec w)) :=
    A1
  have A2' : (t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)).Invar
        (EnumeratedNetwork.nextState crypto addr (t2.prog.handle (SumCodec2.codec2 codec))
          (JoinNetwork2Sum.projState2 codec cst)
            (AbstractProtocol2Sum.lockstep2 codec w)) ∧
      (t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)).st
        (EnumeratedNetwork.nextState crypto addr (t2.prog.handle (SumCodec2.codec2 codec))
          (JoinNetwork2Sum.projState2 codec cst)
            (AbstractProtocol2Sum.lockstep2 codec w)) =
      ProofBuilder.next t2.spec.vx.Tickp
        (t2.spec.vx.extra' crypto (SumCodec2.codec2 codec) (t2.priv crypto))
        (t2.spec.vx.node' crypto (SumCodec2.codec2 codec) (t2.priv crypto))
        ((t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)).st
          (JoinNetwork2Sum.projState2 codec cst))
        (NetworkAbstraction.interpretTransition
          (t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)).tr
          (JoinNetwork2Sum.projState2 codec cst)
            (AbstractProtocol2Sum.lockstep2 codec w)) :=
    A2
  have B1' : ProofBuilder.CrossInvar crypto t1.spec.vx.Tickp
      (t1.spec.vx.Qyp crypto (SumCodec2.codec1 codec) (t1.priv crypto))
        t1.prog.iface (SumCodec2.codec1 codec)
      (EnumeratedNetwork.nextState crypto addr (t1.prog.handle (SumCodec2.codec1 codec))
        (JoinNetwork2Sum.projState1 codec cst)
          (AbstractProtocol2Sum.lockstep1 codec w))
      ((t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).st
        (EnumeratedNetwork.nextState crypto addr (t1.prog.handle (SumCodec2.codec1 codec))
          (JoinNetwork2Sum.projState1 codec cst)
            (AbstractProtocol2Sum.lockstep1 codec w))) := by
    rw [A1'.2]
    have hb : EnumeratedNetwork.nextState crypto addr (t1.prog.handle (SumCodec2.codec1 codec))
        (JoinNetwork2Sum.projState1 codec cst)
          (AbstractProtocol2Sum.lockstep1 codec w) =
        EnumeratedNetwork.next crypto addr (t1.prog.handle (SumCodec2.codec1 codec))
          (JoinNetwork2Sum.projState1 codec cst)
          (NetworkAbstraction.interpretTransition
            (t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).tr
            (JoinNetwork2Sum.projState1 codec cst)
            (AbstractProtocol2Sum.lockstep1 codec w)).base := by
      simp only [EnumeratedNetwork.next, NetworkAbstraction.interpretTransition, f1']
    rw [hb]
    exact B1
  have B2' : ProofBuilder.CrossInvar crypto t2.spec.vx.Tickp
      (t2.spec.vx.Qyp crypto (SumCodec2.codec2 codec) (t2.priv crypto))
        t2.prog.iface (SumCodec2.codec2 codec)
      (EnumeratedNetwork.nextState crypto addr (t2.prog.handle (SumCodec2.codec2 codec))
        (JoinNetwork2Sum.projState2 codec cst)
          (AbstractProtocol2Sum.lockstep2 codec w))
      ((t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)).st
        (EnumeratedNetwork.nextState crypto addr (t2.prog.handle (SumCodec2.codec2 codec))
          (JoinNetwork2Sum.projState2 codec cst)
            (AbstractProtocol2Sum.lockstep2 codec w))) := by
    rw [A2'.2]
    have hb : EnumeratedNetwork.nextState crypto addr (t2.prog.handle (SumCodec2.codec2 codec))
        (JoinNetwork2Sum.projState2 codec cst)
          (AbstractProtocol2Sum.lockstep2 codec w) =
        EnumeratedNetwork.next crypto addr (t2.prog.handle (SumCodec2.codec2 codec))
          (JoinNetwork2Sum.projState2 codec cst)
          (NetworkAbstraction.interpretTransition
            (t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)).tr
            (JoinNetwork2Sum.projState2 codec cst)
            (AbstractProtocol2Sum.lockstep2 codec w)).base := by
      simp only [EnumeratedNetwork.next, NetworkAbstraction.interpretTransition, f2']
    rw [hb]
    exact B2
  have hc : (SimpleNetwork.spec eprog crypto addr params).next cst ctr =
      EnumeratedNetwork.nextState crypto addr ((treeFrom2 t1 t2).prog.handle codec) cst ctr :=
        rfl
  rw [hc]
  refine ⟨?_, ?_⟩
  · show _ ∧ _ ∧ _ ∧ _ ∧ _
    rw [e1, e2]
    exact ⟨A1'.1, A2'.1, B1', B2', pd'⟩
  · show concatState2 _ _ = _
    rw [e1, e2]
    exact (congrArg₂ concatState2 A1'.2 A2'.2).trans hN.symm

theorem invarOkNext_core {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (cst : EnumeratedNetwork.State (N1 × N2))
    (ctr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN)
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    let tt := treeFrom2 t1 t2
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
  have R :=
      composition2_refinesLocal t1 t2 crypto codec params cst ctr h1 h2 h3 h4
  intro tt vx tspec txinvar eprog eref
  simp only [SimpleInductive.SemirefinesLocal] at R
  simp only [NetworkAbstraction.InvarOkNextAt]
  rintro ⟨hinv, -, hcond⟩
  obtain ⟨hinv', hst⟩ := R ⟨hcond, hinv⟩
  obtain ⟨-, -, y1, y2, -⟩ := hinv'
  have hx := crossInvar2 t1 t2 crypto codec params _ _ _ h1 h2 h3 h4 y1 y2
  have hb : EnumeratedNetwork.next crypto addr eprog.handle cst
      (NetworkAbstraction.interpretTransition eref.tr cst ctr).base =
      EnumeratedNetwork.next crypto addr eprog.handle cst ctr :=
    NetworkAbstraction.next_filterTransition crypto addr eprog.handle cst ctr
  simp only [NetworkAbstraction.interpretState, AbstractNetwork.nextHelper]
  rw [hb]
  have hst' : (tspec codec).next (eref.st cst)
      (NetworkAbstraction.interpretTransition eref.tr cst ctr) =
      eref.st (EnumeratedNetwork.next crypto addr eprog.handle cst ctr) := hst.symm
  rw [hst']
  exact hx

theorem task_lift {CS CT CK AS AT AK P CS1 CT1 AS1 AT1 AK1 P1 : Type}
    (R : SimpleInductive.Semirefinement CS CT CK AS AT AK P)
    (cspec : SimpleSpec.T CS CT CK) (aspec : SimpleSpec.T AS AT AK)
    (R1 : SimpleInductive.Semirefinement CS1 CT1 CK AS1 AT1 AK1 P1)
    (cspec1 : SimpleSpec.T CS1 CT1 CK) (aspec1 : SimpleSpec.T AS1 AT1 AK1)
    (atask : AK) (atask1 : AK1) (cst : CS) (ctr : CT)
    (proj : CS → CS1) (w1 : CT1)
    (emb : P1 → P) (hinv : R.Invar cst → R1.Invar (proj cst))
    (hcond : R.Invar cst → R.Cond cst ctr → R1.Cond (proj cst) w1)
    (hmeas : ∀ c, R.measure atask c =
      (emb (R1.measure atask1 (proj c)).1, (R1.measure atask1 (proj c)).2))
    (hp : R.Invar cst → proj (cspec.next cst ctr) = cspec1.next (proj cst) w1)
    (hless : ∀ m m', R1.Less m' m → R.Less (emb m') (emb m))
    (hfair : R.Invar cst → aspec1.Fair atask1 (R1.st (proj cst))
      (R1.tr (proj cst) w1) → aspec.Fair atask (R.st cst) (R.tr cst ctr))
    (hcfair : cspec.Fair (R1.measure atask1 (proj cst)).2 cst ctr →
      cspec1.Fair (R1.measure atask1 (proj cst)).2 (proj cst) w1)
    (hrt : SimpleInductive.SemirefinesTask R1 cspec1 aspec1 atask1 (proj cst)
      w1) : SimpleInductive.SemirefinesTask R cspec aspec atask cst ctr := by
  simp only [SimpleInductive.SemirefinesTask] at hrt ⊢
  rintro ⟨hc, hi⟩
  rw [hmeas cst, hmeas (cspec.next cst ctr), hp hi]
  rcases hrt ⟨hcond hi hc, hinv hi⟩ with hf | hl | ⟨hnf, hmu, hct⟩
  · exact Or.inl (hfair hi hf)
  · exact Or.inr (Or.inl (hless _ _ hl))
  · exact Or.inr (Or.inr ⟨fun h => hnf (hcfair h), by rw [hmu], hct⟩)

theorem fair_transfer {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} (t1 : ProofBuilder.Tree N1 NN O1 S1)
    (t2 : ProofBuilder.Tree N2 NN O2 S2) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (cst : EnumeratedNetwork.State (N1 × N2))
    (ctr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN)
    (task : EnumeratedNetwork.Task) : (SimpleNetwork.Fair task cst ctr →
      SimpleNetwork.Fair task (JoinNetwork2Sum.projState1 codec cst)
        (AbstractProtocol2Sum.lockstep1 codec
            (wTr t1 t2 crypto addr params codec cst ctr))) ∧
    (SimpleNetwork.Fair task cst ctr →
      SimpleNetwork.Fair task (JoinNetwork2Sum.projState2 codec cst)
        (AbstractProtocol2Sum.lockstep2 codec
            (wTr t1 t2 crypto addr params codec cst ctr))) := by
  rcases ctr with g | ⟨d, c, l⟩
  · by_cases hok : EnumeratedNetwork.TransitionOk cst
        (EnumeratedNetwork.Transition.global
            (Context := JoinProgram2Sum.X2 S1.Context S2.Context)
            (Nonce := NN) g)
    · have hf : NetworkAbstraction.filterTransition cst
          (EnumeratedNetwork.Transition.global
              (Context := JoinProgram2Sum.X2 S1.Context S2.Context)
              (Nonce := NN) g) =
          .global g := by
        apply filterTransition_id
        cases g
        · right; simp
        · left; exact hok trivial
        · right; simp
      have hw : wTr t1 t2 crypto addr params codec cst (.global g) = .global g := by
        simp only [wTr, hf, AbstractProtocol2Sum.wrapTransition]
      rw [hw]
      exact JoinNetwork2Sum.fair_project_global codec cst
          (.global g) task trivial
    · have hg : g = .tick := by cases g <;> simp_all [EnumeratedNetwork.TransitionOk]
      subst hg
      have hT : ¬ EnumeratedNetwork.TickOk cst.sched cst.nodes.length :=
          fun h => hok (fun _ => h)
      have hf : NetworkAbstraction.filterTransition cst
          (EnumeratedNetwork.Transition.global
              (Context := JoinProgram2Sum.X2 S1.Context S2.Context)
              (Nonce := NN) .tick) =
          .global .noop := by
        unfold NetworkAbstraction.filterTransition
        simp only [hT, not_false_eq_true, and_self, ↓reduceIte]
      have hw : wTr t1 t2 crypto addr params codec cst (.global .tick) =
          .global .noop := by
        simp only [wTr, hf, AbstractProtocol2Sum.wrapTransition]
      rw [hw]
      exact JoinNetwork2Sum.fair_project_global_noop codec cst (.global .tick)
          task trivial trivial hT
  · have hf : NetworkAbstraction.filterTransition cst (.local_ d c l) =
        .local_ d c l := filterTransition_id _ _ (Or.inr (by simp))
    obtain ⟨c', hw⟩ : ∃ c', wTr t1 t2 crypto addr params codec cst (.local_ d c l) =
        .local_ d c' l := by
      simp only [wTr, hf, AbstractProtocol2Sum.wrapTransition]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    rw [hw]
    exact JoinNetwork2Sum.fair_project_local codec cst (.local_ d c l)
      (.local_ d c' l) task trivial trivial rfl rfl

theorem fair_stabilize_tick
    {M1 M2 C1 C2 NN AS1 AS2 AN1 AN2 AT1 AT2 ES N T F1 F2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctx0 : JoinProgram2Sum.X2 C1 C2)
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 AS1 AS2)
        (JoinProgram2Sum.X2 AN1 AN2))
    (tr : AbstractNetwork.Transition (JoinProgram2Sum.X2 C1 C2) NN
        (JoinProgram2Sum.X2 AT1 AT2))
    (tk1 : ProofBuilder.AbstractState ES N → Prop)
    (f1 : T → ProofBuilder.AbstractState ES N →
      AbstractNetwork.Transition C1 NN AT1 → Prop)
    (s1 : ProofBuilder.AbstractState ES N)
    (tk : ProofBuilder.AbstractState (JoinProgram2Sum.X2 AS1 AS2)
        (JoinProgram2Sum.X2 AN1 AN2) → Prop) (ff : JoinProgram2Sum.U2 F1 F2 →
      ProofBuilder.AbstractState (JoinProgram2Sum.X2 AS1 AS2)
      (JoinProgram2Sum.X2 AN1 AN2) →
      AbstractNetwork.Transition (JoinProgram2Sum.X2 C1 C2) NN
        (JoinProgram2Sum.X2 AT1 AT2) → Prop) :
    (ProofBuilder.Fair tk1 f1 .stabilizeF s1
        (AbstractProtocol2Sum.transition1 codec ctx0 st tr) →
      ProofBuilder.Fair tk ff .stabilizeF st tr) ∧
    (ProofBuilder.Fair tk1 f1 .tickF s1
        (AbstractProtocol2Sum.transition1 codec ctx0 st tr) → tk st →
      ProofBuilder.Fair tk ff .tickF st tr) := by
  obtain ⟨base, a⟩ := tr
  cases base with
  | global g =>
    have e :
        (AbstractProtocol2Sum.transition1 codec ctx0 st ⟨.global g, a⟩).base =
        (.global g : EnumeratedNetwork.Transition C1 NN) := rfl
    cases g <;> simp only [ProofBuilder.Fair, e] <;> simp
  | local_ d c l =>
    obtain ⟨⟨c', l', e⟩, -⟩ := transition_local codec ctx0 st d c l a
    simp only [ProofBuilder.Fair, e]
    exact ⟨id, fun h _ => h.1.elim⟩

theorem composition2_refinesTask {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2)))
    (atask : ProofBuilder.AbstractTask (JoinProgram2Sum.U2 S1.Task S2.Task))
    (cst : EnumeratedNetwork.State (N1 × N2))
    (ctr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN)
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    let tt := treeFrom2 t1 t2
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
  obtain ⟨i1, i2, p1, p2, o1, o2⟩ :=
      component_okFor t1 t2 crypto codec params h1 h2 h3 h4
  obtain ⟨-, -, -, ⟨-, -, -, rt1⟩, -, -, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨-, -, -, ⟨-, -, -, rt2⟩, -, -, -⟩ := o2 ⟨p2, i2⟩
  intro tt vx tspec eprog eref
  obtain ⟨ta1, ta2⟩ := transition_eq t1 t2 crypto params codec cst ctr
  have hp : eref.Invar cst → JoinNetwork2Sum.projState1 codec
        ((SimpleNetwork.spec eprog crypto addr params).next cst ctr) =
        EnumeratedNetwork.nextState crypto addr (t1.prog.handle (SumCodec2.codec1 codec))
          (JoinNetwork2Sum.projState1 codec cst)
          (AbstractProtocol2Sum.lockstep1 codec
              (wTr t1 t2 crypto addr params codec cst ctr)) ∧
      JoinNetwork2Sum.projState2 codec
        ((SimpleNetwork.spec eprog crypto addr params).next cst ctr) =
        EnumeratedNetwork.nextState crypto addr (t2.prog.handle (SumCodec2.codec2 codec))
          (JoinNetwork2Sum.projState2 codec cst)
          (AbstractProtocol2Sum.lockstep2 codec
              (wTr t1 t2 crypto addr params codec cst ctr)) := by
    rintro ⟨-, -, x1, x2, pd⟩
    obtain ⟨-, e1, e2⟩ :=
        step_project t1 t2 crypto codec params cst ctr h1 h2 h3 h4 x1 x2 pd
    exact ⟨e1, e2⟩
  have hS : eref.Invar cst → AbstractProtocol2Sum.state1 (eref.st cst) =
        (t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).st
          (JoinNetwork2Sum.projState1 codec cst) ∧
      AbstractProtocol2Sum.state2 (eref.st cst) =
        (t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)).st
          (JoinNetwork2Sum.projState2 codec cst) := by
    rintro ⟨-, -, x1, x2, -⟩
    obtain ⟨a, b, -⟩ := crossInvar_invert crypto codec cst _ _ _ _ _ _ _ _ x1 x2
    exact ⟨a, b⟩
  have htick : eref.Invar cst →
      (NetworkAbstraction.interpretTransition eref.tr cst ctr).base =
        .global .tick →
      vx.Tickp (eref.st cst) := by
    intro hi ht
    have hT : EnumeratedNetwork.TickOk cst.sched cst.nodes.length := by
      by_contra hT
      exact filterTransition_ne_tick cst ctr hT ht
    obtain ⟨e1, e2⟩ := hS hi
    obtain ⟨-, -, x1, x2, -⟩ := hi
    obtain ⟨-, -, -, -, -, k1, -⟩ := x1
    obtain ⟨-, -, -, -, -, k2, -⟩ := x2
    show AbstractProtocol2Sum.And _ _ _
    simp only [AbstractProtocol2Sum.And]
    rw [e1, e2]
    refine ⟨k1 ?_, k2 ?_⟩
    · have :=
          JoinNetwork2Sum.tickOk_project (SumCodec2.codec1 codec) cst.sched _ hT
      simpa [JoinNetwork2Sum.projState1, ← JoinNetwork2Sum.projNodes1_spec]
          using this
    · have :=
          JoinNetwork2Sum.tickOk_project (SumCodec2.codec2 codec) cst.sched _ hT
      simpa [JoinNetwork2Sum.projState2, ← JoinNetwork2Sum.projNodes2_spec]
          using this
  have fc1 :=
      fun task => (fair_transfer (addr := addr) t1 t2 crypto codec params cst ctr task).1
  have fc2 :=
      fun task => (fair_transfer (addr := addr) t1 t2 crypto codec params cst ctr task).2
  have hcp : eref.Invar cst →
      (NetworkAbstraction.innerSemirefinement
        (ProofBuilder.ContextStepAt tt.ContextStep crypto codec
            (tt.priv crypto))
        eref).Cond cst ctr →
      (NetworkAbstraction.innerSemirefinement
        (ProofBuilder.ContextStepAt t1.ContextStep crypto
          (SumCodec2.codec1 codec) (t1.priv crypto))
        (t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec))).Cond
        (JoinNetwork2Sum.projState1 codec cst)
        (AbstractProtocol2Sum.lockstep1 codec
          (wTr t1 t2 crypto addr params codec cst ctr)) ∧
      (NetworkAbstraction.innerSemirefinement
        (ProofBuilder.ContextStepAt t2.ContextStep crypto
          (SumCodec2.codec2 codec) (t2.priv crypto))
        (t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec))).Cond
        (JoinNetwork2Sum.projState2 codec cst)
        (AbstractProtocol2Sum.lockstep2 codec
          (wTr t1 t2 crypto addr params codec cst ctr)) := by
    rintro ⟨-, -, x1, x2, -⟩ hc
    exact contextStep_parts2 t1 t2 crypto codec params cst ctr x1 x2 hc
  cases atask with
  | stabilizeF =>
    refine task_lift _ _ _ (NetworkAbstraction.innerSemirefinement
        (ProofBuilder.ContextStepAt t1.ContextStep crypto
          (SumCodec2.codec1 codec) (t1.priv crypto))
        (t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)))
      (SimpleNetwork.spec
        (ProgramCodec.program (ProofBuilder.networkProgram t1.prog)
        (SumCodec2.codec1 codec)) crypto addr (params1 params))
      ((ProofBuilder.abstractSpec
        t1.spec.vx.Tickp
        (ProofBuilder.InitAt (params1 params)
            (t1.spec.vx.Init (t1.priv crypto) (params1 params)))
        (t1.spec.vx.extra' crypto (SumCodec2.codec1 codec) (t1.priv crypto))
        (t1.spec.vx.node' crypto (SumCodec2.codec1 codec) (t1.priv crypto))
        (t1.spec.vx.Fair crypto (SumCodec2.codec1 codec) (t1.priv crypto)))
          (SumCodec2.codec1 codec))
      _ ProofBuilder.AbstractTask.stabilizeF cst ctr
        (JoinNetwork2Sum.projState1 codec)
      (AbstractProtocol2Sum.lockstep1 codec
          (wTr t1 t2 crypto addr params codec cst ctr))
      (fun m => (0, JoinNetwork2.Sum2.t0 m)) (fun hi => hi.1)
        (fun hi hc => (hcp hi hc).1) (fun _ => rfl)
      (fun hi => (hp hi).1) (fun _ _ hl => Or.inr ⟨rfl, Or.inl hl⟩) ?_
        (fc1 _) (rt1 _ _ _)
    intro hi h
    simp only [NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        ProofBuilder.abstractSpec] at h ⊢
    rw [← ta1] at h
    exact (fair_stabilize_tick codec _ _ _ _ _ _ vx.Tickp
        (vx.Fair crypto codec (tt.priv crypto))).1 h
  | tickF =>
    refine task_lift _ _ _ (NetworkAbstraction.innerSemirefinement
        (ProofBuilder.ContextStepAt t1.ContextStep crypto
          (SumCodec2.codec1 codec) (t1.priv crypto))
        (t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)))
      (SimpleNetwork.spec
        (ProgramCodec.program (ProofBuilder.networkProgram t1.prog)
        (SumCodec2.codec1 codec)) crypto addr (params1 params))
      ((ProofBuilder.abstractSpec
        t1.spec.vx.Tickp
        (ProofBuilder.InitAt (params1 params)
            (t1.spec.vx.Init (t1.priv crypto) (params1 params)))
        (t1.spec.vx.extra' crypto (SumCodec2.codec1 codec) (t1.priv crypto))
        (t1.spec.vx.node' crypto (SumCodec2.codec1 codec) (t1.priv crypto))
        (t1.spec.vx.Fair crypto (SumCodec2.codec1 codec) (t1.priv crypto)))
          (SumCodec2.codec1 codec))
      _ ProofBuilder.AbstractTask.tickF cst ctr
        (JoinNetwork2Sum.projState1 codec)
      (AbstractProtocol2Sum.lockstep1 codec
          (wTr t1 t2 crypto addr params codec cst ctr))
      (fun m => (0, JoinNetwork2.Sum2.t0 m)) (fun hi => hi.1)
        (fun hi hc => (hcp hi hc).1) (fun _ => rfl)
      (fun hi => (hp hi).1) (fun _ _ hl => Or.inr ⟨rfl, Or.inl hl⟩) ?_
        (fc1 _) (rt1 _ _ _)
    intro hi h
    simp only [NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        ProofBuilder.abstractSpec] at h ⊢
    rw [← ta1] at h
    have hb : (NetworkAbstraction.interpretTransition eref.tr cst ctr).base =
        .global .tick := by
      by_contra hb
      obtain ⟨hm, -⟩ := h
      have hne : AbstractProtocol2Sum.lockstep1 codec
          (AbstractProtocol2Sum.wrapTransition
            (⟨t1.spec.vx.ctx0, t2.spec.vx.ctx0⟩ :
                JoinProgram2Sum.X2 S1.Context S2.Context)
            (eref.st cst)
              (NetworkAbstraction.interpretTransition eref.tr cst ctr).base) ≠
          .global .tick :=
        fun e => wrapTransition_ne_tick _ _ _ hb ((lockstep_tick codec _).1 e)
      revert hm
      simp only [AbstractProtocol2Sum.transition1]
      split
      next heq => exact absurd heq hne
      · exact id
    exact (fair_stabilize_tick codec _ _ _ _ _ _ vx.Tickp
        (vx.Fair crypto codec (tt.priv crypto))).2 h (htick hi hb)
  | extraF f =>
    cases f with
    | first eb =>
      refine task_lift _ _ _ (NetworkAbstraction.innerSemirefinement
          (ProofBuilder.ContextStepAt t1.ContextStep crypto
            (SumCodec2.codec1 codec) (t1.priv crypto))
          (t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)))
        (SimpleNetwork.spec
          (ProgramCodec.program (ProofBuilder.networkProgram t1.prog)
          (SumCodec2.codec1 codec)) crypto addr (params1 params))
        ((ProofBuilder.abstractSpec
          t1.spec.vx.Tickp
          (ProofBuilder.InitAt (params1 params)
              (t1.spec.vx.Init (t1.priv crypto) (params1 params)))
          (t1.spec.vx.extra' crypto (SumCodec2.codec1 codec) (t1.priv crypto))
          (t1.spec.vx.node' crypto (SumCodec2.codec1 codec) (t1.priv crypto))
          (t1.spec.vx.Fair crypto (SumCodec2.codec1 codec) (t1.priv crypto)))
            (SumCodec2.codec1 codec))
        _ (ProofBuilder.AbstractTask.extraF eb) cst ctr
          (JoinNetwork2Sum.projState1 codec)
        (AbstractProtocol2Sum.lockstep1 codec
            (wTr t1 t2 crypto addr params codec cst ctr))
        (fun m => (0, JoinNetwork2.Sum2.t0 m)) (fun hi => hi.1)
        (fun hi hc => (hcp hi hc).1) (fun _ => rfl)
        (fun hi => (hp hi).1) (fun _ _ hl => Or.inr ⟨rfl, Or.inl hl⟩) ?_
          (fc1 _) (rt1 _ _ _)
      intro hi h
      simp only [NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
          ProofBuilder.abstractSpec] at h ⊢
      rw [← ta1] at h
      simp only [ProofBuilder.Fair] at h ⊢
      show AbstractProtocol2Sum.Fair codec _ _
          (t2.spec.vx.Fair crypto (SumCodec2.codec2 codec) (t2.priv crypto))
            (.first eb) _ _
      simp only [AbstractProtocol2Sum.Fair]
      rw [(hS hi).1]
      exact h
    | second vc =>
      refine task_lift _ _ _ (NetworkAbstraction.innerSemirefinement
          (ProofBuilder.ContextStepAt t2.ContextStep crypto
            (SumCodec2.codec2 codec) (t2.priv crypto))
          (t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)))
        (SimpleNetwork.spec
          (ProgramCodec.program (ProofBuilder.networkProgram t2.prog)
          (SumCodec2.codec2 codec)) crypto addr (params2 params))
        ((ProofBuilder.abstractSpec
          t2.spec.vx.Tickp
          (ProofBuilder.InitAt (params2 params)
              (t2.spec.vx.Init (t2.priv crypto) (params2 params)))
          (t2.spec.vx.extra' crypto (SumCodec2.codec2 codec) (t2.priv crypto))
          (t2.spec.vx.node' crypto (SumCodec2.codec2 codec) (t2.priv crypto))
          (t2.spec.vx.Fair crypto (SumCodec2.codec2 codec) (t2.priv crypto)))
            (SumCodec2.codec2 codec))
        _ (ProofBuilder.AbstractTask.extraF vc) cst ctr
          (JoinNetwork2Sum.projState2 codec)
        (AbstractProtocol2Sum.lockstep2 codec
            (wTr t1 t2 crypto addr params codec cst ctr))
        (fun m => (0, JoinNetwork2.Sum2.t1 m)) (fun hi => hi.2.1)
        (fun hi hc => (hcp hi hc).2) (fun _ => rfl)
        (fun hi => (hp hi).2) (fun _ _ hl => Or.inr ⟨rfl, Or.inr hl⟩) ?_
          (fc2 _) (rt2 _ _ _)
      intro hi h
      simp only [NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
          ProofBuilder.abstractSpec] at h ⊢
      rw [← ta2] at h
      simp only [ProofBuilder.Fair] at h ⊢
      show AbstractProtocol2Sum.Fair codec _
          (t1.spec.vx.Fair crypto (SumCodec2.codec1 codec) (t1.priv crypto)) _
            (.second vc) _ _
      simp only [AbstractProtocol2Sum.Fair]
      rw [(hS hi).2]
      exact h

theorem composition2_refines {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    let tt := treeFrom2 t1 t2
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
      (SimpleNetwork.spec eprog crypto addr params) (tspec codec) := by
  intro tt vx tspec prog eprog eref
  exact ⟨composition2_refines_wellFounded t1 t2 crypto codec params h1 h2 h3 h4,
    fun st => composition2_refinesInit t1 t2 crypto codec params st h1 h2 h3 h4,
    fun st tr => composition2_refinesLocal t1 t2 crypto codec params st
      tr h1 h2 h3 h4,
    fun atask st tr => composition2_refinesTask t1 t2 crypto codec params atask
      st tr h1 h2 h3 h4⟩

theorem composition2_invarOkInit {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    let tt := treeFrom2 t1 t2
    let vx := tt.spec.vx
    let txinvar := ProofBuilder.CrossInvar crypto vx.Tickp
      (vx.Qyp crypto codec (tt.priv crypto)) tt.prog.iface
    let prog := ProofBuilder.networkProgram tt.prog
    let eref := tt.ref crypto addr params codec
    NetworkAbstraction.InvarOkInit crypto codec params eref.st
      prog.init txinvar := by
  obtain ⟨i1, i2, p1, p2, o1, o2⟩ :=
    component_okFor t1 t2 crypto codec params h1 h2 h3 h4
  obtain ⟨-, -, -, ⟨-, -, -, -⟩, ioi1, -, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨-, -, -, ⟨-, -, -, -⟩, ioi2, -, -⟩ := o2 ⟨p2, i2⟩
  rintro tt vx txinvar prog eref cst ⟨hinit, -⟩
  obtain ⟨⟨hti, hsg, hpe, hdo⟩, hnodes⟩ := hinit
  have hsg' : cst.sched.signed = ∅ := Finset.card_eq_zero.1 hsg
  have hpe' : cst.sched.pendingm = ∅ := Finset.card_eq_zero.1 hpe
  obtain ⟨n1, n2⟩ := initNodes_project t1.prog.init t2.prog.init params
  have hI1 : EnumeratedNetwork.Init t1.prog.init (params1 params)
      (JoinNetwork2Sum.projState1 codec cst) := by
    refine ⟨⟨hti, ?_, ?_, hdo⟩, ?_⟩
    · simp [JoinNetwork2Sum.projState1, JoinNetwork2Sum.scheduleFor, hsg',
        NetworkAbstraction.signedFilter]
    · simp [JoinNetwork2Sum.projState1, JoinNetwork2Sum.scheduleFor, hpe',
        JoinNetwork2Sum.pendingFor]
    · simp only [JoinNetwork2Sum.projState1]
      rw [← n1, hnodes]
      rfl
  have hI2 : EnumeratedNetwork.Init t2.prog.init (params2 params)
      (JoinNetwork2Sum.projState2 codec cst) := by
    refine ⟨⟨hti, ?_, ?_, hdo⟩, ?_⟩
    · simp [JoinNetwork2Sum.projState2, JoinNetwork2Sum.scheduleFor, hsg',
        NetworkAbstraction.signedFilter]
    · simp [JoinNetwork2Sum.projState2, JoinNetwork2Sum.scheduleFor, hpe',
        JoinNetwork2Sum.pendingFor]
    · simp only [JoinNetwork2Sum.projState2]
      rw [← n2, hnodes]
      rfl
  have x1 := ioi1 _ ⟨hI1, hI1.1⟩
  have x2 := ioi2 _ ⟨hI2, hI2.1⟩
  exact crossInvar2 t1 t2 crypto codec params cst _ _ h1 h2 h3 h4 x1 x2

theorem composition2_invarOkNext_global
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (cst : EnumeratedNetwork.State (N1 × N2))
    (ctr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN)
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params)
    (h5 : match ctr with | .global _ => True | _ => False) :
    let tt := treeFrom2 t1 t2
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
      cst ctr :=
  invarOkNext_core t1 t2 crypto codec params cst ctr h1 h2 h3 h4

theorem composition2_invarOkNext_local
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (cst : EnumeratedNetwork.State (N1 × N2))
    (ctr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN)
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params)
    (h5 : match ctr with | .local_ .. => True | _ => False) :
    let tt := treeFrom2 t1 t2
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
      cst ctr :=
  invarOkNext_core t1 t2 crypto codec params cst ctr h1 h2 h3 h4

theorem composition2_invarOkNext {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    let tt := treeFrom2 t1 t2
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
  cases ctr with
  | global g =>
    exact composition2_invarOkNext_global t1 t2 crypto codec params cst _ h1
        h2 h3 h4 trivial
  | local_ d c l =>
    exact composition2_invarOkNext_local t1 t2 crypto codec params cst _ h1
        h2 h3 h4 trivial

theorem composition2_programHandleValid
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    let tt := treeFrom2 t1 t2
    let vx := tt.spec.vx
    let prog := ProofBuilder.networkProgram tt.prog
    let eprog := ProgramCodec.program prog codec
    NetworkAbstraction.ProgramHandleValid eprog.handle crypto codec
      vx.Eqvctx := by
  obtain ⟨i1, i2, p1, p2, o1, o2⟩ :=
    component_okFor t1 t2 crypto codec params h1 h2 h3 h4
  obtain ⟨-, -, -, -, -, -, v1⟩ := o1 ⟨p1, i1⟩
  obtain ⟨-, -, -, -, -, -, v2⟩ := o2 ⟨p2, i2⟩
  intro tt vx prog eprog node inputb ctx honest signed time
  obtain ⟨sys0, env, cx, evt⟩ := inputb
  have hv : ({ EnumeratedNetwork.procedures crypto honest signed time with
      verify := EnumeratedNetwork.verifyKey crypto honest
                (NetworkAbstraction.signedFilter codec signed) } :
        Runtime.Procedures Buffer LazySignature) =
      EnumeratedNetwork.procedures crypto honest
          (NetworkAbstraction.signedFilter codec signed) time := rfl
  simp only [NetworkAbstraction.ProgramHandleValidAt, eprog, prog, tt,
    ProgramCodec.program,
    ProofBuilder.networkProgram, treeFrom2, ProgramBuilderSum2.fold2,
    ProgramBuilderSum2.handle2, hv]
  generalize ProgramBuilderSum2.eventFor codec.dec 1 evt = e1
  generalize ProgramBuilderSum2.eventFor codec.dec 2 evt = e2
  obtain ⟨a1, b1, c1, d1⟩ :=
    handle_canonical (t1.prog.handle (SumCodec2.codec1 codec))
    crypto _ _ node.1 cx.first ctx.first e1 honest signed
    (NetworkAbstraction.signedFilter codec signed) time env v1
    (JoinNetwork2Sum.signedFilter_absorb1 codec signed)
  generalize hB1 : t1.prog.handle (SumCodec2.codec1 codec) node.1
    { sys := EnumeratedNetwork.procedures crypto honest signed time, env := ∅,
        ctx := cx.first,
      evt := e1 } = B1 at a1 b1 c1 d1 ⊢
  obtain ⟨a2, b2, c2, d2⟩ :=
    handle_canonical (t2.prog.handle (SumCodec2.codec2 codec))
    crypto _ _ node.2 cx.second ctx.second e2 honest signed
    (NetworkAbstraction.signedFilter codec signed) time (env ∪ B1.2) v2
    (JoinNetwork2Sum.signedFilter_absorb2 codec signed)
  obtain ⟨a2', -, -, -⟩ :=
    handle_canonical (t2.prog.handle (SumCodec2.codec2 codec))
    crypto _ _ node.2 cx.second ctx.second e2 honest signed
    (NetworkAbstraction.signedFilter codec signed) time B1.2 v2
    (JoinNetwork2Sum.signedFilter_absorb2 codec signed)
  generalize hB2 : t2.prog.handle (SumCodec2.codec2 codec) node.2
    { sys := EnumeratedNetwork.procedures crypto honest signed time, env := ∅,
        ctx := cx.second,
      evt := e2 } = B2 at a2 b2 c2 d2 a2' ⊢
  simp only [a1, a2, a2']
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Finset.union_assoc]
  · exact sum_encoding_valid codec _ _
      ((projection_encoding_valid codec _).1 c1)
      ((projection_encoding_valid codec _).2 c2)
  · simp only [b1, b2]
  · rintro ⟨q1, q2⟩
    simp only [d1 q1, d2 q2]

theorem composition2 {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    let tt := treeFrom2 t1 t2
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
        (tt.priv crypto)) := by
  intro tt vx tspec txinvar
  unfold NetworkAbstraction.SoundnessConditionsP
      NetworkAbstraction.SoundnessConditions
  exact ⟨composition2_refines t1 t2 crypto codec params h1 h2 h3 h4,
    composition2_invarOkInit t1 t2 crypto codec params h1 h2 h3 h4,
    composition2_invarOkNext t1 t2 crypto codec params h1 h2 h3 h4,
    composition2_programHandleValid t1 t2 crypto codec params h1 h2 h3 h4⟩

theorem build_treeFrom2 {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) :
    ProofBuilderImplementation.Ok (treeFrom2 t1 t2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact SumCodec2.fold2Codec_invertible _ _ h1.1 h2.1
  · exact ProgramBuilderSum2.inertUnderTimeout_from2 _ _ h1.2.1 h2.2.1
  · exact ProgramBuilderSum2.emptyIsInit_from2 _ _ h1.2.2.1 h2.2.2.1
  · rintro crypto addr codec params ⟨hp, hi⟩
    obtain ⟨r, qv⟩ := query_conjuncts2 t1 t2 crypto codec params h1 h2 hi hp
    exact ⟨r, queryEquivalence2 t1 t2 crypto codec params h1 h2 hi hp, qv,
      composition2 t1 t2 crypto codec params h1 h2 hi hp⟩

end ProofBuilderAux2
