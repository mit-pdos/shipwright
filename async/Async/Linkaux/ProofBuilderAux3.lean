import Async.Link.Implementation
import Async.Linkaux.JoinNetwork3
import Framework.Linkaux.ProofBuilderAux3

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature Buffer)
open Classical
open Async.NetworkAbstraction (handle_canonical)
open NetworkAbstraction (signedFilter_idem signedFilter_union)
open EnumeratedNetwork (initNodes_get)
open Async.Network (schedHandle_pending_subset sealMessages_union
    sealShares_union transmitMessages_union)
open JoinNetwork2 (computeParams0_get computeParams1_get)
open Async.AbstractProtocolImplementation (nextNodes_getElem?)
open Async.JoinNetworkImplementation (sum_encoding_valid)

namespace Async.ProofBuilderAux3

export _root_.ProofBuilderAux3 (concatNodes3 concatNodes3_cases
  concatNodes3_getNone concatNodes3_getSome embed3 honestNodes_is_some
  initNodes_project invert_concatNodes3 less3_wellFounded nodes1_get
  nodes1_honest nodes2_get nodes3_get params1 params2 params3 projNodes1_bang
  projNodes1_bang_get projNodes1_get projNodes2_bang projNodes2_bang_get
  projNodes2_get projNodes3_bang projNodes3_bang_get projNodes3_get
  projection_tag_separate relation3 task_step1 task_step2 task_step3
  wellFounded_reflect)

def concatState3 {AS1 AS2 AS3 AN1 AN2 AN3 : Type}
    (s1 : ProofBuilder.AbstractState AS1 AN1)
    (s2 : ProofBuilder.AbstractState AS2 AN2)
    (s3 : ProofBuilder.AbstractState AS3 AN3) :
    ProofBuilder.AbstractState (JoinProgram3.X3 AS1 AS2 AS3)
    (JoinProgram3.X3 AN1 AN2 AN3) :=
  { extra := ⟨s1.extra, s2.extra, s3.extra⟩,
    nodes := concatNodes3 s1.nodes s2.nodes s3.nodes }

def treeFrom3Priv {PC1 PC2 PC3 NN : Type} (priv1 : Cryptosystem NN → PC1)
    (priv2 : Cryptosystem NN → PC2)
    (priv3 : Cryptosystem NN → PC3) (crypto : Cryptosystem NN) :
    JoinProgram3.X3 PC1 PC2 PC3 :=
  ⟨priv1 crypto, priv2 crypto, priv3 crypto⟩

noncomputable def treeFrom3Refinement
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3} (t1 : ProofBuilder.Tree N1 NN O1 S1)
    (t2 : ProofBuilder.Tree N2 NN O2 S2) (t3 : ProofBuilder.Tree N3 NN O3 S3)
    (crypto : Cryptosystem NN) (addr : Network.Addresses crypto.members)
    (params : List (Option ((PP1 × PP2) × PP3))) :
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

      st := fun (cst : Network.State ((N1 × N2) × N3)) =>
        concatState3 (r1.st (JoinNetwork3.projState1 codec cst))
          (r2.st (JoinNetwork3.projState2 codec cst))
          (r3.st (JoinNetwork3.projState3 codec cst)),

      tr := fun (cst : Network.State ((N1 × N2) × N3)) (ctr : Network.Transition
              (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN) =>
        let q1 := JoinNetwork3.projState1 codec cst
        let q2 := JoinNetwork3.projState2 codec cst
        let q3 := JoinNetwork3.projState3 codec cst
        let ctx0 : JoinProgram3.X3 S1.Context S2.Context S3.Context :=
          ⟨t1.spec.vx.ctx0, t2.spec.vx.ctx0, t3.spec.vx.ctx0⟩
        let wtr := AbstractProtocol3.wrapTransition ctx0
          (concatState3 (r1.st q1) (r2.st q2) (r3.st q3)) ctr
        (⟨r1.tr q1 (AbstractProtocol3.lockstep1 codec wtr),
          r2.tr q2 (AbstractProtocol3.lockstep2 codec wtr),
          r3.tr q3 (AbstractProtocol3.lockstep3 codec wtr)⟩ :
            JoinProgram3.X3 S1.ExtraTransition S2.ExtraTransition
            S3.ExtraTransition),

      measure := fun (atask : ProofBuilder.AbstractTask
          (JoinProgram3.U3 S1.Task S2.Task S3.Task))
          (cst : Network.State ((N1 × N2) × N3)) =>
        match atask with
        | .extraF (.prepare p) =>
          let res := r2.measure (.extraF p) (JoinNetwork3.projState2 codec cst)
          ((0, .t2 res.1), res.2)
        | .extraF (.commit c) =>
          let res := r3.measure (.extraF c) (JoinNetwork3.projState3 codec cst)
          ((0, .t3 res.1), res.2)
        | .extraF (.preprepare pp) =>
          let atask1 : ProofBuilder.AbstractTask S1.Task := .extraF pp
          let res := r1.measure atask1 (JoinNetwork3.projState1 codec cst)
          ((0, .t1 res.1), res.2),

      Invar := fun (cst : Network.State ((N1 × N2) × N3)) =>
        let q1 := JoinNetwork3.projState1 codec cst
        let q2 := JoinNetwork3.projState2 codec cst
        let q3 := JoinNetwork3.projState3 codec cst
        r1.Invar q1 ∧
        r2.Invar q2 ∧
        r3.Invar q3 ∧
        ProofBuilder.CrossInvar crypto
          (t1.spec.vx.Qyp crypto (SumCodec3.codec1 codec) (t1.priv crypto))
            (t1.prog.iface)
          (SumCodec3.codec1 codec) q1 (r1.st q1) ∧
        ProofBuilder.CrossInvar crypto
          (t2.spec.vx.Qyp crypto (SumCodec3.codec2 codec) (t2.priv crypto))
            (t2.prog.iface)
          (SumCodec3.codec2 codec) q2 (r2.st q2) ∧
        ProofBuilder.CrossInvar crypto
          (t3.spec.vx.Qyp crypto (SumCodec3.codec3 codec) (t3.priv crypto))
            (t3.prog.iface)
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

theorem component_okFor
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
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
  exact ⟨i1, i2, i3, ⟨p1, q1⟩, ⟨p2, q2⟩, ⟨p3, q3⟩, h1.2.2 _ _ _ _,
      h2.2.2 _ _ _ _, h3.2.2 _ _ _ _⟩

theorem query_conjuncts3
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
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
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    ProofBuilder.QueryEquivalence crypto codec vx.Eqvqy (tt.prog.iface) := by
  obtain ⟨i1, i2, i3, p1, p2, p3, o1, o2, o3⟩ :=
    component_okFor t1 t2 t3 crypto codec params h1 h2 h3 h4 h5
  obtain ⟨⟨s1, t1'⟩, e1, -, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨⟨s2, t2'⟩, e2, -, -⟩ := o2 ⟨p2, i2⟩
  obtain ⟨⟨s3, t3'⟩, e3, -, -⟩ := o3 ⟨p3, i3⟩
  intro tt vx node evt honest signed shared
  have a1 := e1 node.1.1 evt honest signed shared
  have b1 :=
      e1 node.1.1 evt honest (NetworkAbstraction.signedFilter codec signed)
        (NetworkAbstraction.signedFilter codec shared)
  have a2 := e2 node.1.2 evt honest signed shared
  have b2 :=
      e2 node.1.2 evt honest (NetworkAbstraction.signedFilter codec signed)
        (NetworkAbstraction.signedFilter codec shared)
  have a3 := e3 node.2 evt honest signed shared
  have b3 := e3 node.2 evt honest (NetworkAbstraction.signedFilter codec signed)
    (NetworkAbstraction.signedFilter codec shared)
  simp only [ProofBuilder.QueryEquivalenceAt, JoinNetwork3.signedFilter_absorb1,
    JoinNetwork3.signedFilter_absorb2, JoinNetwork3.signedFilter_absorb3,
    JoinNetwork3.signedFilter_absorb1, JoinNetwork3.signedFilter_absorb2,
    JoinNetwork3.signedFilter_absorb3] at a1 b1 a2 b2 a3 b3
  simp only [ProofBuilder.QueryEquivalenceAt, treeFrom3, AbstractProtocol3.spec,
    AbstractProtocol3.Equivalence, ProgramBuilderSum3.fold3,
      ProgramBuilderSum3.interface3,
    tt, vx]
  exact ⟨t1' _ _ _ ⟨a1, (s1 _ _).1 b1⟩, t2' _ _ _ ⟨a2, (s2 _ _).1 b2⟩,
    t3' _ _ _ ⟨a3, (s3 _ _).1 b3⟩⟩

theorem buffer_keep {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {MA MX : Type} (ca : Codec.Bytes MA) (cx : Codec.Bytes MX)
    (b : Buffer) (src : Nat)
    (hv : NetworkAbstraction.TransmissionEncodingValidBuffer ca b)
    (hs : ∀ data, NetworkAbstraction.ValidEncoding ca data →
        (cx.dec data).isSome) :
    JoinNetwork3.pendingFor cx (Network.transmitMessages crypto addr b src) =
      Network.transmitMessages crypto addr b src ∧
    NetworkAbstraction.signedFilter cx (Network.sealMessages b src) =
      Network.sealMessages b src := by
  constructor
  · have hf : (Network.transmitMessages crypto addr b src).filter
        (fun evt => (cx.dec evt.msg).isSome)
        = Network.transmitMessages crypto addr b src := by
      apply Finset.filter_true_of_mem
      intro evt he
      rw [Network.mem_transmitMessages] at he
      obtain ⟨tx, htx, _, -, rfl⟩ := he
      exact hs _ (hv tx htx).1
    simp only [JoinNetwork3.pendingFor, hf]
    ext evt; simp
  · have hf :
        (Network.sealMessages b src).filter (fun env => (cx.dec env.msg).isSome)
        = Network.sealMessages b src := by
      apply Finset.filter_true_of_mem
      intro env he
      exact hs _ (NetworkAbstraction.sealMessages_validEncoding ca b src hv
        env he)
    simp only [NetworkAbstraction.signedFilter, hf]
    ext env; simp

theorem buffer_keep_shared {MA MX : Type} (ca : Codec.Bytes MA)
    (cx : Codec.Bytes MX) (b : Buffer) (src : Nat)
    (hv : NetworkAbstraction.TransmissionEncodingValidBuffer ca b)
    (hs : ∀ data, NetworkAbstraction.ValidEncoding ca data →
        (cx.dec data).isSome) :
    NetworkAbstraction.signedFilter cx (Network.sealShares b src) =
      Network.sealShares b src := by
  have hf :
      (Network.sealShares b src).filter (fun env => (cx.dec env.msg).isSome)
      = Network.sealShares b src := by
    apply Finset.filter_true_of_mem
    intro env he
    exact hs _ (NetworkAbstraction.sealShares_validEncoding ca b src hv env he)
  simp only [NetworkAbstraction.signedFilter, hf]
  ext env; simp

theorem buffer_drop {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {MA MX : Type} (ca : Codec.Bytes MA) (cx : Codec.Bytes MX)
    (b : Buffer) (src : Nat)
    (hv : NetworkAbstraction.TransmissionEncodingValidBuffer ca b)
    (hs : ∀ data, NetworkAbstraction.ValidEncoding ca data →
        (cx.dec data).isNone) :
    JoinNetwork3.pendingFor cx (Network.transmitMessages crypto addr b src)
      = ∅ ∧
    NetworkAbstraction.signedFilter cx (Network.sealMessages b src) = ∅ := by
  constructor
  · have hf : (Network.transmitMessages crypto addr b src).filter
        (fun evt => (cx.dec evt.msg).isSome) = ∅ := by
      apply Finset.filter_false_of_mem
      intro evt he
      rw [Network.mem_transmitMessages] at he
      obtain ⟨tx, htx, _, -, rfl⟩ := he
      have := hs _ (hv tx htx).1
      simpa [Option.isNone_iff_eq_none] using this
    simp only [JoinNetwork3.pendingFor, hf, Finset.image_empty]
  · have hf :
        (Network.sealMessages b src).filter (fun env => (cx.dec env.msg).isSome)
        = ∅ := by
      apply Finset.filter_false_of_mem
      intro env he
      have := hs _ (NetworkAbstraction.sealMessages_validEncoding ca b src hv
        env he)
      simpa [Option.isNone_iff_eq_none] using this
    simp only [NetworkAbstraction.signedFilter, hf, Finset.image_empty]

theorem buffer_drop_shared {MA MX : Type} (ca : Codec.Bytes MA)
    (cx : Codec.Bytes MX) (b : Buffer) (src : Nat)
    (hv : NetworkAbstraction.TransmissionEncodingValidBuffer ca b)
    (hs : ∀ data, NetworkAbstraction.ValidEncoding ca data →
        (cx.dec data).isNone) :
    NetworkAbstraction.signedFilter cx (Network.sealShares b src) = ∅ := by
  have hf :
      (Network.sealShares b src).filter (fun env => (cx.dec env.msg).isSome)
      = ∅ := by
    apply Finset.filter_false_of_mem
    intro env he
    have := hs _ (NetworkAbstraction.sealShares_validEncoding ca b src hv
      env he)
    simpa [Option.isNone_iff_eq_none] using this
  simp only [NetworkAbstraction.signedFilter, hf, Finset.image_empty]

theorem buffer_decodes {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {MA M1 M2 M3 : Type} (ca : Codec.Bytes MA)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (b : Buffer) (src : Nat)
    (hv : NetworkAbstraction.TransmissionEncodingValidBuffer ca b)
    (hs : ∀ data, NetworkAbstraction.ValidEncoding ca data →
      ((SumCodec3.codec1 codec).dec data).isSome ∨
        ((SumCodec3.codec2 codec).dec data).isSome ∨
      ((SumCodec3.codec3 codec).dec data).isSome) :
    ∀ evt, evt ∈ Network.transmitMessages crypto addr b src →
      (codec.dec evt.msg).isSome := by
  intro evt he
  rw [Network.mem_transmitMessages] at he
  obtain ⟨tx, htx, _, -, rfl⟩ := he
  have := hs _ (hv tx htx).1
  simp only [SumCodec3.codec1, SumCodec3.codec2, SumCodec3.codec3,
    AbstractProtocol3.decode1,
    AbstractProtocol3.decode2, AbstractProtocol3.decode3] at this
  revert this
  cases codec.dec tx.msg <;> simp

theorem buffer_projection1 {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {M1 M2 M3 : Type} [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (b : Buffer)
    (src : Nat) (h1 : Codec.Invertible codec)
    (h2 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec3.codec1 codec) b) :
    JoinNetwork3.pendingFor (SumCodec3.codec1 codec)
      (Network.transmitMessages crypto addr b src) =
      Network.transmitMessages crypto addr b src ∧
    JoinNetwork3.pendingFor (SumCodec3.codec2 codec)
    (Network.transmitMessages crypto addr b src) = ∅ ∧
    JoinNetwork3.pendingFor (SumCodec3.codec3 codec)
    (Network.transmitMessages crypto addr b src) = ∅ ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec1 codec)
      (Network.sealMessages b src) = Network.sealMessages b src ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec2 codec)
    (Network.sealMessages b src) = ∅ ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec3 codec)
    (Network.sealMessages b src) = ∅ ∧
    (∀ evt, evt ∈ Network.transmitMessages crypto addr b src →
        (codec.dec evt.msg).isSome) := by
  have hs := fun data => (projection_tag_separate codec data h1).1
  obtain ⟨a1, a4⟩ := buffer_keep crypto _ (SumCodec3.codec1 codec) b src h2
      (fun d hd => (hs d hd).1)
  obtain ⟨a2, a5⟩ := buffer_drop crypto _ (SumCodec3.codec2 codec) b src h2
    (fun d hd => (hs d hd).2.1)
  obtain ⟨a3, a6⟩ := buffer_drop crypto _ (SumCodec3.codec3 codec) b src h2
    (fun d hd => (hs d hd).2.2)
  exact ⟨a1, a2, a3, a4, a5, a6, buffer_decodes crypto _ codec b src h2
      (fun d hd => Or.inl (hs d hd).1)⟩

theorem buffer_projection1_shared {M1 M2 M3 : Type} [DecidableEq M1]
    [DecidableEq M2] [DecidableEq M3]
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (b : Buffer)
    (src : Nat) (h1 : Codec.Invertible codec)
    (h2 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec3.codec1 codec) b) :
    NetworkAbstraction.signedFilter (SumCodec3.codec1 codec)
      (Network.sealShares b src) = Network.sealShares b src ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec2 codec)
      (Network.sealShares b src) = ∅ ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec3 codec)
      (Network.sealShares b src) = ∅ := by
  have hs := fun data => (projection_tag_separate codec data h1).1
  exact ⟨buffer_keep_shared _ (SumCodec3.codec1 codec) b src h2
      (fun d hd => (hs d hd).1),
    buffer_drop_shared _ (SumCodec3.codec2 codec) b src h2
      (fun d hd => (hs d hd).2.1),
    buffer_drop_shared _ (SumCodec3.codec3 codec) b src h2
      (fun d hd => (hs d hd).2.2)⟩

theorem buffer_projection2 {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {M1 M2 M3 : Type} [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (b : Buffer)
    (src : Nat) (h1 : Codec.Invertible codec)
    (h2 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec3.codec2 codec) b) :
    JoinNetwork3.pendingFor (SumCodec3.codec1 codec)
    (Network.transmitMessages crypto addr b src) = ∅ ∧
    JoinNetwork3.pendingFor (SumCodec3.codec2 codec)
      (Network.transmitMessages crypto addr b src) =
      Network.transmitMessages crypto addr b src ∧
    JoinNetwork3.pendingFor (SumCodec3.codec3 codec)
    (Network.transmitMessages crypto addr b src) = ∅ ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec1 codec)
    (Network.sealMessages b src) = ∅ ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec2 codec)
      (Network.sealMessages b src) = Network.sealMessages b src ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec3 codec)
    (Network.sealMessages b src) = ∅ ∧
    (∀ evt, evt ∈ Network.transmitMessages crypto addr b src →
        (codec.dec evt.msg).isSome) := by
  have hs := fun data => (projection_tag_separate codec data h1).2.1
  obtain ⟨a1, a4⟩ := buffer_drop crypto _ (SumCodec3.codec1 codec) b src h2
    (fun d hd => (hs d hd).1)
  obtain ⟨a2, a5⟩ := buffer_keep crypto _ (SumCodec3.codec2 codec) b src h2
    (fun d hd => (hs d hd).2.1)
  obtain ⟨a3, a6⟩ := buffer_drop crypto _ (SumCodec3.codec3 codec) b src h2
    (fun d hd => (hs d hd).2.2)
  exact ⟨a1, a2, a3, a4, a5, a6, buffer_decodes crypto _ codec b src h2
      (fun d hd => Or.inr (Or.inl (hs d hd).2.1))⟩

theorem buffer_projection2_shared {M1 M2 M3 : Type} [DecidableEq M1]
    [DecidableEq M2] [DecidableEq M3]
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (b : Buffer)
    (src : Nat) (h1 : Codec.Invertible codec)
    (h2 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec3.codec2 codec) b) :
    NetworkAbstraction.signedFilter (SumCodec3.codec1 codec)
      (Network.sealShares b src) = ∅ ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec2 codec)
      (Network.sealShares b src) = Network.sealShares b src ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec3 codec)
      (Network.sealShares b src) = ∅ := by
  have hs := fun data => (projection_tag_separate codec data h1).2.1
  exact ⟨buffer_drop_shared _ (SumCodec3.codec1 codec) b src h2
      (fun d hd => (hs d hd).1),
    buffer_keep_shared _ (SumCodec3.codec2 codec) b src h2
      (fun d hd => (hs d hd).2.1),
    buffer_drop_shared _ (SumCodec3.codec3 codec) b src h2
      (fun d hd => (hs d hd).2.2)⟩

theorem buffer_projection3 {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {M1 M2 M3 : Type} [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (b : Buffer)
    (src : Nat) (h1 : Codec.Invertible codec)
    (h2 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec3.codec3 codec) b) :
    JoinNetwork3.pendingFor (SumCodec3.codec1 codec)
    (Network.transmitMessages crypto addr b src) = ∅ ∧
    JoinNetwork3.pendingFor (SumCodec3.codec2 codec)
    (Network.transmitMessages crypto addr b src) = ∅ ∧
    JoinNetwork3.pendingFor (SumCodec3.codec3 codec)
      (Network.transmitMessages crypto addr b src) =
      Network.transmitMessages crypto addr b src ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec1 codec)
    (Network.sealMessages b src) = ∅ ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec2 codec)
    (Network.sealMessages b src) = ∅ ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec3 codec)
      (Network.sealMessages b src) = Network.sealMessages b src ∧
    (∀ evt, evt ∈ Network.transmitMessages crypto addr b src →
        (codec.dec evt.msg).isSome) := by
  have hs := fun data => (projection_tag_separate codec data h1).2.2
  obtain ⟨a1, a4⟩ := buffer_drop crypto _ (SumCodec3.codec1 codec) b src h2
    (fun d hd => (hs d hd).1)
  obtain ⟨a2, a5⟩ := buffer_drop crypto _ (SumCodec3.codec2 codec) b src h2
    (fun d hd => (hs d hd).2.1)
  obtain ⟨a3, a6⟩ := buffer_keep crypto _ (SumCodec3.codec3 codec) b src h2
    (fun d hd => (hs d hd).2.2)
  exact ⟨a1, a2, a3, a4, a5, a6, buffer_decodes crypto _ codec b src h2
      (fun d hd => Or.inr (Or.inr (hs d hd).2.2))⟩

theorem buffer_projection3_shared {M1 M2 M3 : Type} [DecidableEq M1]
    [DecidableEq M2] [DecidableEq M3]
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (b : Buffer)
    (src : Nat) (h1 : Codec.Invertible codec)
    (h2 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec3.codec3 codec) b) :
    NetworkAbstraction.signedFilter (SumCodec3.codec1 codec)
      (Network.sealShares b src) = ∅ ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec2 codec)
      (Network.sealShares b src) = ∅ ∧
    NetworkAbstraction.signedFilter (SumCodec3.codec3 codec)
      (Network.sealShares b src) = Network.sealShares b src := by
  have hs := fun data => (projection_tag_separate codec data h1).2.2
  exact ⟨buffer_drop_shared _ (SumCodec3.codec1 codec) b src h2
      (fun d hd => (hs d hd).1),
    buffer_drop_shared _ (SumCodec3.codec2 codec) b src h2
      (fun d hd => (hs d hd).2.1),
    buffer_keep_shared _ (SumCodec3.codec3 codec) b src h2
      (fun d hd => (hs d hd).2.2)⟩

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

theorem invert_concatState3 {AS1 AS2 AS3 AN1 AN2 AN3 : Type}
    (s1 : ProofBuilder.AbstractState AS1 AN1)
    (s2 : ProofBuilder.AbstractState AS2 AN2)
    (s3 : ProofBuilder.AbstractState AS3 AN3)
    (h1 : s1.nodes.length = s2.nodes.length)
    (h2 : s1.nodes.length = s3.nodes.length)
    (h3 : ProofBuilder.honestNodes s1.nodes = ProofBuilder.honestNodes s2.nodes)
    (h4 : ProofBuilder.honestNodes s1.nodes =
        ProofBuilder.honestNodes s3.nodes) :
    AbstractProtocol3.state1 (concatState3 s1 s2 s3) = s1 ∧
    AbstractProtocol3.state2 (concatState3 s1 s2 s3) = s2 ∧
    AbstractProtocol3.state3 (concatState3 s1 s2 s3) = s3 := by
  obtain ⟨ex1, no1⟩ := s1
  obtain ⟨ex2, no2⟩ := s2
  obtain ⟨ex3, no3⟩ := s3
  simp only at h1 h2 h3 h4
  rw [ProofBuilder.honestNodes_eq_map, ProofBuilder.honestNodes_eq_map] at h3 h4
  obtain ⟨e1, e2, e3⟩ := invert_concatNodes3 no1 no2 no3 h1 h2 h3 h4
  simp only [AbstractProtocol3.state1, AbstractProtocol3.state2,
    AbstractProtocol3.state3, concatState3, e1, e2, e3, and_self]

theorem crossInvar_invert
    {N1 N2 N3 M1 M2 M3 AS1 AS2 AS3 AN1 AN2 AN3 Q1 Q2 Q3 NN : Type}
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cst : Network.State ((N1 × N2) × N3))
    (s1 : ProofBuilder.AbstractState AS1 AN1)
    (s2 : ProofBuilder.AbstractState AS2 AN2)
    (s3 : ProofBuilder.AbstractState AS3 AN3)
    (qy1 : ProofBuilder.AbstractState AS1 AN1 → NodeID → Event → Q1 → Prop)
    (qy2 : ProofBuilder.AbstractState AS2 AN2 → NodeID → Event → Q2 → Prop)
    (qy3 : ProofBuilder.AbstractState AS3 AN3 → NodeID → Event → Q3 → Prop)
    (if1 : ProofBuilder.Interface N1 M1 Q1)
    (if2 : ProofBuilder.Interface N2 M2 Q2)
    (if3 : ProofBuilder.Interface N3 M3 Q3)
    (h6 : ProofBuilder.CrossInvar crypto qy1 if1 (SumCodec3.codec1 codec)
      (JoinNetwork3.projState1 codec cst) s1)
    (h7 : ProofBuilder.CrossInvar crypto qy2 if2 (SumCodec3.codec2 codec)
      (JoinNetwork3.projState2 codec cst) s2)
    (h8 : ProofBuilder.CrossInvar crypto qy3 if3 (SumCodec3.codec3 codec)
      (JoinNetwork3.projState3 codec cst) s3) :
    AbstractProtocol3.state1 (concatState3 s1 s2 s3) = s1 ∧
    AbstractProtocol3.state2 (concatState3 s1 s2 s3) = s2 ∧
    AbstractProtocol3.state3 (concatState3 s1 s2 s3) = s3 ∧
    (concatState3 s1 s2 s3).nodes.length = cst.nodes.length ∧
    ProofBuilder.honestNodes (concatState3 s1 s2 s3).nodes =
      ProofBuilder.honestNodes cst.nodes := by
  obtain ⟨ph1, ph2, ph3, ah1, ah2, ah3⟩ :=
      JoinNetwork3.proj_nodes_honest cst.nodes
  obtain ⟨l1, hn1, -⟩ := h6
  obtain ⟨l2, hn2, -⟩ := h7
  obtain ⟨l3, hn3, -⟩ := h8
  simp only [JoinNetwork3.projState1, JoinNetwork3.projState2,
    JoinNetwork3.projState3, ← JoinNetwork3.projNodes1_spec,
      ← JoinNetwork3.projNodes2_spec,
    ← JoinNetwork3.projNodes3_spec, ah1, ah2, ah3] at l1 l2 l3 hn1 hn2 hn3
  obtain ⟨e1, e2, e3⟩ :=
    invert_concatState3 s1 s2 s3 (l1.symm.trans l2) (l1.symm.trans l3)
    (hn1.symm.trans hn2) (hn1.symm.trans hn3)
  refine ⟨e1, e2, e3, ?_, ?_⟩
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
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (cst : Network.State ((N1 × N2) × N3))
    (s1 : ProofBuilder.AbstractState S1.ExtraState S1.Node)
    (s2 : ProofBuilder.AbstractState S2.ExtraState S2.Node)
    (s3 : ProofBuilder.AbstractState S3.ExtraState S3.Node)
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params)
    (h6 : ProofBuilder.CrossInvar crypto
      (t1.spec.vx.Qyp crypto (SumCodec3.codec1 codec) (t1.priv crypto))
        (t1.prog.iface) (SumCodec3.codec1 codec)
      (JoinNetwork3.projState1 codec cst) s1)
    (h7 : ProofBuilder.CrossInvar crypto
      (t2.spec.vx.Qyp crypto (SumCodec3.codec2 codec) (t2.priv crypto))
        (t2.prog.iface) (SumCodec3.codec2 codec)
      (JoinNetwork3.projState2 codec cst) s2)
    (h8 : ProofBuilder.CrossInvar crypto
      (t3.spec.vx.Qyp crypto (SumCodec3.codec3 codec) (t3.priv crypto))
        (t3.prog.iface) (SumCodec3.codec3 codec)
      (JoinNetwork3.projState3 codec cst) s3) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    ProofBuilder.CrossInvar crypto (vx.Qyp crypto codec (tt.priv crypto))
        (tt.prog.iface) codec cst
      (concatState3 s1 s2 s3) := by
  obtain ⟨i1, i2, i3, p1, p2, p3, o1, o2, o3⟩ :=
    component_okFor t1 t2 t3 crypto codec params h1 h2 h3 h4 h5
  obtain ⟨⟨sy1, tr1⟩, qe1, qv1, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨⟨sy2, tr2⟩, qe2, qv2, -⟩ := o2 ⟨p2, i2⟩
  obtain ⟨⟨sy3, tr3⟩, qe3, qv3, -⟩ := o3 ⟨p3, i3⟩
  obtain ⟨ph1, ph2, ph3, ah1, ah2, ah3⟩ :=
      JoinNetwork3.proj_nodes_honest cst.nodes
  obtain ⟨l1, hn1, if1⟩ := h6
  obtain ⟨l2, hn2, if2⟩ := h7
  obtain ⟨l3, hn3, if3⟩ := h8
  simp only [JoinNetwork3.projState1, JoinNetwork3.projState2,
    JoinNetwork3.projState3, ← JoinNetwork3.projNodes1_spec,
      ← JoinNetwork3.projNodes2_spec,
    ← JoinNetwork3.projNodes3_spec, ah1, ah2, ah3] at l1 l2 l3 hn1 hn2 hn3
  obtain ⟨e1, e2, e3⟩ :=
    invert_concatState3 s1 s2 s3 (l1.symm.trans l2) (l1.symm.trans l3)
    (hn1.symm.trans hn2) (hn1.symm.trans hn3)
  have hl : (concatNodes3 s1.nodes s2.nodes s3.nodes).length =
      cst.nodes.length := by
    rw [concatNodes3_length _ _ _ (by omega) (by omega)]
    omega
  intro tt vx
  refine ⟨?_, ?_, ?_⟩
  · exact hl.symm
  · have := congrArg (fun s => ProofBuilder.honestNodes s.nodes) e1
    simp only [AbstractProtocol3.state1, nodes1_honest] at this
    rw [hn1, ← this]
  · intro id evt hid
    simp only [tt, vx, treeFrom3, ProgramBuilderSum3.fold3,
      ProgramBuilderSum3.interface3,
      AbstractProtocol3.spec, AbstractProtocol3.QueryOk,
      treeFrom3Priv, e1, e2, e3, Network.procedures]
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
        Network.procedures] at a1 a2 a3
    have q1 :=
      qe1 (cst.nodes[id]!.get hid.2).1.1 evt (Network.honestNodes cst.nodes)
      cst.sched.signed cst.sched.shared
    have q2 :=
      qe2 (cst.nodes[id]!.get hid.2).1.2 evt (Network.honestNodes cst.nodes)
      cst.sched.signed cst.sched.shared
    have q3 :=
      qe3 (cst.nodes[id]!.get hid.2).2 evt (Network.honestNodes cst.nodes)
      cst.sched.signed cst.sched.shared
    simp only [ProofBuilder.QueryEquivalenceAt, Network.procedures] at q1 q2 q3
    exact ⟨(qv1 _ _ _ _ _ q1).2 a1, (qv2 _ _ _ _ _ q2).2 a2,
        (qv3 _ _ _ _ _ q3).2 a3⟩

theorem composition3_refines_wellFounded
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    Order.WellFounded
      ((treeFrom3 t1 t2 t3).ref crypto addr params codec).Less := by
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
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (cst : Network.State ((N1 × N2) × N3))
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec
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
  obtain ⟨⟨hsg, hsh, hpe⟩, hnodes⟩ := hinit
  have hsg' : cst.sched.signed = ∅ := Finset.card_eq_zero.1 hsg
  have hsh' : cst.sched.shared = ∅ := Finset.card_eq_zero.1 hsh
  have hpe' : cst.sched.pendingm = ∅ := Finset.card_eq_zero.1 hpe
  obtain ⟨n1, n2, n3⟩ :=
      initNodes_project t1.prog.init t2.prog.init t3.prog.init params
  have hI1 : Network.Init t1.prog.init (params1 params)
      (JoinNetwork3.projState1 codec cst) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp [JoinNetwork3.projState1, JoinNetwork3.scheduleFor, hsg',
        NetworkAbstraction.signedFilter]
    · simp [JoinNetwork3.projState1, JoinNetwork3.scheduleFor, hsh',
        NetworkAbstraction.signedFilter]
    · simp [JoinNetwork3.projState1, JoinNetwork3.scheduleFor, hpe',
          JoinNetwork3.pendingFor]
    · simp only [JoinNetwork3.projState1]
      rw [← n1, hnodes]
      rfl
  have hI2 : Network.Init t2.prog.init (params2 params)
      (JoinNetwork3.projState2 codec cst) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp [JoinNetwork3.projState2, JoinNetwork3.scheduleFor, hsg',
        NetworkAbstraction.signedFilter]
    · simp [JoinNetwork3.projState2, JoinNetwork3.scheduleFor, hsh',
        NetworkAbstraction.signedFilter]
    · simp [JoinNetwork3.projState2, JoinNetwork3.scheduleFor, hpe',
          JoinNetwork3.pendingFor]
    · simp only [JoinNetwork3.projState2]
      rw [← n2, hnodes]
      rfl
  have hI3 : Network.Init t3.prog.init (params3 params)
      (JoinNetwork3.projState3 codec cst) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp [JoinNetwork3.projState3, JoinNetwork3.scheduleFor, hsg',
        NetworkAbstraction.signedFilter]
    · simp [JoinNetwork3.projState3, JoinNetwork3.scheduleFor, hsh',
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
  obtain ⟨e1, e2, e3, -, hh⟩ :=
    crossInvar_invert crypto codec cst _ _ _ _ _ _ _ _ _ x1 x2 x3
  refine ⟨⟨v1, v2, v3, x1, x2, x3, ?_⟩, ?_⟩
  · intro evt he
    rw [hpe'] at he
    simp at he
  · refine ⟨?_, ?_⟩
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
    exact ⟨a1.2, a2.2, a3.2⟩

theorem event_agree {M1 M2 M3 C1 C2 C3 NN : Type} (crypto : Cryptosystem NN)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctr : Network.Transition (JoinProgram3.X3 C1 C2 C3) NN)
    (h : match ctr with | .local_ .. => True | _ => False) :
    ProgramBuilderSum3.eventFor codec.dec 1
      (Network.transitionEvent crypto ctr) =
      Network.transitionEvent crypto (AbstractProtocol3.lockstep1 codec ctr) ∧
    ProgramBuilderSum3.eventFor codec.dec 2
      (Network.transitionEvent crypto ctr) =
      Network.transitionEvent crypto (AbstractProtocol3.lockstep2 codec ctr) ∧
    ProgramBuilderSum3.eventFor codec.dec 3
      (Network.transitionEvent crypto ctr) = Network.transitionEvent crypto
        (AbstractProtocol3.lockstep3 codec ctr) := by
  rcases ctr with g | ⟨dest, ctx, l⟩
  · exact absurd h id
  rcases l with _ | ⟨src, msg, presigs⟩
  · simp [ProgramBuilderSum3.eventFor, Network.transitionEvent,
      AbstractProtocol3.lockstep1,
      AbstractProtocol3.lockstep2, AbstractProtocol3.lockstep3]
  · simp only [ProgramBuilderSum3.eventFor, Network.transitionEvent,
      AbstractProtocol3.lockstep1,
      AbstractProtocol3.lockstep2, AbstractProtocol3.lockstep3]
    rcases hd : codec.dec msg with _ | (v | v | v) <;>
      simp [_root_.ProgramBuilderSum3.tagOf]

theorem transitionOk_agree {N1 N2 N3 M1 M2 M3 C1 C2 C3 NN : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cst : Network.State ((N1 × N2) × N3))
    (ctr : Network.Transition (JoinProgram3.X3 C1 C2 C3) NN)
    (h : match ctr with | .local_ .. => True | _ => False) :
    (Network.TransitionOk cst ctr ↔
      Network.TransitionOk (JoinNetwork3.projState1 codec cst)
        (AbstractProtocol3.lockstep1 codec ctr)) ∧
    (Network.TransitionOk cst ctr ↔
      Network.TransitionOk (JoinNetwork3.projState2 codec cst)
        (AbstractProtocol3.lockstep2 codec ctr)) ∧
    (Network.TransitionOk cst ctr ↔
      Network.TransitionOk (JoinNetwork3.projState3 codec cst)
        (AbstractProtocol3.lockstep3 codec ctr)) ∧
    (match ctr with
     | .local_ dest _ _ => Network.TransitionOk cst ctr →
         cst.nodes[dest]!.isSome
     | _ => True) := by
  rcases ctr with g | ⟨dest, ctx, l⟩
  · exact absurd h id
  have k : ∀ (P : Prop),
      (dest < cst.nodes.length → (P ↔ (cst.nodes[dest]!).isSome = true)) →
      ((dest < cst.nodes.length ∧ (cst.nodes[dest]!).isSome = true) ↔
      (dest < cst.nodes.length ∧ P)) := by
    intro P hP
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, (hP a).2 b⟩
    · rintro ⟨a, b⟩; exact ⟨a, (hP a).1 b⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := k (((JoinNetwork3.projNodes1 cst.nodes)[dest]!).isSome = true)
      (fun hd => by rw [projNodes1_bang _ _ hd, Option.isSome_map])
    rcases l with _ | ⟨src, msg, presigs⟩ <;>
      simp only [Network.TransitionOk, AbstractProtocol3.lockstep1,
                              JoinNetwork3.projState1,
        JoinNetwork3.scheduleFor, ← JoinNetwork3.projNodes1_spec] at this ⊢
    · exact this
    · rcases hd : codec.dec msg with _ | (v | v | v) <;> exact this
  · have := k (((JoinNetwork3.projNodes2 cst.nodes)[dest]!).isSome = true)
      (fun hd => by rw [projNodes2_bang _ _ hd, Option.isSome_map])
    rcases l with _ | ⟨src, msg, presigs⟩ <;>
      simp only [Network.TransitionOk, AbstractProtocol3.lockstep2,
                              JoinNetwork3.projState2,
        JoinNetwork3.scheduleFor, ← JoinNetwork3.projNodes2_spec] at this ⊢
    · exact this
    · rcases hd : codec.dec msg with _ | (v | v | v) <;> exact this
  · have := k (((JoinNetwork3.projNodes3 cst.nodes)[dest]!).isSome = true)
      (fun hd => by rw [projNodes3_bang _ _ hd, Option.isSome_map])
    rcases l with _ | ⟨src, msg, presigs⟩ <;>
      simp only [Network.TransitionOk, AbstractProtocol3.lockstep3,
                              JoinNetwork3.projState3,
        JoinNetwork3.scheduleFor, ← JoinNetwork3.projNodes3_spec] at this ⊢
    · exact this
    · rcases hd : codec.dec msg with _ | (v | v | v) <;> exact this
  · intro hok
    exact hok.2

theorem mem_pendingFor {M : Type} (c : Codec.Bytes M)
    (p : Finset Network.MessageEvent) (e : Network.MessageEvent) :
    e ∈ JoinNetwork3.pendingFor c p ↔ e ∈ p ∧ (c.dec e.msg).isSome := by
  simp only [JoinNetwork3.pendingFor, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e', ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨e, ⟨h1, h2⟩, rfl⟩

theorem pendingFor_remove_absent {M : Type} (c : Codec.Bytes M)
    (p : Finset Network.MessageEvent)
    (e : Network.MessageEvent) (h : (c.dec e.msg) = none) :
    JoinNetwork3.pendingFor c p \ {e} = JoinNetwork3.pendingFor c p := by
  rw [Finset.sdiff_singleton_eq_erase]
  apply Finset.erase_eq_of_notMem
  rw [mem_pendingFor]
  simp [h]

theorem schedHandle_project {N1 N2 N3 M1 M2 M3 C1 C2 C3 NN : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cst : Network.State ((N1 × N2) × N3))
    (ctr : Network.Transition (JoinProgram3.X3 C1 C2 C3) NN)
    (h : match ctr with | .local_ .. => True | _ => False) :
    JoinNetwork3.scheduleFor (SumCodec3.codec1 codec)
      (Network.schedHandle cst.sched ctr) = Network.schedHandle
        (JoinNetwork3.scheduleFor (SumCodec3.codec1 codec) cst.sched)
        (AbstractProtocol3.lockstep1 codec ctr) ∧
    JoinNetwork3.scheduleFor (SumCodec3.codec2 codec)
      (Network.schedHandle cst.sched ctr) = Network.schedHandle
        (JoinNetwork3.scheduleFor (SumCodec3.codec2 codec) cst.sched)
        (AbstractProtocol3.lockstep2 codec ctr) ∧
    JoinNetwork3.scheduleFor (SumCodec3.codec3 codec)
      (Network.schedHandle cst.sched ctr) = Network.schedHandle
        (JoinNetwork3.scheduleFor (SumCodec3.codec3 codec) cst.sched)
        (AbstractProtocol3.lockstep3 codec ctr) := by
  rcases ctr with g | ⟨dest, ctx, l⟩
  · exact absurd h id
  rcases l with _ | ⟨src, msg, presigs⟩
  · simp [Network.schedHandle, AbstractProtocol3.lockstep1,
      AbstractProtocol3.lockstep2, AbstractProtocol3.lockstep3]
  · refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Network.schedHandle, AbstractProtocol3.lockstep1,
      AbstractProtocol3.lockstep2,
      AbstractProtocol3.lockstep3, JoinNetwork3.scheduleFor,
        JoinNetwork3.pendingFor_remove] <;>
    rcases hd : codec.dec msg with _ | (v | v | v) <;>
    simp only [ite_true, ite_false, Bool.false_eq_true] <;>
    rw [pendingFor_remove_absent] <;>
    simp [SumCodec3.codec1, SumCodec3.codec2, SumCodec3.codec3,
      AbstractProtocol3.decode1,
      AbstractProtocol3.decode2, AbstractProtocol3.decode3, hd]

theorem schedTransmit_project {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {M1 M2 M3 : Type} [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (sched : Network.Schedule)
    (b1 : Buffer) (b2 : Buffer) (b3 : Buffer)
    (src : Nat) (h1 : Codec.Invertible codec)
    (h2 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec3.codec1 codec) b1)
    (h3 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec3.codec2 codec) b2)
    (h4 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec3.codec3 codec) b3) :
    JoinNetwork3.scheduleFor (SumCodec3.codec1 codec)
        (Network.schedTransmit crypto addr sched (b1 ∪ b2 ∪ b3) src) =
          Network.schedTransmit crypto
        addr (JoinNetwork3.scheduleFor (SumCodec3.codec1 codec) sched) b1 src ∧
    JoinNetwork3.scheduleFor (SumCodec3.codec2 codec)
        (Network.schedTransmit crypto addr sched (b1 ∪ b2 ∪ b3) src) =
          Network.schedTransmit crypto
        addr (JoinNetwork3.scheduleFor (SumCodec3.codec2 codec) sched) b2 src ∧
    JoinNetwork3.scheduleFor (SumCodec3.codec3 codec)
        (Network.schedTransmit crypto addr sched (b1 ∪ b2 ∪ b3) src) =
          Network.schedTransmit crypto
        addr (JoinNetwork3.scheduleFor (SumCodec3.codec3 codec) sched) b3
          src := by
  obtain ⟨a11, a12, a13, a14, a15, a16, -⟩ :=
      buffer_projection1 crypto (addr := addr) codec b1 src h1 h2
  obtain ⟨a21, a22, a23, a24, a25, a26, -⟩ :=
      buffer_projection2 crypto (addr := addr) codec b2 src h1 h3
  obtain ⟨a31, a32, a33, a34, a35, a36, -⟩ :=
      buffer_projection3 crypto (addr := addr) codec b3 src h1 h4
  obtain ⟨s11, s12, s13⟩ := buffer_projection1_shared codec b1 src h1 h2
  obtain ⟨s21, s22, s23⟩ := buffer_projection2_shared codec b2 src h1 h3
  obtain ⟨s31, s32, s33⟩ := buffer_projection3_shared codec b3 src h1 h4
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [Network.schedTransmit, sealMessages_union, sealShares_union,
    transmitMessages_union] <;>
  simp only [JoinNetwork3.scheduleFor, signedFilter_union,
    JoinNetwork3.pendingFor_union, Finset.union_empty, Finset.empty_union, *]

theorem step_commute_global
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3} (t1 : ProofBuilder.Tree N1 NN O1 S1)
    (t2 : ProofBuilder.Tree N2 NN O2 S2) (t3 : ProofBuilder.Tree N3 NN O3 S3)
    (crypto : Cryptosystem NN) {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cst : Network.State ((N1 × N2) × N3))
    (ctr : Network.Transition (JoinProgram3.X3 S1.Context S2.Context S3.Context)
        NN) (h1 : Network.Handler N1 S1.Context NN)
    (h2 : Network.Handler N2 S2.Context NN)
    (h3 : Network.Handler N3 S3.Context NN)
    (H : Network.Handler ((N1 × N2) × N3)
        (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN)
    (hg : match ctr with | .global _ => True | _ => False)
    (hok : Network.TransitionOk cst ctr) :
    Network.TransitionOk (JoinNetwork3.projState1 codec cst)
      (AbstractProtocol3.lockstep1 codec ctr) ∧
    Network.TransitionOk (JoinNetwork3.projState2 codec cst)
      (AbstractProtocol3.lockstep2 codec ctr) ∧
    Network.TransitionOk (JoinNetwork3.projState3 codec cst)
      (AbstractProtocol3.lockstep3 codec ctr) ∧
    JoinNetwork3.projState1 codec (Network.nextState crypto addr H cst ctr) =
      Network.nextState crypto addr h1 (JoinNetwork3.projState1 codec cst)
        (AbstractProtocol3.lockstep1 codec ctr) ∧
    JoinNetwork3.projState2 codec (Network.nextState crypto addr H cst ctr) =
      Network.nextState crypto addr h2 (JoinNetwork3.projState2 codec cst)
        (AbstractProtocol3.lockstep2 codec ctr) ∧
    JoinNetwork3.projState3 codec (Network.nextState crypto addr H cst ctr) =
      Network.nextState crypto addr h3 (JoinNetwork3.projState3 codec cst)
        (AbstractProtocol3.lockstep3 codec ctr) ∧
    (Network.nextState crypto addr H cst ctr).sched.pendingm =
      cst.sched.pendingm := by
  rcases ctr with g | ⟨dest, ctx, l⟩
  swap
  · exact absurd hg id
  rcases g
  refine ⟨trivial, trivial, trivial, ?_⟩
  simp [Network.nextState, Network.TransitionOk, AbstractProtocol3.lockstep1,
    AbstractProtocol3.lockstep2, AbstractProtocol3.lockstep3]

theorem nextState_ctx_insensitive {N C NN : Type}
    (crypto : Cryptosystem NN) {addr : Network.Addresses crypto.members}
    (h : Network.Handler N C NN)
    (st : Network.State N) (tr : Network.Transition C NN)
    (tr' : Network.Transition C NN)
    (h1 : (match tr with | .local_ .. => True | _ => False) ∧
      (match tr' with | .local_ .. => True | _ => False))
    (h2 : match tr,
        tr' with | .local_ d _ _, .local_ d' _ _ => d = d' | _, _ => False)
    (h3 : match tr,
        tr' with | .local_ _ _ l, .local_ _ _ l' => l = l' | _, _ => False)
    (h4 : ¬ Network.TransitionOk st tr) :
    ¬ Network.TransitionOk st tr' ∧
    Network.nextState crypto addr h st tr =
      Network.nextState crypto addr h st tr' := by
  rcases tr with g | ⟨d, c, l⟩
  · exact absurd h1.1 id
  rcases tr' with g' | ⟨d', c', l'⟩
  · exact absurd h1.2 id
  simp only at h2 h3
  subst h2 h3
  have e : ¬ Network.TransitionOk st
      (Network.Transition.local_ d c' l : Network.Transition C NN) := h4
  refine ⟨e, ?_⟩
  simp only [Network.nextState, h4, e, not_false_eq_true, dite_true]
  rcases l <;> rfl

theorem nextState_not_ok_local {N C NN : Type} (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
    (h : Network.Handler N C NN) (st : Network.State N)
    (tr : Network.Transition C NN)
    (hl : match tr with | .local_ .. => True | _ => False)
    (hn : ¬ Network.TransitionOk st tr) :
    Network.nextState crypto addr h st tr =
      { st with sched := Network.schedHandle st.sched tr } := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact absurd hl id
  simp only [Network.nextState, hn, not_false_eq_true, dite_true]
  rcases l <;> rfl

theorem lockstep_local {NN M1 M2 M3 C1 C2 C3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (dest : Nat)
    (ctx : JoinProgram3.X3 C1 C2 C3) (l : Network.LocalTransition NN) :
    (∃ l1, AbstractProtocol3.lockstep1 codec (.local_ dest ctx l) =
        .local_ dest ctx.pp l1) ∧
    (∃ l2, AbstractProtocol3.lockstep2 codec (.local_ dest ctx l) =
        .local_ dest ctx.p l2) ∧
    (∃ l3, AbstractProtocol3.lockstep3 codec (.local_ dest ctx l) = .local_ dest
        ctx.c l3) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  rcases l with _ | ⟨src, msg, presigs⟩ <;>
  simp only [AbstractProtocol3.lockstep1, AbstractProtocol3.lockstep2,
    AbstractProtocol3.lockstep3] <;>
  first
  | exact ⟨_, rfl⟩
  | (split <;> exact ⟨_, rfl⟩)

theorem handle3_eq {N1 N2 N3 M1 M2 M3 C1 C2 C3 : Type}
    (handle1 : Codec.Bytes M1 →
      Async.Runtime.Handler N1 Buffer C1 LazySignature)
    (handle2 : Codec.Bytes M2 →
      Async.Runtime.Handler N2 Buffer C2 LazySignature)
    (handle3 : Codec.Bytes M3 →
      Async.Runtime.Handler N3 Buffer C3 LazySignature)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (node : (N1 × N2) × N3)
    (input : Async.Runtime.Input Buffer (JoinProgram3.X3 C1 C2 C3)
      LazySignature) :
        (ProgramBuilderSum3.handle3 handle1 handle2 handle3 codec) node input =
      let r1 := (handle1 (SumCodec3.codec1 codec)) node.1.1
        { sys := input.sys, env := input.env, ctx := input.ctx.pp,
          evt := ProgramBuilderSum3.eventFor codec.dec 1 input.evt }
      let r2 := (handle2 (SumCodec3.codec2 codec)) node.1.2
        { sys := input.sys, env := r1.2, ctx := input.ctx.p,
          evt := ProgramBuilderSum3.eventFor codec.dec 2 input.evt }
      let r3 := (handle3 (SumCodec3.codec3 codec)) node.2
        { sys := input.sys, env := r2.2, ctx := input.ctx.c,
          evt := ProgramBuilderSum3.eventFor codec.dec 3 input.evt }
      (((r1.1, r2.1), r3.1), r3.2) := by
  rfl

theorem step_commute_local
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (cst : Network.State ((N1 × N2) × N3))
    (ctr : Network.Transition (JoinProgram3.X3 S1.Context S2.Context S3.Context)
        NN) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params)
    (h6 : match ctr with | .local_ .. => True | _ => False)
    (h7 : ∀ evt, evt ∈ cst.sched.pendingm → (codec.dec evt.msg).isSome) :
    (let tt := treeFrom3 t1 t2 t3
     let H := tt.prog.handle codec
     let cst'' := Network.nextState crypto addr H cst ctr
     ∀ evt, evt ∈ cst''.sched.pendingm → (codec.dec evt.msg).isSome) ∧
    (let tt := treeFrom3 t1 t2 t3
     let H := tt.prog.handle codec
     let h1 := t1.prog.handle (SumCodec3.codec1 codec)
     let h2 := t2.prog.handle (SumCodec3.codec2 codec)
     let h3 := t3.prog.handle (SumCodec3.codec3 codec)
     let cst' := Network.nextState crypto addr H cst ctr
     JoinNetwork3.projState1 codec cst' =
       Network.nextState crypto addr h1 (JoinNetwork3.projState1 codec cst)
         (AbstractProtocol3.lockstep1 codec ctr) ∧
     JoinNetwork3.projState2 codec cst' =
       Network.nextState crypto addr h2 (JoinNetwork3.projState2 codec cst)
         (AbstractProtocol3.lockstep2 codec ctr) ∧
     JoinNetwork3.projState3 codec cst' =
       Network.nextState crypto addr h3 (JoinNetwork3.projState3 codec cst)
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
  by_cases hok : Network.TransitionOk cst (.local_ dest ctx l)
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hok.2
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
    have shd1 :
        (JoinNetwork3.scheduleFor (SumCodec3.codec1 codec) cst.sched).shared =
        NetworkAbstraction.signedFilter (SumCodec3.codec1 codec)
          cst.sched.shared := rfl
    have shd2 :
        (JoinNetwork3.scheduleFor (SumCodec3.codec2 codec) cst.sched).shared =
        NetworkAbstraction.signedFilter (SumCodec3.codec2 codec)
          cst.sched.shared := rfl
    have shd3 :
        (JoinNetwork3.scheduleFor (SumCodec3.codec3 codec) cst.sched).shared =
        NetworkAbstraction.signedFilter (SumCodec3.codec3 codec)
          cst.sched.shared := rfl
    simp only [JoinNetwork2Implementation.localInput, JoinNetwork3.projState1,
      JoinNetwork3.projState2, JoinNetwork3.projState3, ph1, ph2, ph3, sg1,
        sg2, sg3, shd1, shd2, shd3, ← ev1, ← ev2, ← ev3, treeFrom3,
        ProgramBuilderSum3.fold3, handle3_eq]
    generalize Network.transitionEvent crypto
        (Network.Transition.local_ dest ctx l) = E
    obtain ⟨-, b1, c1, -⟩ :=
      handle_canonical ((t1.prog.handle (SumCodec3.codec1 codec)))
      crypto _ _
      n.1.1 ctx.pp ctx.pp (ProgramBuilderSum3.eventFor codec.dec 1 E)
      (Network.honestNodes cst.nodes) cst.sched.signed _ cst.sched.shared _ ∅
        v1 (signedFilter_idem _ _) (signedFilter_idem _ _)
    obtain ⟨a2, -, -, -⟩ :=
      handle_canonical ((t2.prog.handle (SumCodec3.codec2 codec)))
      crypto _ _
      n.1.2 ctx.p ctx.p (ProgramBuilderSum3.eventFor codec.dec 2 E)
      (Network.honestNodes cst.nodes) cst.sched.signed cst.sched.signed
      cst.sched.shared cst.sched.shared
      ((t1.prog.handle (SumCodec3.codec1 codec)) n.1.1
        { sys := Network.procedures crypto (Network.honestNodes cst.nodes)
            cst.sched.signed cst.sched.shared,
          env := ∅, ctx := ctx.pp, evt :=
            ProgramBuilderSum3.eventFor codec.dec 1 E }).2 v2 rfl rfl
    obtain ⟨-, b2, c2, -⟩ :=
      handle_canonical ((t2.prog.handle (SumCodec3.codec2 codec)))
      crypto _ _
      n.1.2 ctx.p ctx.p (ProgramBuilderSum3.eventFor codec.dec 2 E)
      (Network.honestNodes cst.nodes) cst.sched.signed _ cst.sched.shared _ ∅
        v2 (signedFilter_idem _ _) (signedFilter_idem _ _)
    obtain ⟨a3, -, -, -⟩ :=
      handle_canonical ((t3.prog.handle (SumCodec3.codec3 codec)))
      crypto _ _
      n.2 ctx.c ctx.c (ProgramBuilderSum3.eventFor codec.dec 3 E)
      (Network.honestNodes cst.nodes) cst.sched.signed cst.sched.signed
      cst.sched.shared cst.sched.shared
      (((t1.prog.handle (SumCodec3.codec1 codec)) n.1.1
         { sys := Network.procedures crypto (Network.honestNodes cst.nodes)
             cst.sched.signed cst.sched.shared,
           env := ∅, ctx := ctx.pp, evt :=
             ProgramBuilderSum3.eventFor codec.dec 1 E }).2 ∪
        ((t2.prog.handle (SumCodec3.codec2 codec)) n.1.2
          { sys := Network.procedures crypto (Network.honestNodes cst.nodes)
              cst.sched.signed cst.sched.shared,
            env := ∅, ctx := ctx.p, evt :=
              ProgramBuilderSum3.eventFor codec.dec 2 E }).2) v3 rfl rfl
    obtain ⟨-, b3, c3, -⟩ :=
      handle_canonical ((t3.prog.handle (SumCodec3.codec3 codec)))
      crypto _ _
      n.2 ctx.c ctx.c (ProgramBuilderSum3.eventFor codec.dec 3 E)
      (Network.honestNodes cst.nodes) cst.sched.signed _ cst.sched.shared _ ∅
        v3 (signedFilter_idem _ _) (signedFilter_idem _ _)
    rw [b1, b2, b3, a2]
    simp only
    rw [a3]
    simp only [Finset.empty_union]
    generalize ((t1.prog.handle (SumCodec3.codec1 codec)) n.1.1
        { sys := Network.procedures crypto (Network.honestNodes cst.nodes)
            cst.sched.signed cst.sched.shared,
          env := ∅, ctx := ctx.pp, evt :=
            ProgramBuilderSum3.eventFor codec.dec 1 E }) = X1
      at c1 ⊢
    generalize ((t2.prog.handle (SumCodec3.codec2 codec)) n.1.2
        { sys := Network.procedures crypto (Network.honestNodes cst.nodes)
            cst.sched.signed cst.sched.shared,
          env := ∅, ctx := ctx.p, evt :=
            ProgramBuilderSum3.eventFor codec.dec 2 E }) = X2
      at c2 ⊢
    generalize ((t3.prog.handle (SumCodec3.codec3 codec)) n.2
        { sys := Network.procedures crypto (Network.honestNodes cst.nodes)
            cst.sched.signed cst.sched.shared,
          env := ∅, ctx := ctx.c, evt :=
            ProgramBuilderSum3.eventFor codec.dec 3 E }) = X3
      at c3 ⊢
    obtain ⟨u1, u2, u3⟩ :=
        JoinNetwork3.proj_nodes_update cst.nodes dest ((X1.1, X2.1), X3.1) hd
    obtain ⟨s1, s2, s3⟩ := schedTransmit_project crypto (addr := addr) codec
      (Network.schedHandle cst.sched (Network.Transition.local_ dest ctx l))
        X1.2 X2.2 X3.2 dest h4
      c1 c2 c3
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro evt he
      simp only [Network.schedTransmit] at he
      rcases Finset.mem_union.1 he with he | he
      · exact h7 evt (schedHandle_pending_subset _ _ he)
      rw [transmitMessages_union, transmitMessages_union] at he
      rcases Finset.mem_union.1 he with he | he
      rcases Finset.mem_union.1 he with he | he
      · exact (buffer_projection1 crypto (addr := addr) codec X1.2 dest h4
          c1).2.2.2.2.2.2 evt he
      · exact (buffer_projection2 crypto (addr := addr) codec X2.2 dest h4
          c2).2.2.2.2.2.2 evt he
      · exact (buffer_projection3 crypto (addr := addr) codec X3.2 dest h4
          c3).2.2.2.2.2.2 evt he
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
    (ctx0 : JoinProgram3.X3 C1 C2 C3) (ex1 : ProofBuilder.AbstractState S1 N1 →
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
    (g : Network.GlobalTransition) (a1 : T1) (a2 : T2) (a3 : T3)
    (e1 : AbstractProtocol3.state1 (concatState3 s1 s2 s3) = s1)
    (e2 : AbstractProtocol3.state2 (concatState3 s1 s2 s3) = s2)
    (e3 : AbstractProtocol3.state3 (concatState3 s1 s2 s3) = s3) :
    ProofBuilder.next (AbstractProtocol3.extra codec ctx0 ex1 ex2 ex3)
        (AbstractProtocol3.node codec ctx0 nd1 nd2 nd3)
        (concatState3 s1 s2 s3) ⟨.global g, ⟨a1, a2, a3⟩⟩ = concatState3
        (ProofBuilder.next ex1 nd1 s1 ⟨.global g, a1⟩)
        (ProofBuilder.next ex2 nd2 s2 ⟨.global g, a2⟩)
        (ProofBuilder.next ex3 nd3 s3 ⟨.global g, a3⟩) := by
  rcases g
  simp [ProofBuilder.next]

theorem contextStep_parts3
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (cst : Network.State ((N1 × N2) × N3))
    (ctr : Network.Transition (JoinProgram3.X3 S1.Context S2.Context S3.Context)
        NN) (x1 : ProofBuilder.CrossInvar crypto
      (t1.spec.vx.Qyp crypto (SumCodec3.codec1 codec) (t1.priv crypto))
        (t1.prog.iface) (SumCodec3.codec1 codec)
        (JoinNetwork3.projState1 codec cst)
      ((t1.ref crypto addr (params1 params) (SumCodec3.codec1 codec)).st
        (JoinNetwork3.projState1 codec cst)))
    (x2 : ProofBuilder.CrossInvar crypto
      (t2.spec.vx.Qyp crypto (SumCodec3.codec2 codec) (t2.priv crypto))
        (t2.prog.iface) (SumCodec3.codec2 codec)
        (JoinNetwork3.projState2 codec cst)
      ((t2.ref crypto addr (params2 params) (SumCodec3.codec2 codec)).st
        (JoinNetwork3.projState2 codec cst)))
    (x3 : ProofBuilder.CrossInvar crypto
      (t3.spec.vx.Qyp crypto (SumCodec3.codec3 codec) (t3.priv crypto))
        (t3.prog.iface) (SumCodec3.codec3 codec)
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
      ctr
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
    crossInvar_invert crypto codec cst _ _ _ _ _ _ _ _ _ x1 x2 x3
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
    wtr]
  exact ⟨h1, h2, h3⟩

theorem composition3_refinesLocal_global
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (cst : Network.State ((N1 × N2) × N3))
    (ctr : Network.Transition (JoinProgram3.X3 S1.Context S2.Context S3.Context)
        NN) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params)
    (h6 : match ctr with | .global _ => True | _ => False) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec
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
  have hok : Network.TransitionOk cst
      (.global g : Network.Transition
        (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN) := trivial
  obtain ⟨ok1, ok2, ok3, e1, e2, e3, epend⟩ :=
    step_commute_global t1 t2 t3 crypto (addr := addr) codec cst
    (.global g) ((t1.prog.handle (SumCodec3.codec1 codec)))
    ((t2.prog.handle (SumCodec3.codec2 codec)))
    ((t3.prog.handle (SumCodec3.codec3 codec))) eprog.handle trivial hok
  have hl1 : AbstractProtocol3.lockstep1 codec
      (.global g : Network.Transition
          (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN) =
        .global g := rfl
  have hl2 : AbstractProtocol3.lockstep2 codec
      (.global g : Network.Transition
          (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN) =
        .global g := rfl
  have hl3 : AbstractProtocol3.lockstep3 codec
      (.global g : Network.Transition
          (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN) =
        .global g := rfl
  rw [hl1] at ok1 e1
  rw [hl2] at ok2 e2
  rw [hl3] at ok3 e3
  simp only [AbstractProtocol3.wrapTransition, hl1, hl2, hl3] at hcp1 hcp2 hcp3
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
    SimpleNetwork.spec, ProgramCodec.program,
      ProofBuilder.networkProgram, Network.next]
    at w1 w2 w3 y1 y2 y3 z1 z2 z3
  rw [← y1] at z1
  rw [← y2] at z2
  rw [← y3] at z3
  show eref.Invar (Network.nextState crypto addr eprog.handle cst _) ∧
    eref.st (Network.nextState crypto addr eprog.handle cst _) = _
  refine ⟨?_, ?_⟩
  · show _ ∧ _
    rw [e1, e2, e3]
    exact ⟨w1, w2, w3, z1, z2, z3, by rw [epend]; exact hp⟩
  · simp only [eref, tt, treeFrom3, treeFrom3Refinement,
      NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
      NetworkAbstraction.interpretTransition]
    rw [e1, e2, e3, y1, y2, y3]
    obtain ⟨ee1, ee2, ee3, -⟩ :=
      crossInvar_invert crypto codec cst _ _ _ _ _ _ _ _ _ x1 x2 x3
    apply Eq.symm
    exact next_global_concat crypto codec
      (⟨t1.spec.vx.ctx0, t2.spec.vx.ctx0, t3.spec.vx.ctx0⟩ :
        JoinProgram3.X3 S1.Context S2.Context S3.Context)
      (t1.spec.vx.extra' crypto (SumCodec3.codec1 codec) (t1.priv crypto))
      (t2.spec.vx.extra' crypto (SumCodec3.codec2 codec) (t2.priv crypto))
      (t3.spec.vx.extra' crypto (SumCodec3.codec3 codec) (t3.priv crypto))
      (t1.spec.vx.node' crypto (SumCodec3.codec1 codec) (t1.priv crypto))
      (t2.spec.vx.node' crypto (SumCodec3.codec2 codec) (t2.priv crypto))
      (t3.spec.vx.node' crypto (SumCodec3.codec3 codec) (t3.priv crypto)) _ _
        _ g
      ((t1.ref crypto addr (params1 params) (SumCodec3.codec1 codec)).tr
        (JoinNetwork3.projState1 codec cst) (.global g))
      ((t2.ref crypto addr (params2 params) (SumCodec3.codec2 codec)).tr
        (JoinNetwork3.projState2 codec cst) (.global g))
      ((t3.ref crypto addr (params3 params) (SumCodec3.codec3 codec)).tr
        (JoinNetwork3.projState3 codec cst) (.global g)) ee1 ee2 ee3

theorem next_local_concat
    {NN M1 M2 M3 C1 C2 C3 S1 S2 S3 N1 N2 N3 T1 T2 T3 : Type}
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (ctx0 : JoinProgram3.X3 C1 C2 C3) (ex1 : ProofBuilder.AbstractState S1 N1 →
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
    (l : Network.LocalTransition NN)
    (a1 : T1) (a2 : T2) (a3 : T3) (h1 : s1.nodes.length = s2.nodes.length)
    (h2 : s1.nodes.length = s3.nodes.length)
    (h3 : ProofBuilder.honestNodes s1.nodes = ProofBuilder.honestNodes s2.nodes)
    (h4 : ProofBuilder.honestNodes s1.nodes =
        ProofBuilder.honestNodes s3.nodes) :
    let st := concatState3 s1 s2 s3
    let w := AbstractProtocol3.wrapTransition ctx0 st (.local_ dest ctx l)
    ProofBuilder.next (AbstractProtocol3.extra codec ctx0 ex1 ex2 ex3)
          (AbstractProtocol3.node codec ctx0 nd1 nd2 nd3)
        st ⟨.local_ dest ctx l, ⟨a1, a2, a3⟩⟩ =
      concatState3 (ProofBuilder.next ex1 nd1 s1
          ⟨AbstractProtocol3.lockstep1 codec w, a1⟩)
        (ProofBuilder.next ex2 nd2 s2 ⟨AbstractProtocol3.lockstep2 codec w, a2⟩)
        (ProofBuilder.next ex3 nd3 s3
          ⟨AbstractProtocol3.lockstep3 codec w, a3⟩) := by
  intro st w
  obtain ⟨e1, e2, e3⟩ := invert_concatState3 s1 s2 s3 h1 h2 h3 h4
  obtain ⟨d, c, hw⟩ :
      ∃ d c, AbstractProtocol3.wrapTransition ctx0 st (.local_ dest ctx l) =
      (.local_ d c l : Network.Transition (JoinProgram3.X3 C1 C2 C3) NN) := by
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
    (cst : Network.State ((N1 × N2) × N3))
    (s1 : ProofBuilder.AbstractState AS1 AN1)
    (s2 : ProofBuilder.AbstractState AS2 AN2)
    (s3 : ProofBuilder.AbstractState AS3 AN3)
    (qy1 : ProofBuilder.AbstractState AS1 AN1 → NodeID → Event → Q1 → Prop)
    (qy2 : ProofBuilder.AbstractState AS2 AN2 → NodeID → Event → Q2 → Prop)
    (qy3 : ProofBuilder.AbstractState AS3 AN3 → NodeID → Event → Q3 → Prop)
    (if1 : ProofBuilder.Interface N1 M1 Q1)
    (if2 : ProofBuilder.Interface N2 M2 Q2)
    (if3 : ProofBuilder.Interface N3 M3 Q3)
    (h6 : ProofBuilder.CrossInvar crypto qy1 if1 (SumCodec3.codec1 codec)
      (JoinNetwork3.projState1 codec cst) s1)
    (h7 : ProofBuilder.CrossInvar crypto qy2 if2 (SumCodec3.codec2 codec)
      (JoinNetwork3.projState2 codec cst) s2)
    (h8 : ProofBuilder.CrossInvar crypto qy3 if3 (SumCodec3.codec3 codec)
      (JoinNetwork3.projState3 codec cst) s3) :
    s1.nodes.length = s2.nodes.length ∧ s1.nodes.length = s3.nodes.length ∧
    ProofBuilder.honestNodes s1.nodes = ProofBuilder.honestNodes s2.nodes ∧
    ProofBuilder.honestNodes s1.nodes = ProofBuilder.honestNodes s3.nodes := by
  obtain ⟨ph1, ph2, ph3, ah1, ah2, ah3⟩ :=
      JoinNetwork3.proj_nodes_honest cst.nodes
  obtain ⟨l1, hn1, -⟩ := h6
  obtain ⟨l2, hn2, -⟩ := h7
  obtain ⟨l3, hn3, -⟩ := h8
  simp only [JoinNetwork3.projState1, JoinNetwork3.projState2,
    JoinNetwork3.projState3, ← JoinNetwork3.projNodes1_spec,
      ← JoinNetwork3.projNodes2_spec,
    ← JoinNetwork3.projNodes3_spec, ah1, ah2, ah3] at l1 l2 l3 hn1 hn2 hn3
  exact ⟨l1.symm.trans l2, l1.symm.trans l3, hn1.symm.trans hn2,
    hn1.symm.trans hn3⟩

theorem lockstep_local_all {NN M1 M2 M3 C1 C2 C3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (dest : Nat)
    (l : Network.LocalTransition NN) : (∃ l1, ∀ ctx : JoinProgram3.X3 C1 C2 C3,
      AbstractProtocol3.lockstep1 codec (.local_ dest ctx l) =
        .local_ dest ctx.pp l1) ∧ (∃ l2, ∀ ctx : JoinProgram3.X3 C1 C2 C3,
      AbstractProtocol3.lockstep2 codec (.local_ dest ctx l) =
        .local_ dest ctx.p l2) ∧ (∃ l3, ∀ ctx : JoinProgram3.X3 C1 C2 C3,
      AbstractProtocol3.lockstep3 codec (.local_ dest ctx l) =
        .local_ dest ctx.c l3) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  rcases l with _ | ⟨src, msg, presigs⟩ <;>
  simp only [AbstractProtocol3.lockstep1, AbstractProtocol3.lockstep2,
    AbstractProtocol3.lockstep3] <;>
  first
  | exact ⟨_, fun _ => rfl⟩
  | (split <;> exact ⟨_, fun _ => rfl⟩)

theorem composition3_refinesLocal_local
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (cst : Network.State ((N1 × N2) × N3))
    (ctr : Network.Transition (JoinProgram3.X3 S1.Context S2.Context S3.Context)
        NN) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params)
    (h6 : match ctr with | .local_ .. => True | _ => False) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec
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
  obtain ⟨ag1, ag2, ag3, ag4⟩ :=
    crossInvar_agree crypto codec cst _ _ _ _ _ _ _ _ _ x1 x2 x3
  obtain ⟨-, -, -, cl, ch⟩ :=
    crossInvar_invert crypto codec cst _ _ _ _ _ _ _ _ _ x1 x2 x3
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
      (.local_ dest ctx l : Network.Transition
          (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN) =
      .local_ dest c l ∧
        (Network.TransitionOk cst (.local_ dest ctx l) → c = ctx) := by
    simp only [AbstractProtocol3.wrapTransition]
    split
    · exact ⟨_, rfl, fun _ => rfl⟩
    next hn =>
      refine ⟨_, rfl, fun hok => absurd ⟨?_, ?_⟩ hn⟩
      · rw [cl]; exact hok.1
      · rw [honestNodes_is_some _ _ ch dest (by rw [cl]; exact hok.1)]; exact
            hok.2
  have hw1 :
      Network.nextState crypto addr (t1.prog.handle (SumCodec3.codec1 codec))
      (JoinNetwork3.projState1 codec cst) (.local_ dest ctx.pp l1) =
      Network.nextState crypto addr (t1.prog.handle (SumCodec3.codec1 codec))
      (JoinNetwork3.projState1 codec cst) (.local_ dest c.pp l1) := by
    by_cases hok : Network.TransitionOk cst (.local_ dest ctx l)
    · rw [hcx hok]
    · exact (nextState_ctx_insensitive crypto _ _ _ _ ⟨trivial, trivial⟩ rfl rfl
        (fun h => hok (tok1.2 (by rw [hl1]; exact h)))).2
  have hw2 :
      Network.nextState crypto addr (t2.prog.handle (SumCodec3.codec2 codec))
      (JoinNetwork3.projState2 codec cst) (.local_ dest ctx.p l2) =
      Network.nextState crypto addr (t2.prog.handle (SumCodec3.codec2 codec))
      (JoinNetwork3.projState2 codec cst) (.local_ dest c.p l2) := by
    by_cases hok : Network.TransitionOk cst (.local_ dest ctx l)
    · rw [hcx hok]
    · exact (nextState_ctx_insensitive crypto _ _ _ _ ⟨trivial, trivial⟩ rfl rfl
        (fun h => hok (tok2.2 (by rw [hl2]; exact h)))).2
  have hw3 :
      Network.nextState crypto addr (t3.prog.handle (SumCodec3.codec3 codec))
      (JoinNetwork3.projState3 codec cst) (.local_ dest ctx.c l3) =
      Network.nextState crypto addr (t3.prog.handle (SumCodec3.codec3 codec))
      (JoinNetwork3.projState3 codec cst) (.local_ dest c.c l3) := by
    by_cases hok : Network.TransitionOk cst (.local_ dest ctx l)
    · rw [hcx hok]
    · exact (nextState_ctx_insensitive crypto _ _ _ _ ⟨trivial, trivial⟩ rfl rfl
        (fun h => hok (tok3.2 (by rw [hl3]; exact h)))).2
  rw [hl1, hw1] at sc1
  rw [hl2, hw2] at sc2
  rw [hl3, hw3] at sc3
  rw [hc, hl1] at hcp1
  rw [hc, hl2] at hcp2
  rw [hc, hl3] at hcp3
  obtain ⟨y1a, y1b⟩ := rl1 _ (.local_ dest c.pp l1) ⟨hcp1, v1⟩
  obtain ⟨y2a, y2b⟩ := rl2 _ (.local_ dest c.p l2) ⟨hcp2, v2⟩
  obtain ⟨y3a, y3b⟩ := rl3 _ (.local_ dest c.c l3) ⟨hcp3, v3⟩
  have z1 := in1 _ (.local_ dest c.pp l1) ⟨v1, x1, hcp1⟩
  have z2 := in2 _ (.local_ dest c.p l2) ⟨v2, x2, hcp2⟩
  have z3 := in3 _ (.local_ dest c.c l3) ⟨v3, x3, hcp3⟩
  simp only [AbstractNetwork.nextHelper, NetworkAbstraction.interpretState,
    NetworkAbstraction.innerRefinement, NetworkAbstraction.innerSemirefinement,
      SimpleInductive.withCond, NetworkAbstraction.interpretTransition,
    SimpleNetwork.spec, ProgramCodec.program, ProofBuilder.networkProgram,
    Network.next] at y1a y2a y3a y1b y2b y3b z1 z2 z3
  rw [← y1b] at z1
  rw [← y2b] at z2
  rw [← y3b] at z3
  show eref.Invar
    (Network.nextState crypto addr ((treeFrom3 t1 t2 t3).prog.handle codec) cst
        _) ∧
    eref.st
      (Network.nextState crypto addr ((treeFrom3 t1 t2 t3).prog.handle codec)
        cst _) = _
  refine ⟨?_, ?_⟩
  · show _ ∧ _
    rw [sc1, sc2, sc3]
    exact ⟨y1a, y2a, y3a, z1, z2, z3, pend'⟩
  · simp only [eref, tt, treeFrom3, treeFrom3Refinement,
      NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
      NetworkAbstraction.interpretTransition]
    simp only [treeFrom3] at sc1 sc2 sc3
    rw [sc1, sc2, sc3, y1b, y2b, y3b, hc, hl1, hl2, hl3]
    have key := next_local_concat crypto codec (⟨t1.spec.vx.ctx0,
      t2.spec.vx.ctx0,
      t3.spec.vx.ctx0⟩ : JoinProgram3.X3 S1.Context S2.Context S3.Context)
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
      ag1 ag2 ag3 ag4
    simp only [hc, hl1, hl2, hl3] at key
    exact key.symm

theorem composition3_refinesLocal
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (cst : Network.State ((N1 × N2) × N3))
    (ctr : Network.Transition (JoinProgram3.X3 S1.Context S2.Context S3.Context)
        NN) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec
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

theorem composition3_refinesTask_global
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (atask : ProofBuilder.AbstractTask
        (JoinProgram3.U3 S1.Task S2.Task S3.Task))
    (cst : Network.State ((N1 × N2) × N3))
    (ctr : Network.Transition (JoinProgram3.X3 S1.Context S2.Context S3.Context)
        NN) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params)
    (h6 : match ctr with | .global _ => True | _ => False)
    (h7 : Network.TransitionOk cst ctr) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec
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
      (SimpleNetwork.spec eprog crypto addr params) (tspec codec)
        atask cst ctr := by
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
  simp only [AbstractProtocol3.wrapTransition, AbstractProtocol3.lockstep1,
    AbstractProtocol3.lockstep2, AbstractProtocol3.lockstep3] at hcp1 hcp2 hcp3
  obtain ⟨ok1, ok2, ok3, e1, e2, e3, -⟩ :=
    step_commute_global t1 t2 t3 crypto (addr := addr) codec cst
    (.global g) ((t1.prog.handle (SumCodec3.codec1 codec)))
      ((t2.prog.handle (SumCodec3.codec2 codec)))
    ((t3.prog.handle (SumCodec3.codec3 codec))) eprog.handle trivial h7
  have fpg := fun task => JoinNetwork3.fair_project_global codec cst
    (.global g : Network.Transition
        (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN) task trivial
  obtain ⟨ee1, ee2, ee3, -⟩ :=
    crossInvar_invert crypto codec cst _ _ _ _ _ _ _ _ _ x1 x2 x3
  rcases atask with (pp | p | c)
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
        tspec, ProofBuilder.abstractSpec,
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
        tspec, ProofBuilder.abstractSpec,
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
        tspec, ProofBuilder.abstractSpec,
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
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (atask : ProofBuilder.AbstractTask
        (JoinProgram3.U3 S1.Task S2.Task S3.Task))
    (cst : Network.State ((N1 × N2) × N3))
    (ctr : Network.Transition (JoinProgram3.X3 S1.Context S2.Context S3.Context)
        NN) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params)
    (h6 : match ctr with | .local_ .. => True | _ => False) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec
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
      (SimpleNetwork.spec eprog crypto addr params) (tspec codec)
        atask cst ctr := by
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
  obtain ⟨ag1, ag2, ag3, ag4⟩ :=
    crossInvar_agree crypto codec cst _ _ _ _ _ _ _ _ _ x1 x2 x3
  obtain ⟨-, -, -, cl, ch⟩ :=
    crossInvar_invert crypto codec cst _ _ _ _ _ _ _ _ _ x1 x2 x3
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
      (.local_ dest ctx l : Network.Transition
          (JoinProgram3.X3 S1.Context S2.Context S3.Context) NN) =
      .local_ dest c l ∧
        (Network.TransitionOk cst (.local_ dest ctx l) → c = ctx) := by
    simp only [AbstractProtocol3.wrapTransition]
    split
    · exact ⟨_, rfl, fun _ => rfl⟩
    next hn =>
      refine ⟨_, rfl, fun hok => absurd ⟨?_, ?_⟩ hn⟩
      · rw [cl]; exact hok.1
      · rw [honestNodes_is_some _ _ ch dest (by rw [cl]; exact hok.1)]; exact
            hok.2
  have hw1 :
      Network.nextState crypto addr (t1.prog.handle (SumCodec3.codec1 codec))
      (JoinNetwork3.projState1 codec cst) (.local_ dest ctx.pp l1) =
      Network.nextState crypto addr (t1.prog.handle (SumCodec3.codec1 codec))
      (JoinNetwork3.projState1 codec cst) (.local_ dest c.pp l1) := by
    by_cases hok : Network.TransitionOk cst (.local_ dest ctx l)
    · rw [hcx hok]
    · exact (nextState_ctx_insensitive crypto _ _ _ _ ⟨trivial, trivial⟩ rfl rfl
        (fun h => hok (tok1.2 (by rw [hl1]; exact h)))).2
  have hw2 :
      Network.nextState crypto addr (t2.prog.handle (SumCodec3.codec2 codec))
      (JoinNetwork3.projState2 codec cst) (.local_ dest ctx.p l2) =
      Network.nextState crypto addr (t2.prog.handle (SumCodec3.codec2 codec))
      (JoinNetwork3.projState2 codec cst) (.local_ dest c.p l2) := by
    by_cases hok : Network.TransitionOk cst (.local_ dest ctx l)
    · rw [hcx hok]
    · exact (nextState_ctx_insensitive crypto _ _ _ _ ⟨trivial, trivial⟩ rfl rfl
        (fun h => hok (tok2.2 (by rw [hl2]; exact h)))).2
  have hw3 :
      Network.nextState crypto addr (t3.prog.handle (SumCodec3.codec3 codec))
      (JoinNetwork3.projState3 codec cst) (.local_ dest ctx.c l3) =
      Network.nextState crypto addr (t3.prog.handle (SumCodec3.codec3 codec))
      (JoinNetwork3.projState3 codec cst) (.local_ dest c.c l3) := by
    by_cases hok : Network.TransitionOk cst (.local_ dest ctx l)
    · rw [hcx hok]
    · exact (nextState_ctx_insensitive crypto _ _ _ _ ⟨trivial, trivial⟩ rfl rfl
        (fun h => hok (tok3.2 (by rw [hl3]; exact h)))).2
  rw [hl1, hw1] at sc1
  rw [hl2, hw2] at sc2
  rw [hl3, hw3] at sc3
  rw [hc, hl1] at hcp1
  rw [hc, hl2] at hcp2
  rw [hc, hl3] at hcp3
  obtain ⟨ee1, ee2, ee3, -⟩ :=
    crossInvar_invert crypto codec cst _ _ _ _ _ _ _ _ _ x1 x2 x3
  rcases atask with (pp | p | cc)
  · have r := rt1 (.extraF pp) (JoinNetwork3.projState1 codec cst)
        (.local_ dest c.pp l1) ⟨hcp1, v1⟩
    simp only [eref, tt, treeFrom3, treeFrom3Refinement,
        NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond]
    rw [show JoinNetwork3.projState1 codec
      ((SimpleNetwork.spec eprog crypto addr params).next cst
         (.local_ dest ctx l)) =
         _ from sc1]
    refine task_step1 _ _ _ _ _ _ _ _ _ _ _ r ?_ ?_
    · intro hf
      simp only [NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        NetworkAbstraction.interpretTransition,
        tspec, ProofBuilder.abstractSpec,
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
      ((SimpleNetwork.spec eprog crypto addr params).next cst
         (.local_ dest ctx l)) =
         _ from sc2]
    refine task_step2 _ _ _ _ _ _ _ _ _ _ _ r ?_ ?_
    · intro hf
      simp only [NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        NetworkAbstraction.interpretTransition,
        tspec, ProofBuilder.abstractSpec,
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
      ((SimpleNetwork.spec eprog crypto addr params).next cst
         (.local_ dest ctx l)) =
         _ from sc3]
    refine task_step3 _ _ _ _ _ _ _ _ _ _ _ r ?_ ?_
    · intro hf
      simp only [NetworkAbstraction.innerRefinement,
        NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
        NetworkAbstraction.interpretTransition,
        tspec, ProofBuilder.abstractSpec,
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

theorem composition3_refinesTask
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (atask : ProofBuilder.AbstractTask
        (JoinProgram3.U3 S1.Task S2.Task S3.Task))
    (cst : Network.State ((N1 × N2) × N3))
    (ctr : Network.Transition (JoinProgram3.X3 S1.Context S2.Context S3.Context)
        NN) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec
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
      (SimpleNetwork.spec eprog crypto addr params) (tspec codec)
        atask cst ctr := by
  rcases ctr with g | ⟨dest, ctx, l⟩
  · exact composition3_refinesTask_global t1 t2 t3 crypto codec params atask
      cst _ h1 h2 h3 h4 h5 trivial trivial
  · exact composition3_refinesTask_local t1 t2 t3 crypto codec params atask cst
      _ h1 h2 h3 h4 h5 trivial

theorem composition3_refines
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec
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
    (cst : Network.State ((N1 × N2) × N3))
    (h : Network.Init (_root_.ProgramBuilderSum3.init3 i1 i2 i3) params cst) :
    Network.Init i1 (params1 params) (JoinNetwork3.projState1 codec cst) ∧
    Network.Init i2 (params2 params) (JoinNetwork3.projState2 codec cst) ∧
    Network.Init i3 (params3 params) (JoinNetwork3.projState3 codec cst) := by
  obtain ⟨⟨hsg, hsh, hpe⟩, hnodes⟩ := h
  have hsg' : cst.sched.signed = ∅ := Finset.card_eq_zero.1 hsg
  have hsh' : cst.sched.shared = ∅ := Finset.card_eq_zero.1 hsh
  have hpe' : cst.sched.pendingm = ∅ := Finset.card_eq_zero.1 hpe
  obtain ⟨n1, n2, n3⟩ := initNodes_project i1 i2 i3 params
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  all_goals try
    (simp [JoinNetwork3.projState1, JoinNetwork3.projState2,
        JoinNetwork3.projState3, JoinNetwork3.scheduleFor, hsg', hsh', hpe',
        NetworkAbstraction.signedFilter, JoinNetwork3.pendingFor]; done)
  · simp only [JoinNetwork3.projState1]; rw [← n1, hnodes]
  · simp only [JoinNetwork3.projState2]; rw [← n2, hnodes]
  · simp only [JoinNetwork3.projState3]; rw [← n3, hnodes]

theorem composition3_invarOkInit
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let txinvar := ProofBuilder.CrossInvar crypto
      (vx.Qyp crypto codec (tt.priv crypto)) (tt.prog.iface)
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
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (cst : Network.State ((N1 × N2) × N3))
    (ctr : Network.Transition (JoinProgram3.X3 S1.Context S2.Context S3.Context)
        NN) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec
        (ProofBuilder.InitAt params (vx.Init (tt.priv crypto) params))
      (vx.extra' crypto codec (tt.priv crypto))
        (vx.node' crypto codec (tt.priv crypto))
        (vx.Fair crypto codec (tt.priv crypto))

    let txinvar := ProofBuilder.CrossInvar crypto
        (vx.Qyp crypto codec (tt.priv crypto)) (tt.prog.iface)
    let eprog :=
        (ProgramCodec.program (ProofBuilder.networkProgram tt.prog) codec)
    let eref := tt.ref crypto addr params codec
    NetworkAbstraction.InvarOkNextAt crypto addr codec eref.st
      eref.tr eref.Invar (tspec codec).next eprog.handle txinvar
      (ProofBuilder.ContextStepAt tt.ContextStep crypto codec (tt.priv crypto))
      cst ctr := by
  intro tt vx tspec txinvar eprog eref hh
  obtain ⟨hinv, -, hcond⟩ := hh
  obtain ⟨⟨w1, w2, w3, z1, z2, z3, -⟩, heq⟩ :=
    composition3_refinesLocal t1 t2 t3 crypto codec params cst ctr h1
      h2 h3 h4 h5 ⟨hcond, hinv⟩
  have heq' : eref.st (Network.next crypto addr eprog.handle cst ctr) =
      (tspec codec).next (eref.st cst)
        (NetworkAbstraction.interpretTransition eref.tr cst ctr) :=
    heq
  show txinvar codec (Network.next crypto addr eprog.handle cst ctr)
    ((tspec codec).next (eref.st cst)
        (NetworkAbstraction.interpretTransition eref.tr cst ctr))
  rw [← heq']
  exact crossInvar3 t1 t2 t3 crypto codec params _ _ _ _ h1 h2 h3 h4 h5 z1 z2 z3

theorem composition3_invarOkNext
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 PP3 N3 M3 PC3 O3 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1} {S2 : ProofBuilder.Sig PP2 PC2 M2}
    {S3 : ProofBuilder.Sig PP3 PC3 M3}
    [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec
        (ProofBuilder.InitAt params (vx.Init (tt.priv crypto) params))
      (vx.extra' crypto codec (tt.priv crypto))
        (vx.node' crypto codec (tt.priv crypto))
        (vx.Fair crypto codec (tt.priv crypto))

    let txinvar := ProofBuilder.CrossInvar crypto
        (vx.Qyp crypto codec (tt.priv crypto)) (tt.prog.iface)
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
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let prog := ProofBuilder.networkProgram tt.prog
    let eprog := (ProgramCodec.program prog codec)
    NetworkAbstraction.ProgramHandleValid eprog.handle crypto codec
      vx.Eqvctx := by
  obtain ⟨i1, i2, i3, p1, p2, p3, o1, o2, o3⟩ :=
    component_okFor t1 t2 t3 crypto codec params h1 h2 h3 h4 h5
  obtain ⟨-, -, -, -, -, -, v1⟩ := o1 ⟨p1, i1⟩
  obtain ⟨-, -, -, -, -, -, v2⟩ := o2 ⟨p2, i2⟩
  obtain ⟨-, -, -, -, -, -, v3⟩ := o3 ⟨p3, i3⟩
  intro tt vx prog eprog node inputb ctx honest signed shared
  rcases inputb with ⟨isys, env, cx, evt⟩
  have hc1 := fun env => handle_canonical
      ((t1.prog.handle (SumCodec3.codec1 codec))) crypto
    _ _
    node.1.1 cx.pp ctx.pp (ProgramBuilderSum3.eventFor codec.dec 1 evt) honest
      signed
    (NetworkAbstraction.signedFilter codec signed) shared
    (NetworkAbstraction.signedFilter codec shared) env v1
    (JoinNetwork3.signedFilter_absorb1 codec signed)
    (JoinNetwork3.signedFilter_absorb1 codec shared)
  have hc2 := fun env => handle_canonical
      ((t2.prog.handle (SumCodec3.codec2 codec))) crypto
    _ _ node.1.2 cx.p ctx.p (ProgramBuilderSum3.eventFor codec.dec 2 evt) honest
      signed
    (NetworkAbstraction.signedFilter codec signed) shared
    (NetworkAbstraction.signedFilter codec shared) env v2
    (JoinNetwork3.signedFilter_absorb2 codec signed)
    (JoinNetwork3.signedFilter_absorb2 codec shared)
  have hc3 := fun env => handle_canonical
      ((t3.prog.handle (SumCodec3.codec3 codec))) crypto
    _ _ node.2 cx.c ctx.c (ProgramBuilderSum3.eventFor codec.dec 3 evt) honest
      signed
    (NetworkAbstraction.signedFilter codec signed) shared
    (NetworkAbstraction.signedFilter codec shared) env v3
    (JoinNetwork3.signedFilter_absorb3 codec signed)
    (JoinNetwork3.signedFilter_absorb3 codec shared)
  simp only at hc1 hc2 hc3
  generalize (t1.prog.handle (SumCodec3.codec1 codec)) node.1.1
    { sys := Network.procedures crypto honest signed shared, env := ∅,
      ctx := cx.pp,
      evt := ProgramBuilderSum3.eventFor codec.dec 1 evt } = B1 at hc1
  generalize (t2.prog.handle (SumCodec3.codec2 codec)) node.1.2
    { sys := Network.procedures crypto honest signed shared, env := ∅,
      ctx := cx.p,
      evt := ProgramBuilderSum3.eventFor codec.dec 2 evt } = B2 at hc2
  generalize (t3.prog.handle (SumCodec3.codec3 codec)) node.2
    { sys := Network.procedures crypto honest signed shared, env := ∅,
      ctx := cx.c,
      evt := ProgramBuilderSum3.eventFor codec.dec 3 evt } = B3 at hc3
  simp only [NetworkAbstraction.ProgramHandleValidAt, eprog, prog, tt,
    ProgramCodec.program,
    ProofBuilder.networkProgram, treeFrom3, ProgramBuilderSum3.fold3,
    handle3_eq]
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
  have hv : ({ Network.procedures crypto honest signed shared with
      verify := Network.verifyKey crypto honest
                (NetworkAbstraction.signedFilter codec signed),
      threshold := (Network.procedures crypto honest signed
                (NetworkAbstraction.signedFilter codec shared)).threshold } :
      Network.API NN) =
      Network.procedures crypto honest
          (NetworkAbstraction.signedFilter codec signed)
          (NetworkAbstraction.signedFilter codec shared) := rfl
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
    (t3 : ProofBuilder.Tree N3 NN O3 S3) (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (params : List (Option ((PP1 × PP2) × PP3)))
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2)
    (h3 : ProofBuilderImplementation.Ok t3) (h4 : Codec.Invertible codec)
    (h5 : (treeFrom3 t1 t2 t3).Admits (crypto.directory addr) params) :
    let tt := treeFrom3 t1 t2 t3
    let vx := tt.spec.vx
    let tspec := ProofBuilder.abstractSpec
        (ProofBuilder.InitAt params (vx.Init (tt.priv crypto) params))
      (vx.extra' crypto codec (tt.priv crypto))
        (vx.node' crypto codec (tt.priv crypto))
        (vx.Fair crypto codec (tt.priv crypto))

    let txinvar := ProofBuilder.CrossInvar crypto
        (vx.Qyp crypto codec (tt.priv crypto)) (tt.prog.iface)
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
    ProgramBuilderSum3.emptyIsInit_from3 _ _ _ h1.2.1 h2.2.1 h3.2.1, ?_⟩
  intro crypto addr codec params hh
  obtain ⟨hp, hi⟩ := hh
  obtain ⟨q1, q2⟩ :=
      query_conjuncts3 t1 t2 t3 crypto codec params h1 h2 h3 hi hp
  exact ⟨q1, queryEquivalence3 t1 t2 t3 crypto codec params h1 h2 h3 hi hp, q2,
    composition3 t1 t2 t3 crypto codec params h1 h2 h3 hi hp⟩

end Async.ProofBuilderAux3
