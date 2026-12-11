import Async.Link.Implementation
import Async.Linkaux.JoinNetwork2Sum
import Async.Linkaux.Spec2Proof
import Framework.Linkaux.ProofBuilderAux2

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
open Async.JoinNetworkImplementation (sum_encoding_valid nextState_noop)

namespace Async.ProofBuilderAux2

export _root_.ProofBuilderAux2 (codec_agree concatNodes2 concatNodes2_get?
  concatNodes2_getNone concatNodes2_getSome initNodes_project
  invert_concatNodes2 nodes1_get nodes1_honest nodes2_get params1 params2
  projNodes1_bang projNodes1_bang_get projNodes1_get projNodes2_bang
  projNodes2_bang_get projNodes2_get projection_tag_separate relation2
  task_lift)

def concatState2 {AS1 AS2 AN1 AN2 : Type}
    (s1 : ProofBuilder.AbstractState AS1 AN1)
    (s2 : ProofBuilder.AbstractState AS2 AN2) :
    ProofBuilder.AbstractState (JoinProgram2Sum.X2 AS1 AS2)
    (JoinProgram2Sum.X2 AN1 AN2) :=
  { extra := ⟨s1.extra, s2.extra⟩,
    nodes := concatNodes2 s1.nodes s2.nodes }

def treeFrom2Priv {PC1 PC2 NN : Type} (priv1 : Cryptosystem NN → PC1)
    (priv2 : Cryptosystem NN → PC2) (crypto : Cryptosystem NN) :
    JoinProgram2Sum.X2 PC1 PC2 :=
  ⟨priv1 crypto, priv2 crypto⟩

noncomputable def treeFrom2Refinement
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} (t1 : ProofBuilder.Tree N1 NN O1 S1)
    (t2 : ProofBuilder.Tree N2 NN O2 S2) (crypto : Cryptosystem NN)
    (addr : Network.Addresses crypto.members)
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

      st := fun (cst : Network.State (N1 × N2)) =>
        concatState2 (r1.st (JoinNetwork2Sum.projState1 codec cst))
          (r2.st (JoinNetwork2Sum.projState2 codec cst)),

      tr := fun (cst : Network.State (N1 × N2))
          (ctr : Network.Transition (JoinProgram2Sum.X2 S1.Context S2.Context)
              NN) =>
        let q1 := JoinNetwork2Sum.projState1 codec cst
        let q2 := JoinNetwork2Sum.projState2 codec cst
        let ctx0 : JoinProgram2Sum.X2 S1.Context S2.Context :=
          ⟨t1.spec.vx.ctx0, t2.spec.vx.ctx0⟩
        let wtr := AbstractProtocol2Sum.wrapTransition ctx0
          (concatState2 (r1.st q1) (r2.st q2)) ctr
        (⟨r1.tr q1 (AbstractProtocol2Sum.lockstep1 codec wtr),
          r2.tr q2 (AbstractProtocol2Sum.lockstep2 codec wtr)⟩ :
          JoinProgram2Sum.X2 S1.ExtraTransition S2.ExtraTransition),

      measure := fun (atask : ProofBuilder.AbstractTask
          (JoinProgram2Sum.U2 S1.Task S2.Task))
          (cst : Network.State (N1 × N2)) =>
        match atask with
        | .extraF (.second vc) =>
          let res :=
              r2.measure (.extraF vc) (JoinNetwork2Sum.projState2 codec cst)
          ((0, .t1 res.1), res.2)
        | .extraF (.first eb) =>
          let atask1 : ProofBuilder.AbstractTask S1.Task := .extraF eb
          let res := r1.measure atask1 (JoinNetwork2Sum.projState1 codec cst)
          ((0, .t0 res.1), res.2),

      Invar := fun (cst : Network.State (N1 × N2)) =>
        let q1 := JoinNetwork2Sum.projState1 codec cst
        let q2 := JoinNetwork2Sum.projState2 codec cst
        r1.Invar q1 ∧
        r2.Invar q2 ∧
        ProofBuilder.CrossInvar crypto
          (t1.spec.vx.Qyp crypto (SumCodec2.codec1 codec) (t1.priv crypto))
            (t1.prog.iface)
          (SumCodec2.codec1 codec) q1 (r1.st q1) ∧
        ProofBuilder.CrossInvar crypto
          (t2.spec.vx.Qyp crypto (SumCodec2.codec2 codec) (t2.priv crypto))
            (t2.prog.iface)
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

theorem component_okFor {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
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
  exact ⟨i1, i2, ⟨p1, q1⟩, ⟨p2, q2⟩, h1.2.2 _ _ _ _, h2.2.2 _ _ _ _⟩

theorem query_conjuncts2 {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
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
    (crypto : Cryptosystem NN) {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    let tt := treeFrom2 t1 t2
    let vx := tt.spec.vx
    ProofBuilder.QueryEquivalence crypto codec vx.Eqvqy (tt.prog.iface) := by
  obtain ⟨i1, i2, p1, p2, o1, o2⟩ :=
    component_okFor t1 t2 crypto codec params h1 h2 h3 h4
  obtain ⟨⟨s1, t1'⟩, e1, -, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨⟨s2, t2'⟩, e2, -, -⟩ := o2 ⟨p2, i2⟩
  intro tt vx node evt honest signed shared
  have a1 := e1 node.1 evt honest signed shared
  have b1 := e1 node.1 evt honest (NetworkAbstraction.signedFilter codec signed)
    (NetworkAbstraction.signedFilter codec shared)
  have a2 := e2 node.2 evt honest signed shared
  have b2 := e2 node.2 evt honest (NetworkAbstraction.signedFilter codec signed)
    (NetworkAbstraction.signedFilter codec shared)
  simp only [ProofBuilder.QueryEquivalenceAt,
    JoinNetwork2Sum.signedFilter_absorb1,
    JoinNetwork2Sum.signedFilter_absorb2] at a1 b1 a2 b2
  simp only [ProofBuilder.QueryEquivalenceAt, treeFrom2,
    AbstractProtocol2Sum.spec,
    AbstractProtocol2Sum.Equivalence, ProgramBuilderSum2.fold2,
    ProgramBuilderSum2.interface2, tt, vx]
  exact ⟨t1' _ _ _ ⟨a1, (s1 _ _).1 b1⟩, t2' _ _ _ ⟨a2, (s2 _ _).1 b2⟩⟩

theorem buffer_keep {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {MA MX : Type} (ca : Codec.Bytes MA) (cx : Codec.Bytes MX)
    (b : Buffer) (src : Nat)
    (hv : NetworkAbstraction.TransmissionEncodingValidBuffer ca b)
    (hs : ∀ data, NetworkAbstraction.ValidEncoding ca data →
        (cx.dec data).isSome) :
    JoinNetwork2Sum.pendingFor cx (Network.transmitMessages crypto addr b src) =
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
    simp only [JoinNetwork2Sum.pendingFor, hf]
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
    JoinNetwork2Sum.pendingFor cx (Network.transmitMessages crypto addr b src)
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
    simp only [JoinNetwork2Sum.pendingFor, hf, Finset.image_empty]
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
    {MA M1 M2 : Type} (ca : Codec.Bytes MA)
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (b : Buffer) (src : Nat)
    (hv : NetworkAbstraction.TransmissionEncodingValidBuffer ca b)
    (hs : ∀ data, NetworkAbstraction.ValidEncoding ca data →
      ((SumCodec2.codec1 codec).dec data).isSome ∨
      ((SumCodec2.codec2 codec).dec data).isSome) :
    ∀ evt, evt ∈ Network.transmitMessages crypto addr b src →
      (codec.dec evt.msg).isSome := by
  intro evt he
  rw [Network.mem_transmitMessages] at he
  obtain ⟨tx, htx, _, -, rfl⟩ := he
  have := hs _ (hv tx htx).1
  simp only [SumCodec2.codec1, SumCodec2.codec2, SumCodec2.decode1,
    SumCodec2.decode2] at this
  revert this
  rcases codec.dec tx.msg with _ | ⟨x⟩ | ⟨x⟩ <;> simp

theorem buffer_projection1 {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {M1 M2 : Type} [DecidableEq M1] [DecidableEq M2]
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (b : Buffer)
    (src : Nat) (h1 : Codec.Invertible codec)
    (h2 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec2.codec1 codec) b) :
    JoinNetwork2Sum.pendingFor (SumCodec2.codec1 codec)
      (Network.transmitMessages crypto addr b src) =
      Network.transmitMessages crypto addr b src ∧
    JoinNetwork2Sum.pendingFor (SumCodec2.codec2 codec)
      (Network.transmitMessages crypto addr b src) = ∅ ∧
    NetworkAbstraction.signedFilter (SumCodec2.codec1 codec)
      (Network.sealMessages b src) = Network.sealMessages b src ∧
    NetworkAbstraction.signedFilter (SumCodec2.codec2 codec)
    (Network.sealMessages b src) = ∅ ∧
    (∀ evt, evt ∈ Network.transmitMessages crypto addr b src →
        (codec.dec evt.msg).isSome) := by
  have hs := fun data => (projection_tag_separate codec data h1).1
  obtain ⟨a1, a3⟩ := buffer_keep crypto _ (SumCodec2.codec1 codec) b src h2
    (fun d hd => (hs d hd).1)
  obtain ⟨a2, a4⟩ := buffer_drop crypto _ (SumCodec2.codec2 codec) b src h2
    (fun d hd => (hs d hd).2)
  exact ⟨a1, a2, a3, a4, buffer_decodes crypto _ codec b src h2
      (fun d hd => Or.inl (hs d hd).1)⟩

theorem buffer_projection1_shared {M1 M2 : Type} [DecidableEq M1]
    [DecidableEq M2]
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (b : Buffer)
    (src : Nat) (h1 : Codec.Invertible codec)
    (h2 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec2.codec1 codec) b) :
    NetworkAbstraction.signedFilter (SumCodec2.codec1 codec)
      (Network.sealShares b src) = Network.sealShares b src ∧
    NetworkAbstraction.signedFilter (SumCodec2.codec2 codec)
      (Network.sealShares b src) = ∅ := by
  have hs := fun data => (projection_tag_separate codec data h1).1
  exact ⟨buffer_keep_shared _ (SumCodec2.codec1 codec) b src h2
      (fun d hd => (hs d hd).1),
    buffer_drop_shared _ (SumCodec2.codec2 codec) b src h2
      (fun d hd => (hs d hd).2)⟩

theorem buffer_projection2 {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {M1 M2 : Type} [DecidableEq M1] [DecidableEq M2]
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (b : Buffer)
    (src : Nat) (h1 : Codec.Invertible codec)
    (h2 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec2.codec2 codec) b) :
    JoinNetwork2Sum.pendingFor (SumCodec2.codec1 codec)
      (Network.transmitMessages crypto addr b src) = ∅ ∧
    JoinNetwork2Sum.pendingFor (SumCodec2.codec2 codec)
      (Network.transmitMessages crypto addr b src) =
      Network.transmitMessages crypto addr b src ∧
    NetworkAbstraction.signedFilter (SumCodec2.codec1 codec)
    (Network.sealMessages b src) = ∅ ∧
    NetworkAbstraction.signedFilter (SumCodec2.codec2 codec)
      (Network.sealMessages b src) = Network.sealMessages b src ∧
    (∀ evt, evt ∈ Network.transmitMessages crypto addr b src →
        (codec.dec evt.msg).isSome) := by
  have hs := fun data => (projection_tag_separate codec data h1).2
  obtain ⟨a1, a3⟩ := buffer_drop crypto _ (SumCodec2.codec1 codec) b src h2
    (fun d hd => (hs d hd).1)
  obtain ⟨a2, a4⟩ := buffer_keep crypto _ (SumCodec2.codec2 codec) b src h2
    (fun d hd => (hs d hd).2)
  exact ⟨a1, a2, a3, a4, buffer_decodes crypto _ codec b src h2
      (fun d hd => Or.inr (hs d hd).2)⟩

theorem buffer_projection2_shared {M1 M2 : Type} [DecidableEq M1]
    [DecidableEq M2]
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (b : Buffer)
    (src : Nat) (h1 : Codec.Invertible codec)
    (h2 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec2.codec2 codec) b) :
    NetworkAbstraction.signedFilter (SumCodec2.codec1 codec)
      (Network.sealShares b src) = ∅ ∧
    NetworkAbstraction.signedFilter (SumCodec2.codec2 codec)
      (Network.sealShares b src) = Network.sealShares b src := by
  have hs := fun data => (projection_tag_separate codec data h1).2
  exact ⟨buffer_drop_shared _ (SumCodec2.codec1 codec) b src h2
      (fun d hd => (hs d hd).1),
    buffer_keep_shared _ (SumCodec2.codec2 codec) b src h2
      (fun d hd => (hs d hd).2)⟩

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

theorem invert_concatState2 {AS1 AS2 AN1 AN2 : Type}
    (s1 : ProofBuilder.AbstractState AS1 AN1)
    (s2 : ProofBuilder.AbstractState AS2 AN2)
    (h1 : s1.nodes.length = s2.nodes.length) (h2 :
      ProofBuilder.honestNodes s1.nodes = ProofBuilder.honestNodes s2.nodes) :
    AbstractProtocol2Sum.state1 (concatState2 s1 s2) = s1 ∧
    AbstractProtocol2Sum.state2 (concatState2 s1 s2) = s2 := by
  obtain ⟨ex1, no1⟩ := s1
  obtain ⟨ex2, no2⟩ := s2
  simp only at h1 h2
  rw [ProofBuilder.honestNodes_eq_map, ProofBuilder.honestNodes_eq_map] at h2
  obtain ⟨e1, e2⟩ := invert_concatNodes2 no1 no2 h1 h2
  simp only [AbstractProtocol2Sum.state1, AbstractProtocol2Sum.state2,
    concatState2, e1, e2, and_self]

theorem crossInvar_invert {N1 N2 M1 M2 AS1 AS2 AN1 AN2 Q1 Q2 NN : Type}
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (cst : Network.State (N1 × N2)) (s1 : ProofBuilder.AbstractState AS1 AN1)
    (s2 : ProofBuilder.AbstractState AS2 AN2)
    (qy1 : ProofBuilder.AbstractState AS1 AN1 → NodeID → Event → Q1 → Prop)
    (qy2 : ProofBuilder.AbstractState AS2 AN2 → NodeID → Event → Q2 → Prop)
    (if1 : ProofBuilder.Interface N1 M1 Q1)
    (if2 : ProofBuilder.Interface N2 M2 Q2)
    (h6 : ProofBuilder.CrossInvar crypto qy1 if1 (SumCodec2.codec1 codec)
      (JoinNetwork2Sum.projState1 codec cst) s1)
    (h7 : ProofBuilder.CrossInvar crypto qy2 if2 (SumCodec2.codec2 codec)
      (JoinNetwork2Sum.projState2 codec cst) s2) :
    AbstractProtocol2Sum.state1 (concatState2 s1 s2) = s1 ∧
    AbstractProtocol2Sum.state2 (concatState2 s1 s2) = s2 ∧
    (concatState2 s1 s2).nodes.length = cst.nodes.length ∧
    ProofBuilder.honestNodes (concatState2 s1 s2).nodes =
      ProofBuilder.honestNodes cst.nodes := by
  obtain ⟨ph1, ph2, ah1, ah2⟩ := JoinNetwork2Sum.proj_nodes_honest cst.nodes
  obtain ⟨l1, hn1, -⟩ := h6
  obtain ⟨l2, hn2, -⟩ := h7
  simp only [JoinNetwork2Sum.projState1, JoinNetwork2Sum.projState2,
    ← JoinNetwork2Sum.projNodes1_spec,
    ← JoinNetwork2Sum.projNodes2_spec, ah1, ah2] at l1 l2 hn1 hn2
  obtain ⟨e1, e2⟩ := invert_concatState2 s1 s2 (l1.symm.trans l2)
    (hn1.symm.trans hn2)
  refine ⟨e1, e2, ?_, ?_⟩
  · simp [concatState2, concatNodes2, ← l1, ← l2]
  · have := congrArg (fun s => ProofBuilder.honestNodes s.nodes) e1
    simp only [AbstractProtocol2Sum.state1, nodes1_honest] at this
    rw [hn1, this]

theorem crossInvar2 {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (cst : Network.State (N1 × N2))
    (s1 : ProofBuilder.AbstractState S1.ExtraState S1.Node)
    (s2 : ProofBuilder.AbstractState S2.ExtraState S2.Node)
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params)
    (h5 : ProofBuilder.CrossInvar crypto
      (t1.spec.vx.Qyp crypto (SumCodec2.codec1 codec) (t1.priv crypto))
        (t1.prog.iface) (SumCodec2.codec1 codec)
      (JoinNetwork2Sum.projState1 codec cst) s1)
    (h6 : ProofBuilder.CrossInvar crypto
      (t2.spec.vx.Qyp crypto (SumCodec2.codec2 codec) (t2.priv crypto))
        (t2.prog.iface) (SumCodec2.codec2 codec)
      (JoinNetwork2Sum.projState2 codec cst) s2) :
    let tt := treeFrom2 t1 t2
    let vx := tt.spec.vx
    ProofBuilder.CrossInvar crypto
      (vx.Qyp crypto codec (tt.priv crypto)) (tt.prog.iface)
      codec cst (concatState2 s1 s2) := by
  obtain ⟨i1, i2, p1, p2, o1, o2⟩ :=
    component_okFor t1 t2 crypto codec params h1 h2 h3 h4
  obtain ⟨⟨sy1, tr1⟩, qe1, qv1, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨⟨sy2, tr2⟩, qe2, qv2, -⟩ := o2 ⟨p2, i2⟩
  obtain ⟨ph1, ph2, ah1, ah2⟩ := JoinNetwork2Sum.proj_nodes_honest cst.nodes
  obtain ⟨l1, hn1, if1⟩ := h5
  obtain ⟨l2, hn2, if2⟩ := h6
  simp only [JoinNetwork2Sum.projState1, JoinNetwork2Sum.projState2,
    ← JoinNetwork2Sum.projNodes1_spec,
    ← JoinNetwork2Sum.projNodes2_spec, ah1, ah2] at l1 l2 hn1 hn2
  obtain ⟨e1, e2⟩ := invert_concatState2 s1 s2 (l1.symm.trans l2)
    (hn1.symm.trans hn2)
  have hl : (concatNodes2 s1.nodes s2.nodes).length = cst.nodes.length := by
    simp [concatNodes2, ← l1, ← l2]
  intro tt vx
  refine ⟨?_, ?_, ?_⟩
  · exact hl.symm
  · have := congrArg (fun s => ProofBuilder.honestNodes s.nodes) e1
    simp only [AbstractProtocol2Sum.state1, nodes1_honest] at this
    rw [hn1, ← this]
  · intro id evt hid
    simp only [tt, vx, treeFrom2, ProgramBuilderSum2.fold2,
      ProgramBuilderSum2.interface2,
      AbstractProtocol2Sum.spec,
      AbstractProtocol2Sum.QueryOk, treeFrom2Priv, e1, e2,
      Network.procedures]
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
      Network.procedures] at a1 a2
    have q1 :=
      qe1 (cst.nodes[id]!.get hid.2).1 evt (Network.honestNodes cst.nodes)
      cst.sched.signed cst.sched.shared
    have q2 :=
      qe2 (cst.nodes[id]!.get hid.2).2 evt (Network.honestNodes cst.nodes)
      cst.sched.signed cst.sched.shared
    simp only [ProofBuilder.QueryEquivalenceAt, Network.procedures] at q1 q2
    exact ⟨(qv1 _ _ _ _ _ q1).2 a1, (qv2 _ _ _ _ _ q2).2 a2⟩

theorem composition2_refines_wellFounded
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    Order.WellFounded
      ((treeFrom2 t1 t2).ref crypto addr params codec).Less := by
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
    (crypto : Cryptosystem NN) {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (cst : Network.State (N1 × N2))
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    let tt := treeFrom2 t1 t2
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
  obtain ⟨i1, i2, p1, p2, o1, o2⟩ :=
    component_okFor t1 t2 crypto codec params h1 h2 h3 h4
  obtain ⟨-, -, -, ⟨-, ri1, -, -⟩, ioi1, -, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨-, -, -, ⟨-, ri2, -, -⟩, ioi2, -, -⟩ := o2 ⟨p2, i2⟩
  intro tt vx tspec eprog eref hinit
  obtain ⟨⟨hsg, hsh, hpe⟩, hnodes⟩ := hinit
  have hsg' : cst.sched.signed = ∅ := Finset.card_eq_zero.1 hsg
  have hsh' : cst.sched.shared = ∅ := Finset.card_eq_zero.1 hsh
  have hpe' : cst.sched.pendingm = ∅ := Finset.card_eq_zero.1 hpe
  obtain ⟨n1, n2⟩ := initNodes_project t1.prog.init t2.prog.init params
  have hI1 : Network.Init t1.prog.init (params1 params)
      (JoinNetwork2Sum.projState1 codec cst) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp [JoinNetwork2Sum.projState1, JoinNetwork2Sum.scheduleFor, hsg',
        NetworkAbstraction.signedFilter]
    · simp [JoinNetwork2Sum.projState1, JoinNetwork2Sum.scheduleFor, hsh',
        NetworkAbstraction.signedFilter]
    · simp [JoinNetwork2Sum.projState1, JoinNetwork2Sum.scheduleFor, hpe',
        JoinNetwork2Sum.pendingFor]
    · simp only [JoinNetwork2Sum.projState1]
      rw [← n1, hnodes]
      rfl
  have hI2 : Network.Init t2.prog.init (params2 params)
      (JoinNetwork2Sum.projState2 codec cst) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp [JoinNetwork2Sum.projState2, JoinNetwork2Sum.scheduleFor, hsg',
        NetworkAbstraction.signedFilter]
    · simp [JoinNetwork2Sum.projState2, JoinNetwork2Sum.scheduleFor, hsh',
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
  obtain ⟨e1, e2, -, hh⟩ := crossInvar_invert crypto codec cst _ _ _ _ _ _ x1 x2
  refine ⟨⟨v1, v2, x1, x2, ?_⟩, ?_⟩
  · intro evt he
    rw [hpe'] at he
    simp at he
  · refine ⟨?_, ?_⟩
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
    exact ⟨a1.2, a2.2⟩

theorem event_agree {M1 M2 C1 C2 NN : Type} (crypto : Cryptosystem NN)
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctr : Network.Transition (JoinProgram2Sum.X2 C1 C2) NN)
    (h : match ctr with | .local_ .. => True | _ => False) :
    ProgramBuilderSum2.eventFor codec.dec 1
      ((Network.transitionEvent crypto ctr)) =
      (Network.transitionEvent crypto
        (AbstractProtocol2Sum.lockstep1 codec ctr)) ∧
    ProgramBuilderSum2.eventFor codec.dec 2
      ((Network.transitionEvent crypto ctr)) =
      (Network.transitionEvent crypto
        (AbstractProtocol2Sum.lockstep2 codec ctr)) := by
  rcases ctr with g | ⟨dest, ctx, l⟩
  · exact absurd h id
  rcases l with _ | ⟨src, msg, presigs⟩
  · simp [ProgramBuilderSum2.eventFor, Network.transitionEvent,
      AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2]
  · simp only [ProgramBuilderSum2.eventFor, Network.transitionEvent,
      AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2]
    rcases hd : codec.dec msg with _ | (v | v) <;>
      simp [_root_.ProgramBuilderSum2.tagOf]

theorem transitionOk_agree {N1 N2 M1 M2 C1 C2 NN : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (cst : Network.State (N1 × N2))
    (ctr : Network.Transition (JoinProgram2Sum.X2 C1 C2) NN)
    (h : match ctr with | .local_ .. => True | _ => False) :
    (Network.TransitionOk cst ctr ↔
      Network.TransitionOk (JoinNetwork2Sum.projState1 codec cst)
        (AbstractProtocol2Sum.lockstep1 codec ctr)) ∧
    (Network.TransitionOk cst ctr ↔
      Network.TransitionOk (JoinNetwork2Sum.projState2 codec cst)
        (AbstractProtocol2Sum.lockstep2 codec ctr)) ∧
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
  refine ⟨?_, ?_, ?_⟩
  · have := k (((JoinNetwork2Sum.projNodes1 cst.nodes)[dest]!).isSome = true)
      (fun hd => by rw [projNodes1_bang _ _ hd, Option.isSome_map])
    rcases l with _ | ⟨src, msg, presigs⟩ <;>
      simp only [Network.TransitionOk, AbstractProtocol2Sum.lockstep1,
        JoinNetwork2Sum.projState1, ← JoinNetwork2Sum.projNodes1_spec]
        at this ⊢
    · exact this
    · rcases hd : codec.dec msg with _ | (v | v) <;> exact this
  · have := k (((JoinNetwork2Sum.projNodes2 cst.nodes)[dest]!).isSome = true)
      (fun hd => by rw [projNodes2_bang _ _ hd, Option.isSome_map])
    rcases l with _ | ⟨src, msg, presigs⟩ <;>
      simp only [Network.TransitionOk, AbstractProtocol2Sum.lockstep2,
        JoinNetwork2Sum.projState2, ← JoinNetwork2Sum.projNodes2_spec]
        at this ⊢
    · exact this
    · rcases hd : codec.dec msg with _ | (v | v) <;> exact this
  · intro hok
    exact hok.2

theorem mem_pendingFor {M : Type} (c : Codec.Bytes M)
    (p : Finset Network.MessageEvent) (e : Network.MessageEvent) :
    e ∈ JoinNetwork2Sum.pendingFor c p ↔ e ∈ p ∧ (c.dec e.msg).isSome := by
  simp only [JoinNetwork2Sum.pendingFor, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e', ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨e, ⟨h1, h2⟩, rfl⟩

theorem pendingFor_remove_absent {M : Type} (c : Codec.Bytes M)
    (p : Finset Network.MessageEvent)
    (e : Network.MessageEvent) (h : (c.dec e.msg) = none) :
    JoinNetwork2Sum.pendingFor c p \ {e} = JoinNetwork2Sum.pendingFor c p := by
  rw [Finset.sdiff_singleton_eq_erase]
  apply Finset.erase_eq_of_notMem
  rw [mem_pendingFor]
  simp [h]

set_option linter.unusedSimpArgs false in
theorem schedHandle_project {N1 N2 M1 M2 C1 C2 NN : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (cst : Network.State (N1 × N2))
    (ctr : Network.Transition (JoinProgram2Sum.X2 C1 C2) NN)
    (h : match ctr with | .local_ .. => True | _ => False) :
    JoinNetwork2Sum.scheduleFor (SumCodec2.codec1 codec)
      (Network.schedHandle cst.sched ctr) = Network.schedHandle
        (JoinNetwork2Sum.scheduleFor (SumCodec2.codec1 codec) cst.sched)
        (AbstractProtocol2Sum.lockstep1 codec ctr) ∧
    JoinNetwork2Sum.scheduleFor (SumCodec2.codec2 codec)
      (Network.schedHandle cst.sched ctr) = Network.schedHandle
        (JoinNetwork2Sum.scheduleFor (SumCodec2.codec2 codec) cst.sched)
        (AbstractProtocol2Sum.lockstep2 codec ctr) := by
  rcases ctr with g | ⟨dest, ctx, l⟩
  · exact absurd h id
  rcases l with _ | ⟨src, msg, presigs⟩
  · simp [Network.schedHandle, AbstractProtocol2Sum.lockstep1,
      AbstractProtocol2Sum.lockstep2]
  · refine ⟨?_, ?_⟩ <;>
    simp only [Network.schedHandle, AbstractProtocol2Sum.lockstep1,
      AbstractProtocol2Sum.lockstep2, JoinNetwork2Sum.scheduleFor,
      JoinNetwork2Sum.pendingFor_remove] <;>
    rcases hd : codec.dec msg with _ | (v | v) <;>
    simp only [ite_true, ite_false, Bool.false_eq_true] <;>
    rw [pendingFor_remove_absent] <;>
    simp [SumCodec2.codec1, SumCodec2.codec2, SumCodec2.decode1,
      SumCodec2.decode2, hd]

theorem schedTransmit_project {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Network.Addresses crypto.members}
    {M1 M2 : Type} [DecidableEq M1] [DecidableEq M2]
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (sched : Network.Schedule)
    (b1 : Buffer) (b2 : Buffer) (src : Nat) (h1 : Codec.Invertible codec)
    (h2 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec2.codec1 codec) b1)
    (h3 : NetworkAbstraction.TransmissionEncodingValidBuffer
        (SumCodec2.codec2 codec) b2) :
    JoinNetwork2Sum.scheduleFor (SumCodec2.codec1 codec)
        (Network.schedTransmit crypto addr sched (b1 ∪ b2) src) =
          Network.schedTransmit crypto
        addr (JoinNetwork2Sum.scheduleFor (SumCodec2.codec1 codec) sched)
        b1 src ∧ JoinNetwork2Sum.scheduleFor (SumCodec2.codec2 codec)
        (Network.schedTransmit crypto addr sched (b1 ∪ b2) src) =
          Network.schedTransmit crypto
        addr (JoinNetwork2Sum.scheduleFor (SumCodec2.codec2 codec) sched)
        b2 src := by
  obtain ⟨a11, a12, a13, a14, -⟩ :=
      buffer_projection1 crypto (addr := addr) codec b1 src h1 h2
  obtain ⟨a21, a22, a23, a24, -⟩ :=
      buffer_projection2 crypto (addr := addr) codec b2 src h1 h3
  obtain ⟨s11, s12⟩ := buffer_projection1_shared codec b1 src h1 h2
  obtain ⟨s21, s22⟩ := buffer_projection2_shared codec b2 src h1 h3
  refine ⟨?_, ?_⟩ <;>
  simp only [Network.schedTransmit, sealMessages_union, sealShares_union,
    transmitMessages_union] <;>
  simp only [JoinNetwork2Sum.scheduleFor, signedFilter_union,
    JoinNetwork2Sum.pendingFor_union, Finset.union_empty,
    Finset.empty_union, *]

theorem step_commute_global {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} (t1 : ProofBuilder.Tree N1 NN O1 S1)
    (t2 : ProofBuilder.Tree N2 NN O2 S2) (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (cst : Network.State (N1 × N2))
    (ctr : Network.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN)
    (h1 : Network.Handler N1 S1.Context NN)
    (h2 : Network.Handler N2 S2.Context NN)
    (H : Network.Handler (N1 × N2) (JoinProgram2Sum.X2 S1.Context S2.Context)
        NN) (hg : match ctr with | .global _ => True | _ => False)
    (hok : Network.TransitionOk cst ctr) :
    Network.TransitionOk (JoinNetwork2Sum.projState1 codec cst)
      (AbstractProtocol2Sum.lockstep1 codec ctr) ∧
    Network.TransitionOk (JoinNetwork2Sum.projState2 codec cst)
      (AbstractProtocol2Sum.lockstep2 codec ctr) ∧
    JoinNetwork2Sum.projState1 codec (Network.nextState crypto addr H cst ctr) =
      Network.nextState crypto addr h1 (JoinNetwork2Sum.projState1 codec cst)
        (AbstractProtocol2Sum.lockstep1 codec ctr) ∧
    JoinNetwork2Sum.projState2 codec (Network.nextState crypto addr H cst ctr) =
      Network.nextState crypto addr h2 (JoinNetwork2Sum.projState2 codec cst)
        (AbstractProtocol2Sum.lockstep2 codec ctr) ∧
    (Network.nextState crypto addr H cst ctr).sched.pendingm =
      cst.sched.pendingm := by
  rcases ctr with g | ⟨dest, ctx, l⟩
  swap
  · exact absurd hg id
  refine ⟨trivial, trivial, ?_⟩
  rcases g with _ | _
  simp [Network.nextState, Network.TransitionOk,
    AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2]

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

theorem lockstep_local {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (dest : Nat)
    (ctx : JoinProgram2Sum.X2 C1 C2) (l : Network.LocalTransition NN) :
    (∃ l1, AbstractProtocol2Sum.lockstep1 codec (.local_ dest ctx l) =
      .local_ dest ctx.first l1) ∧
    (∃ l2, AbstractProtocol2Sum.lockstep2 codec (.local_ dest ctx l) =
      .local_ dest ctx.second l2) := by
  refine ⟨?_, ?_⟩ <;>
  rcases l with _ | ⟨src, msg, presigs⟩ <;>
  simp only [AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2] <;>
  first
  | exact ⟨_, rfl⟩
  | (split <;> exact ⟨_, rfl⟩)

theorem step_commute_local {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (cst : Network.State (N1 × N2))
    (ctr : Network.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN)
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params)
    (h5 : match ctr with | .local_ .. => True | _ => False)
    (h6 : ∀ evt, evt ∈ cst.sched.pendingm → (codec.dec evt.msg).isSome) :
    (let tt := treeFrom2 t1 t2
     let H := tt.prog.handle codec
     let cst'' := Network.nextState crypto addr H cst ctr
     ∀ evt, evt ∈ cst''.sched.pendingm → (codec.dec evt.msg).isSome) ∧
    (let tt := treeFrom2 t1 t2
     let H := tt.prog.handle codec
     let h1 := t1.prog.handle (SumCodec2.codec1 codec)
     let h2 := t2.prog.handle (SumCodec2.codec2 codec)
     let cst' := Network.nextState crypto addr H cst ctr
     JoinNetwork2Sum.projState1 codec cst' =
       Network.nextState crypto addr h1 (JoinNetwork2Sum.projState1 codec cst)
         (AbstractProtocol2Sum.lockstep1 codec ctr) ∧
     JoinNetwork2Sum.projState2 codec cst' =
       Network.nextState crypto addr h2 (JoinNetwork2Sum.projState2 codec cst)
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
  by_cases hok : Network.TransitionOk cst (.local_ dest ctx l)
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hok.2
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
      JoinNetwork2Implementation.nextState_local_ok crypto _ _ _
        dest ctx.first l1 (tok1.1 hok) _ hn1,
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
    have shd1 : (JoinNetwork2Sum.scheduleFor (SumCodec2.codec1 codec)
        cst.sched).shared =
        NetworkAbstraction.signedFilter (SumCodec2.codec1 codec)
          cst.sched.shared := rfl
    have shd2 : (JoinNetwork2Sum.scheduleFor (SumCodec2.codec2 codec)
        cst.sched).shared =
        NetworkAbstraction.signedFilter (SumCodec2.codec2 codec)
          cst.sched.shared := rfl
    simp only [JoinNetwork2Implementation.localInput,
      JoinNetwork2Sum.projState1,
      JoinNetwork2Sum.projState2, ph1, ph2, sg1, sg2, shd1, shd2, treeFrom2,
      ProgramBuilderSum2.fold2, ProgramBuilderSum2.handle2, ev1, ev2]
    generalize Network.transitionEvent crypto
        (Network.Transition.local_ dest ctx.first l1) = E1
    generalize Network.transitionEvent crypto
        (Network.Transition.local_ dest ctx.second l2) = E2
    obtain ⟨-, b1, c1, -⟩ :=
      handle_canonical (t1.prog.handle (SumCodec2.codec1 codec)) crypto
      _ _ n.1 ctx.first ctx.first E1 (Network.honestNodes cst.nodes)
      cst.sched.signed _ cst.sched.shared _ ∅ v1 (signedFilter_idem _ _)
      (signedFilter_idem _ _)
    obtain ⟨a2, -, -, -⟩ :=
      handle_canonical (t2.prog.handle (SumCodec2.codec2 codec)) crypto
      _ _ n.2 ctx.second ctx.second E2 (Network.honestNodes cst.nodes)
      cst.sched.signed
      cst.sched.signed
      cst.sched.shared cst.sched.shared
      (t1.prog.handle (SumCodec2.codec1 codec) n.1
        { sys := (Network.procedures crypto
            (Network.honestNodes cst.nodes) cst.sched.signed cst.sched.shared),
          env := ∅, ctx := ctx.first, evt := E1 }).2
      v2 rfl rfl
    obtain ⟨-, b2, c2, -⟩ :=
      handle_canonical (t2.prog.handle (SumCodec2.codec2 codec)) crypto
      _ _ n.2 ctx.second ctx.second E2 (Network.honestNodes cst.nodes)
      cst.sched.signed _ cst.sched.shared _ ∅ v2 (signedFilter_idem _ _)
      (signedFilter_idem _ _)
    rw [b1, b2, a2]
    simp only [Finset.empty_union]
    generalize (t1.prog.handle (SumCodec2.codec1 codec) n.1
      { sys := (Network.procedures crypto
          (Network.honestNodes cst.nodes) cst.sched.signed cst.sched.shared),
        env := ∅, ctx := ctx.first, evt := E1 }) = X1
      at c1 ⊢
    generalize (t2.prog.handle (SumCodec2.codec2 codec) n.2
      { sys := (Network.procedures crypto
          (Network.honestNodes cst.nodes) cst.sched.signed cst.sched.shared),
        env := ∅, ctx := ctx.second, evt := E2 }) = X2
      at c2 ⊢
    obtain ⟨u1, u2⟩ :=
        JoinNetwork2Sum.proj_nodes_update cst.nodes dest (X1.1, X2.1) hd
    obtain ⟨s1, s2⟩ := schedTransmit_project crypto (addr := addr) codec
      (Network.schedHandle cst.sched (Network.Transition.local_ dest ctx l))
        (X1.2) (X2.2) dest h3
      c1 c2
    refine ⟨?_, ?_, ?_⟩
    · intro evt he
      simp only [Network.schedTransmit] at he
      rcases Finset.mem_union.1 he with he | he
      · exact h6 evt (schedHandle_pending_subset _ _ he)
      rw [transmitMessages_union] at he
      rcases Finset.mem_union.1 he with he | he
      · exact (buffer_projection1 crypto (addr := addr) codec X1.2 dest h3
          c1).2.2.2.2 evt he
      · exact (buffer_projection2 crypto (addr := addr) codec X2.2 dest h3
          c2).2.2.2.2 evt he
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

theorem transition_local {M1 M2 C1 C2 NN AS1 AS2 AN1 AN2 AT1 AT2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctx0 : JoinProgram2Sum.X2 C1 C2)
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 AS1 AS2)
        (JoinProgram2Sum.X2 AN1 AN2))
    (dest : Nat) (c : JoinProgram2Sum.X2 C1 C2) (l : Network.LocalTransition NN)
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
    (hS2 : AbstractProtocol2Sum.state2 (concatState2 s1 s2) = s2) :
    ProofBuilder.next (AbstractProtocol2Sum.extra codec ctx0 extra1' extra2')
        (AbstractProtocol2Sum.node codec ctx0 node1' node2')
        (concatState2 s1 s2) tr =
      concatState2 (ProofBuilder.next extra1' node1' s1
            (AbstractProtocol2Sum.transition1 codec ctx0
              (concatState2 s1 s2) tr)) (ProofBuilder.next extra2' node2' s2
            (AbstractProtocol2Sum.transition2 codec ctx0
              (concatState2 s1 s2) tr)) := by
  have hl := AbstractProtocol2Implementation.honestNodes_eq_length h12
  obtain ⟨base, a⟩ := tr
  cases base with
  | global g =>
    have e1 : (AbstractProtocol2Sum.transition1 codec ctx0 (concatState2 s1 s2)
        ⟨.global g, a⟩).base = (.global g : Network.Transition C1 NN) := rfl
    have e2 : (AbstractProtocol2Sum.transition2 codec ctx0 (concatState2 s1 s2)
        ⟨.global g, a⟩).base = (.global g : Network.Transition C2 NN) := rfl
    cases g with
    | noop => simp only [ProofBuilder.next, e1, e2]
  | local_ dest c l =>
    obtain ⟨⟨c1, l1, e1⟩, ⟨c2, l2, e2⟩⟩ :=
        transition_local codec ctx0 (concatState2 s1 s2) dest c l a
    simp only [ProofBuilder.next, e1, e2, AbstractProtocol2Sum.extra, hS1, hS2]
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
      rcases hx1 : s1.nodes[i]? with _ | _ | v1 <;>
        rcases hx2 : s2.nodes[i]? with _ | _ | v2 <;>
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
    (crypto : Cryptosystem NN) (addr : Network.Addresses crypto.members)
    (params : List (Option (PP1 × PP2)))
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (cst : Network.State (N1 × N2))
    (ctr : Network.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN) :
    Network.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN :=
  AbstractProtocol2Sum.wrapTransition (⟨t1.spec.vx.ctx0,
      t2.spec.vx.ctx0⟩ : JoinProgram2Sum.X2 S1.Context S2.Context)
    (((treeFrom2 t1 t2).ref crypto addr params codec).st cst) ctr

theorem transition_eq {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} (t1 : ProofBuilder.Tree N1 NN O1 S1)
    (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : Network.Addresses crypto.members}
    (params : List (Option (PP1 × PP2)))
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (cst : Network.State (N1 × N2))
    (ctr : Network.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN) :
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
  constructor <;> rfl

theorem lockstep_ctx {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (d : Nat)
    (c c' : JoinProgram2Sum.X2 C1 C2) (l : Network.LocalTransition NN) :
    (∃ l1, AbstractProtocol2Sum.lockstep1 codec (.local_ d c l) =
      .local_ d c.first l1 ∧
      AbstractProtocol2Sum.lockstep1 codec (.local_ d c' l) =
        .local_ d c'.first l1) ∧
    (∃ l2, AbstractProtocol2Sum.lockstep2 codec (.local_ d c l) =
      .local_ d c.second l2 ∧
      AbstractProtocol2Sum.lockstep2 codec (.local_ d c' l) =
        .local_ d c'.second l2) := by
  rcases l with _ | ⟨s, m, ps⟩
  · exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
  · simp only [AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2]
    rcases codec.dec
        m with _ | ⟨x⟩ | ⟨x⟩ <;> exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

theorem step_project {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (cst : Network.State (N1 × N2))
    (ctr : Network.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN)
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params)
      (hx1 : ProofBuilder.CrossInvar crypto
      (t1.spec.vx.Qyp crypto (SumCodec2.codec1 codec) (t1.priv crypto))
        (t1.prog.iface) (SumCodec2.codec1 codec)
      (JoinNetwork2Sum.projState1 codec cst)
      ((t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).st
        (JoinNetwork2Sum.projState1 codec cst)))
    (hx2 : ProofBuilder.CrossInvar crypto
      (t2.spec.vx.Qyp crypto (SumCodec2.codec2 codec) (t2.priv crypto))
        (t2.prog.iface) (SumCodec2.codec2 codec)
      (JoinNetwork2Sum.projState2 codec cst)
      ((t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)).st
        (JoinNetwork2Sum.projState2 codec cst)))
    (hpend : ∀ evt, evt ∈ cst.sched.pendingm → (codec.dec evt.msg).isSome) :
    (∀ evt, evt ∈
        (Network.nextState crypto addr ((treeFrom2 t1 t2).prog.handle codec) cst
      ctr).sched.pendingm → (codec.dec evt.msg).isSome) ∧
    JoinNetwork2Sum.projState1 codec
        (Network.nextState crypto addr ((treeFrom2 t1 t2).prog.handle codec) cst
            ctr) =
      Network.nextState crypto addr (t1.prog.handle (SumCodec2.codec1 codec))
        (JoinNetwork2Sum.projState1 codec cst)
        (AbstractProtocol2Sum.lockstep1 codec
            (wTr t1 t2 crypto addr params codec cst ctr)) ∧
    JoinNetwork2Sum.projState2 codec
        (Network.nextState crypto addr ((treeFrom2 t1 t2).prog.handle codec) cst
            ctr) =
      Network.nextState crypto addr (t2.prog.handle (SumCodec2.codec2 codec))
        (JoinNetwork2Sum.projState2 codec cst)
        (AbstractProtocol2Sum.lockstep2 codec
            (wTr t1 t2 crypto addr params codec cst ctr)) := by
  rcases ctr with g | ⟨d, c, l⟩
  · rcases g with _ | _
    have hw : wTr t1 t2 crypto addr params codec cst (.global .noop) =
        .global .noop := by
      simp only [wTr, AbstractProtocol2Sum.wrapTransition]
    obtain ⟨-, -, e1, e2, ep⟩ :=
      step_commute_global t1 t2 crypto codec cst (.global .noop)
      ((t1.prog.handle (SumCodec2.codec1 codec)))
        ((t2.prog.handle (SumCodec2.codec2 codec)))
      (((treeFrom2 t1 t2).prog.handle codec)) trivial trivial
    rw [hw, ep]
    exact ⟨hpend, e1, e2⟩
  · obtain ⟨pd, e1, e2⟩ :=
      step_commute_local t1 t2 crypto codec params cst (.local_ d c l) h1 h2
      h3 h4 trivial hpend
    obtain ⟨tok1, tok2, -⟩ :=
        transitionOk_agree codec cst (.local_ d c l) trivial
    by_cases hok : Network.TransitionOk cst (.local_ d c l)
    · obtain ⟨-, -, hl, hh⟩ :=
          crossInvar_invert crypto codec cst _ _ _ _ _ _ hx1 hx2
      have hl :
          (((treeFrom2 t1 t2).ref crypto addr params codec).st
              cst).nodes.length =
          cst.nodes.length := hl
      have hh : ProofBuilder.honestNodes
          (((treeFrom2 t1 t2).ref crypto addr params codec).st cst).nodes =
          ProofBuilder.honestNodes cst.nodes := hh
      have hd : d <
          (((treeFrom2 t1 t2).ref crypto addr params codec).st
              cst).nodes.length :=
          by rw [hl]; exact hok.1
      have hs : ((((treeFrom2 t1 t2).ref crypto addr params codec).st
          cst).nodes[d]!).isSome := by
        have := AbstractProtocol2Implementation.honestNodes_eq_isSome
            hh d hd (hl ▸ hd)
        rw [getElem!_pos _ d hd]
        rw [this, ← getElem!_pos cst.nodes d (hl ▸ hd)]
        exact hok.2
      have hw : wTr t1 t2 crypto addr params codec cst (.local_ d c l) =
          .local_ d c l := by
        simp only [wTr, AbstractProtocol2Sum.wrapTransition]
        simp only [hd, hs, and_self, ↓reduceIte]
      rw [hw]
      exact ⟨pd, e1, e2⟩
    · obtain ⟨c', hw⟩ :
          ∃ c', wTr t1 t2 crypto addr params codec cst (.local_ d c l) =
          .local_ d c' l := by
        simp only [wTr, AbstractProtocol2Sum.wrapTransition]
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
    (crypto : Cryptosystem NN) {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (cst : Network.State (N1 × N2))
    (ctr : Network.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN)
    (x1 : ProofBuilder.CrossInvar crypto
      (t1.spec.vx.Qyp crypto (SumCodec2.codec1 codec) (t1.priv crypto))
        (t1.prog.iface) (SumCodec2.codec1 codec)
      (JoinNetwork2Sum.projState1 codec cst)
      ((t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).st
        (JoinNetwork2Sum.projState1 codec cst)))
    (x2 : ProofBuilder.CrossInvar crypto
      (t2.spec.vx.Qyp crypto (SumCodec2.codec2 codec) (t2.priv crypto))
        (t2.prog.iface) (SumCodec2.codec2 codec)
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
  obtain ⟨hS1, hS2, -⟩ := crossInvar_invert crypto codec cst _ _ _ _ _ _ x1 x2
  obtain ⟨ta1, ta2⟩ := transition_eq t1 t2 crypto params codec cst ctr
  obtain ⟨h1, h2⟩ := AbstractProtocol2Sum.contextStep_parts t1.spec.vx
    t2.spec.vx t1.ContextStep t2.ContextStep crypto codec _ _ _ hcond
  rw [ta1] at h1
  rw [ta2] at h2
  have est : ((treeFrom2 t1 t2).ref crypto addr params codec).st cst =
      concatState2
          ((t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).st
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
    (crypto : Cryptosystem NN) {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (cst : Network.State (N1 × N2))
    (ctr : Network.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN)
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    let tt := treeFrom2 t1 t2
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
  obtain ⟨hS1, hS2, -, -⟩ :=
      crossInvar_invert crypto codec cst _ _ _ _ _ _ x1 x2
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
  have hN := next_concat2 crypto codec
    (⟨t1.spec.vx.ctx0,
      t2.spec.vx.ctx0⟩ : JoinProgram2Sum.X2 S1.Context S2.Context)
    (t1.spec.vx.extra' crypto (SumCodec2.codec1 codec) (t1.priv crypto))
      (t2.spec.vx.extra' crypto (SumCodec2.codec2 codec) (t2.priv crypto))
    (t1.spec.vx.node' crypto (SumCodec2.codec1 codec) (t1.priv crypto))
      (t2.spec.vx.node' crypto (SumCodec2.codec2 codec) (t2.priv crypto))
    _ _ (NetworkAbstraction.interpretTransition
      ((treeFrom2 t1 t2).ref crypto addr params codec).tr cst ctr) h12 hS1 hS2
  have est : ((treeFrom2 t1 t2).ref crypto addr params codec).st cst =
      concatState2
          ((t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).st
          (JoinNetwork2Sum.projState1 codec cst))
        ((t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)).st
          (JoinNetwork2Sum.projState2 codec cst)) := rfl
  rw [est] at ta1 ta2
  rw [ta1, ta2] at hN
  generalize wTr t1 t2 crypto addr params codec cst ctr =
      w at e1 e2 hN hcp1 hcp2
  have A1 := rl1 (JoinNetwork2Sum.projState1 codec cst)
    (AbstractProtocol2Sum.lockstep1 codec w) ⟨hcp1, v1⟩
  have A2 := rl2 (JoinNetwork2Sum.projState2 codec cst)
    (AbstractProtocol2Sum.lockstep2 codec w) ⟨hcp2, v2⟩
  have B1 := ion1 (JoinNetwork2Sum.projState1 codec cst)
    (AbstractProtocol2Sum.lockstep1 codec w) ⟨v1, x1, hcp1⟩
  have B2 := ion2 (JoinNetwork2Sum.projState2 codec cst)
    (AbstractProtocol2Sum.lockstep2 codec w) ⟨v2, x2, hcp2⟩
  have A1' :
        (t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).Invar
        (Network.nextState crypto addr (t1.prog.handle (SumCodec2.codec1 codec))
          (JoinNetwork2Sum.projState1 codec cst)
            (AbstractProtocol2Sum.lockstep1 codec w)) ∧
      (t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).st
        (Network.nextState crypto addr (t1.prog.handle (SumCodec2.codec1 codec))
          (JoinNetwork2Sum.projState1 codec cst)
            (AbstractProtocol2Sum.lockstep1 codec w)) =
      ProofBuilder.next
        (t1.spec.vx.extra' crypto (SumCodec2.codec1 codec) (t1.priv crypto))
        (t1.spec.vx.node' crypto (SumCodec2.codec1 codec) (t1.priv crypto))
        ((t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).st
          (JoinNetwork2Sum.projState1 codec cst))
        (NetworkAbstraction.interpretTransition
          (t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).tr
          (JoinNetwork2Sum.projState1 codec cst)
            (AbstractProtocol2Sum.lockstep1 codec w)) :=
    A1
  have A2' :
        (t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)).Invar
        (Network.nextState crypto addr (t2.prog.handle (SumCodec2.codec2 codec))
          (JoinNetwork2Sum.projState2 codec cst)
            (AbstractProtocol2Sum.lockstep2 codec w)) ∧
      (t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)).st
        (Network.nextState crypto addr (t2.prog.handle (SumCodec2.codec2 codec))
          (JoinNetwork2Sum.projState2 codec cst)
            (AbstractProtocol2Sum.lockstep2 codec w)) =
      ProofBuilder.next
        (t2.spec.vx.extra' crypto (SumCodec2.codec2 codec) (t2.priv crypto))
        (t2.spec.vx.node' crypto (SumCodec2.codec2 codec) (t2.priv crypto))
        ((t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)).st
          (JoinNetwork2Sum.projState2 codec cst))
        (NetworkAbstraction.interpretTransition
          (t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)).tr
          (JoinNetwork2Sum.projState2 codec cst)
            (AbstractProtocol2Sum.lockstep2 codec w)) :=
    A2
  have B1' : ProofBuilder.CrossInvar crypto
      (t1.spec.vx.Qyp crypto (SumCodec2.codec1 codec) (t1.priv crypto))
        t1.prog.iface (SumCodec2.codec1 codec)
      (Network.nextState crypto addr (t1.prog.handle (SumCodec2.codec1 codec))
        (JoinNetwork2Sum.projState1 codec cst)
          (AbstractProtocol2Sum.lockstep1 codec w))
      ((t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).st
        (Network.nextState crypto addr (t1.prog.handle (SumCodec2.codec1 codec))
          (JoinNetwork2Sum.projState1 codec cst)
            (AbstractProtocol2Sum.lockstep1 codec w))) := by
    rw [A1'.2]
    have hb :
        Network.nextState crypto addr (t1.prog.handle (SumCodec2.codec1 codec))
        (JoinNetwork2Sum.projState1 codec cst)
          (AbstractProtocol2Sum.lockstep1 codec w) =
        Network.next crypto addr (t1.prog.handle (SumCodec2.codec1 codec))
          (JoinNetwork2Sum.projState1 codec cst)
          (NetworkAbstraction.interpretTransition
            (t1.ref crypto addr (params1 params) (SumCodec2.codec1 codec)).tr
            (JoinNetwork2Sum.projState1 codec cst)
            (AbstractProtocol2Sum.lockstep1 codec w)).base := by
      simp only [Network.next, NetworkAbstraction.interpretTransition]
    rw [hb]
    exact B1
  have B2' : ProofBuilder.CrossInvar crypto
      (t2.spec.vx.Qyp crypto (SumCodec2.codec2 codec) (t2.priv crypto))
        t2.prog.iface (SumCodec2.codec2 codec)
      (Network.nextState crypto addr (t2.prog.handle (SumCodec2.codec2 codec))
        (JoinNetwork2Sum.projState2 codec cst)
          (AbstractProtocol2Sum.lockstep2 codec w))
      ((t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)).st
        (Network.nextState crypto addr (t2.prog.handle (SumCodec2.codec2 codec))
          (JoinNetwork2Sum.projState2 codec cst)
            (AbstractProtocol2Sum.lockstep2 codec w))) := by
    rw [A2'.2]
    have hb :
        Network.nextState crypto addr (t2.prog.handle (SumCodec2.codec2 codec))
        (JoinNetwork2Sum.projState2 codec cst)
          (AbstractProtocol2Sum.lockstep2 codec w) =
        Network.next crypto addr (t2.prog.handle (SumCodec2.codec2 codec))
          (JoinNetwork2Sum.projState2 codec cst)
          (NetworkAbstraction.interpretTransition
            (t2.ref crypto addr (params2 params) (SumCodec2.codec2 codec)).tr
            (JoinNetwork2Sum.projState2 codec cst)
            (AbstractProtocol2Sum.lockstep2 codec w)).base := by
      simp only [Network.next, NetworkAbstraction.interpretTransition]
    rw [hb]
    exact B2
  have hc : (SimpleNetwork.spec eprog crypto addr params).next cst ctr =
      Network.nextState crypto addr ((treeFrom2 t1 t2).prog.handle codec) cst
        ctr := rfl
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
    (crypto : Cryptosystem NN) {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (cst : Network.State (N1 × N2))
    (ctr : Network.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN)
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    let tt := treeFrom2 t1 t2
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
  have R :=
      composition2_refinesLocal t1 t2 crypto codec params cst ctr h1 h2 h3 h4
  intro tt vx tspec txinvar eprog eref
  simp only [SimpleInductive.SemirefinesLocal] at R
  simp only [NetworkAbstraction.InvarOkNextAt]
  rintro ⟨hinv, -, hcond⟩
  obtain ⟨hinv', hst⟩ := R ⟨hcond, hinv⟩
  obtain ⟨-, -, y1, y2, -⟩ := hinv'
  have hx := crossInvar2 t1 t2 crypto codec params _ _ _ h1 h2 h3 h4 y1 y2
  have hb : Network.next crypto addr eprog.handle cst
      (NetworkAbstraction.interpretTransition eref.tr cst ctr).base =
      Network.next crypto addr eprog.handle cst ctr := rfl
  simp only [NetworkAbstraction.interpretState, AbstractNetwork.nextHelper]
  rw [hb]
  have hst' : (tspec codec).next (eref.st cst)
      (NetworkAbstraction.interpretTransition eref.tr cst ctr) =
      eref.st (Network.next crypto addr eprog.handle cst ctr) := hst.symm
  rw [hst']
  exact hx

theorem fair_transfer {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} (t1 : ProofBuilder.Tree N1 NN O1 S1)
    (t2 : ProofBuilder.Tree N2 NN O2 S2) (crypto : Cryptosystem NN)
    {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (cst : Network.State (N1 × N2))
    (ctr : Network.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN)
    (task : Network.Task) : (SimpleNetwork.Fair task cst ctr →
      SimpleNetwork.Fair task (JoinNetwork2Sum.projState1 codec cst)
        (AbstractProtocol2Sum.lockstep1 codec
            (wTr t1 t2 crypto addr params codec cst ctr))) ∧
    (SimpleNetwork.Fair task cst ctr →
      SimpleNetwork.Fair task (JoinNetwork2Sum.projState2 codec cst)
        (AbstractProtocol2Sum.lockstep2 codec
            (wTr t1 t2 crypto addr params codec cst ctr))) := by
  rcases ctr with g | ⟨d, c, l⟩
  · have hw : wTr t1 t2 crypto addr params codec cst (.global g) =
        .global g := by simp only [wTr, AbstractProtocol2Sum.wrapTransition]
    rw [hw]
    exact JoinNetwork2Sum.fair_project_global codec cst (.global g) task trivial
  · obtain ⟨c', hw⟩ :
        ∃ c', wTr t1 t2 crypto addr params codec cst (.local_ d c l) =
        .local_ d c' l := by
      simp only [wTr, AbstractProtocol2Sum.wrapTransition]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    rw [hw]
    exact JoinNetwork2Sum.fair_project_local codec cst (.local_ d c l)
      (.local_ d c' l) task trivial trivial rfl rfl

theorem composition2_refinesTask {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2)))
    (atask : ProofBuilder.AbstractTask (JoinProgram2Sum.U2 S1.Task S2.Task))
    (cst : Network.State (N1 × N2))
    (ctr : Network.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN)
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    let tt := treeFrom2 t1 t2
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
  obtain ⟨i1, i2, p1, p2, o1, o2⟩ :=
      component_okFor t1 t2 crypto codec params h1 h2 h3 h4
  obtain ⟨-, -, -, ⟨-, -, -, rt1⟩, -, -, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨-, -, -, ⟨-, -, -, rt2⟩, -, -, -⟩ := o2 ⟨p2, i2⟩
  intro tt vx tspec eprog eref
  obtain ⟨ta1, ta2⟩ := transition_eq t1 t2 crypto params codec cst ctr
  have hp : eref.Invar cst → JoinNetwork2Sum.projState1 codec
        ((SimpleNetwork.spec eprog crypto addr params).next cst ctr) =
        Network.nextState crypto addr (t1.prog.handle (SumCodec2.codec1 codec))
          (JoinNetwork2Sum.projState1 codec cst)
          (AbstractProtocol2Sum.lockstep1 codec
              (wTr t1 t2 crypto addr params codec cst ctr)) ∧
      JoinNetwork2Sum.projState2 codec
        ((SimpleNetwork.spec eprog crypto addr params).next cst ctr) =
        Network.nextState crypto addr (t2.prog.handle (SumCodec2.codec2 codec))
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
    obtain ⟨a, b, -⟩ := crossInvar_invert crypto codec cst _ _ _ _ _ _ x1 x2
    exact ⟨a, b⟩
  have fc1 := fun task =>
        (fair_transfer (addr := addr) t1 t2 crypto codec params cst ctr task).1
  have fc2 := fun task =>
        (fair_transfer (addr := addr) t1 t2 crypto codec params cst ctr task).2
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
    (crypto : Cryptosystem NN) {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    let tt := treeFrom2 t1 t2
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
    (crypto : Cryptosystem NN) {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    let tt := treeFrom2 t1 t2
    let vx := tt.spec.vx
    let txinvar := ProofBuilder.CrossInvar crypto
      (vx.Qyp crypto codec (tt.priv crypto)) (tt.prog.iface)
    let prog := ProofBuilder.networkProgram tt.prog
    let eref := tt.ref crypto addr params codec
    NetworkAbstraction.InvarOkInit crypto codec params eref.st
      prog.init txinvar := by
  obtain ⟨i1, i2, p1, p2, o1, o2⟩ :=
    component_okFor t1 t2 crypto codec params h1 h2 h3 h4
  obtain ⟨-, -, -, ⟨-, -, -, -⟩, ioi1, -, -⟩ := o1 ⟨p1, i1⟩
  obtain ⟨-, -, -, ⟨-, -, -, -⟩, ioi2, -, -⟩ := o2 ⟨p2, i2⟩
  rintro tt vx txinvar prog eref cst ⟨hinit, -⟩
  obtain ⟨⟨hsg, hsh, hpe⟩, hnodes⟩ := hinit
  have hsg' : cst.sched.signed = ∅ := Finset.card_eq_zero.1 hsg
  have hsh' : cst.sched.shared = ∅ := Finset.card_eq_zero.1 hsh
  have hpe' : cst.sched.pendingm = ∅ := Finset.card_eq_zero.1 hpe
  obtain ⟨n1, n2⟩ := initNodes_project t1.prog.init t2.prog.init params
  have hI1 : Network.Init t1.prog.init (params1 params)
      (JoinNetwork2Sum.projState1 codec cst) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp [JoinNetwork2Sum.projState1, JoinNetwork2Sum.scheduleFor, hsg',
        NetworkAbstraction.signedFilter]
    · simp [JoinNetwork2Sum.projState1, JoinNetwork2Sum.scheduleFor, hsh',
        NetworkAbstraction.signedFilter]
    · simp [JoinNetwork2Sum.projState1, JoinNetwork2Sum.scheduleFor, hpe',
        JoinNetwork2Sum.pendingFor]
    · simp only [JoinNetwork2Sum.projState1]
      rw [← n1, hnodes]
      rfl
  have hI2 : Network.Init t2.prog.init (params2 params)
      (JoinNetwork2Sum.projState2 codec cst) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp [JoinNetwork2Sum.projState2, JoinNetwork2Sum.scheduleFor, hsg',
        NetworkAbstraction.signedFilter]
    · simp [JoinNetwork2Sum.projState2, JoinNetwork2Sum.scheduleFor, hsh',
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
    (crypto : Cryptosystem NN) {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (cst : Network.State (N1 × N2))
    (ctr : Network.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN)
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params)
    (h5 : match ctr with | .global _ => True | _ => False) :
    let tt := treeFrom2 t1 t2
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
      cst ctr :=
  invarOkNext_core t1 t2 crypto codec params cst ctr h1 h2 h3 h4

theorem composition2_invarOkNext_local
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (cst : Network.State (N1 × N2))
    (ctr : Network.Transition (JoinProgram2Sum.X2 S1.Context S2.Context) NN)
    (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params)
    (h5 : match ctr with | .local_ .. => True | _ => False) :
    let tt := treeFrom2 t1 t2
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
      cst ctr :=
  invarOkNext_core t1 t2 crypto codec params cst ctr h1 h2 h3 h4

theorem composition2_invarOkNext {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    let tt := treeFrom2 t1 t2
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
  cases ctr with
  | global g =>
    exact composition2_invarOkNext_global t1 t2 crypto (addr := addr) codec
        params cst _ h1
        h2 h3 h4 trivial
  | local_ d c l =>
    exact composition2_invarOkNext_local t1 t2 crypto (addr := addr) codec
        params cst _ h1
        h2 h3 h4 trivial

theorem composition2_programHandleValid
    {PP1 N1 M1 PC1 O1 PP2 N2 M2 PC2 O2 NN : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 M1}
    {S2 : ProofBuilder.Sig PP2 PC2 M2} [DecidableEq M1] [DecidableEq M2]
    (t1 : ProofBuilder.Tree N1 NN O1 S1) (t2 : ProofBuilder.Tree N2 NN O2 S2)
    (crypto : Cryptosystem NN) {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    let tt := treeFrom2 t1 t2
    let vx := tt.spec.vx
    let prog := ProofBuilder.networkProgram tt.prog
    let eprog := (ProgramCodec.program prog codec)
    NetworkAbstraction.ProgramHandleValid eprog.handle crypto codec
      vx.Eqvctx := by
  obtain ⟨i1, i2, p1, p2, o1, o2⟩ :=
    component_okFor t1 t2 crypto codec params h1 h2 h3 h4
  obtain ⟨-, -, -, -, -, -, v1⟩ := o1 ⟨p1, i1⟩
  obtain ⟨-, -, -, -, -, -, v2⟩ := o2 ⟨p2, i2⟩
  intro tt vx prog eprog node inputb ctx honest signed shared
  obtain ⟨sys0, env, cx, evt⟩ := inputb
  have hv : ({ Network.procedures crypto honest signed shared with
      verify := Network.verifyKey crypto honest
                (NetworkAbstraction.signedFilter codec signed),
      threshold := (Network.procedures crypto honest signed
                (NetworkAbstraction.signedFilter codec shared)).threshold } :
        Async.Runtime.Procedures Buffer LazySignature) =
      (Network.procedures crypto honest
          (NetworkAbstraction.signedFilter codec signed)
          (NetworkAbstraction.signedFilter codec shared)) := rfl
  simp only [NetworkAbstraction.ProgramHandleValidAt, eprog, prog, tt,
    ProgramCodec.program, ProofBuilder.networkProgram, treeFrom2,
    ProgramBuilderSum2.fold2, ProgramBuilderSum2.handle2, hv]
  generalize ProgramBuilderSum2.eventFor codec.dec 1 evt = e1
  generalize ProgramBuilderSum2.eventFor codec.dec 2 evt = e2
  obtain ⟨a1, b1, c1, d1⟩ :=
    handle_canonical (t1.prog.handle (SumCodec2.codec1 codec))
    crypto _ _ node.1 cx.first ctx.first e1 honest signed
    (NetworkAbstraction.signedFilter codec signed) shared
    (NetworkAbstraction.signedFilter codec shared) (env) v1
    (JoinNetwork2Sum.signedFilter_absorb1 codec signed)
    (JoinNetwork2Sum.signedFilter_absorb1 codec shared)
  generalize hB1 : t1.prog.handle (SumCodec2.codec1 codec) node.1
    { sys := (Network.procedures crypto honest signed shared),
        env := ∅, ctx := cx.first, evt := e1 } = B1
    at a1 b1 c1 d1 ⊢
  obtain ⟨a2, b2, c2, d2⟩ :=
    handle_canonical (t2.prog.handle (SumCodec2.codec2 codec))
    crypto _ _ node.2 cx.second ctx.second e2 honest signed
    (NetworkAbstraction.signedFilter codec signed) shared
    (NetworkAbstraction.signedFilter codec shared) (env ∪ B1.2) v2
    (JoinNetwork2Sum.signedFilter_absorb2 codec signed)
    (JoinNetwork2Sum.signedFilter_absorb2 codec shared)
  obtain ⟨a2', -, -, -⟩ :=
    handle_canonical (t2.prog.handle (SumCodec2.codec2 codec))
    crypto _ _ node.2 cx.second ctx.second e2 honest signed
    (NetworkAbstraction.signedFilter codec signed) shared
    (NetworkAbstraction.signedFilter codec shared) B1.2 v2
    (JoinNetwork2Sum.signedFilter_absorb2 codec signed)
    (JoinNetwork2Sum.signedFilter_absorb2 codec shared)
  generalize hB2 : t2.prog.handle (SumCodec2.codec2 codec) node.2
    { sys := (Network.procedures crypto honest signed shared),
        env := ∅, ctx := cx.second, evt := e2 } = B2
    at a2 b2 c2 d2 a2' ⊢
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
    (crypto : Cryptosystem NN) {addr : Network.Addresses crypto.members}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (params : List (Option (PP1 × PP2))) (h1 : ProofBuilderImplementation.Ok t1)
    (h2 : ProofBuilderImplementation.Ok t2) (h3 : Codec.Invertible codec)
    (h4 : (treeFrom2 t1 t2).Admits (crypto.directory addr) params) :
    let tt := treeFrom2 t1 t2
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
  refine ⟨?_, ?_, ?_⟩
  · exact SumCodec2.fold2Codec_invertible _ _ h1.1 h2.1
  · exact ProgramBuilderSum2.emptyIsInit_from2 _ _ h1.2.1 h2.2.1
  · rintro crypto addr codec params ⟨hp, hi⟩
    obtain ⟨r, qv⟩ := query_conjuncts2 t1 t2 crypto codec params h1 h2 hi hp
    exact ⟨r, queryEquivalence2 t1 t2 crypto codec params h1 h2 hi hp, qv,
      composition2 t1 t2 crypto codec params h1 h2 hi hp⟩

end Async.ProofBuilderAux2
