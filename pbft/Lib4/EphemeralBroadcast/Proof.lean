import Lib4.EphemeralBroadcast.Node
import Lib4.EphemeralBroadcast.Query
import Lib4.EphemeralBroadcast.Task
import Framework.Link.ParamsProof
import Framework.Linkaux.OkFrom

open Runtime (NodeID Time Event)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace EphemeralBroadcastRestriction

def Traverses {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (aparams : List (Option EphemeralBroadcastAPI.Parameters)) : Prop :=
  let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
    (Nonce := Nonce)
  let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
    (Nonce := Nonce)
  let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
    (Nonce := Nonce)
  let cparams :=
    ProofBuilder.mapParams EphemeralBroadcastImplementation.pp aparams

  ProofBuilder.TransparentSemiReducedConditions crypto codec
    (refinement pcall aparams crypto) EphemeralBroadcastImplementation.context
      EphemeralBroadcastImplementation.interface cparams aparams
    (AbstractProtocol3.spec spec1 spec2 spec3) pcall
    AbstractEphemeralBroadcast.spec (interpretPrivateCall pcall)
    (AbstractProtocol3.contextStep spec1 spec2 spec3
      AbstractPreprepare.contextStep
      AbstractEphemeralVote.contextStep AbstractEphemeralVote.contextStep)
    AbstractEphemeralBroadcast.contextStep

theorem nowEnterViewEquivalence :
    (∀ qy qy', AbstractEphemeralBroadcast.NowEnterViewEquivalence qy qy' ↔
      AbstractEphemeralBroadcast.NowEnterViewEquivalence qy' qy) ∧
    (∀ qy qy' qy'', AbstractEphemeralBroadcast.NowEnterViewEquivalence qy qy' ∧
      AbstractEphemeralBroadcast.NowEnterViewEquivalence qy' qy'' →
        AbstractEphemeralBroadcast.NowEnterViewEquivalence qy qy'') := by
  have hsym :
      ∀ qy qy', AbstractEphemeralBroadcast.NowEnterViewEquivalence qy qy' →
      AbstractEphemeralBroadcast.NowEnterViewEquivalence qy' qy := by
    intro qy qy' h u u' o o' ⟨hu, ho⟩
    exact (h u' u o' o ⟨fun p => (hu p).symm, ho.symm⟩).symm
  refine ⟨fun qy qy' => ⟨hsym qy qy', hsym qy' qy⟩, ?_⟩
  rintro qy qy' qy'' ⟨h1, h2⟩ u u'' o o'' ⟨hu, ho⟩
  rw [h1 u u'' o o'' ⟨hu, ho⟩, h2 u'' u'' o'' o'' ⟨fun _ => rfl, rfl⟩]

theorem side_query_relation :
    Equivalence_.Relation AbstractEphemeralBroadcast.QueryEquivalence := by
  have ncsym :
      ∀ qy qy', AbstractEphemeralBroadcast.NowCommitEquivalence qy qy' →
      AbstractEphemeralBroadcast.NowCommitEquivalence qy' qy := by
    intro qy qy' h c c' hc
    exact (h c' c (fun pf => (hc pf).symm)).symm
  have ncrefl : ∀ c, AbstractEphemeralBroadcast.CheckViewProofEquivalence c c :=
    fun _ _ => rfl
  have hsym : ∀ qy qy', AbstractEphemeralBroadcast.QueryEquivalence qy qy' →
      AbstractEphemeralBroadcast.QueryEquivalence qy' qy := by
    rintro qy qy' ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1.symm, h2.symm, fun c => (h3 c).symm, fun c =>
      (h4 c).symm, ncsym _ _ h5,
      (nowEnterViewEquivalence.1 _ _).1 h6, h7.symm, h8.symm⟩
  refine ⟨fun qy qy' => ⟨hsym qy qy', hsym qy' qy⟩, ?_⟩
  rintro qy qy' qy''
      ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩⟩
  refine ⟨a1.trans b1, a2.trans b2, fun c => (a3 c).trans (b3 c), fun c =>
    (a4 c).trans (b4 c),
    ?_, nowEnterViewEquivalence.2 _ _ _ ⟨a6, b6⟩, a7.trans b7, a8.trans b8⟩
  intro c c'' hc
  rw [a5 c c'' hc, b5 c'' c'' (ncrefl c'')]

theorem side_queryValidCompatible {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) :
    ProofBuilder.QueryValidCompatible
      AbstractEphemeralBroadcast.QueryEquivalence
      (AbstractEphemeralBroadcast.QueryValid
        (interpretPrivateCall pcall0 codec) crypto codec) := by
  rintro st id evt qy qy' ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hq : qy = { qy' with nowPrepare := qy.nowPrepare } := by
    cases qy with
    | mk cl gp cp cc np nc nev ic gc =>
      simp only at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
      congr 1
      · funext u; exact h1
      · funext u; exact h2
      · funext c; ext u : 2; exact h3 c
      · funext c; ext u : 2; exact h4 c
      · funext c; exact h5 c c (fun _ => rfl)
      · funext u ok; exact h6 u u ok ok ⟨fun _ => rfl, rfl⟩
      · funext u; exact h7
      · funext u; exact h8
  rw [hq]
  exact Iff.rfl

theorem preprepare_queryEquivalence_eq (q q' : PreprepareAPI.Query)
    (h : AbstractPreprepare.QueryEquivalence q q') : q = q' := by
  obtain ⟨h1, h2⟩ := h
  cases q; cases q'
  simp only at h1 h2
  congr 1
  · funext u; exact h2
  · funext u; ext x : 2; exact h1 u u (fun _ => rfl)

theorem vote_queryEquivalence_eq (q q' : EphemeralVoteAPI.Query)
    (h : AbstractEphemeralVote.QueryEquivalence q q') : q = q' := by
  obtain ⟨h1, h2, h3, h4, h5, h7, h6⟩ := h
  cases q; cases q'
  simp only at h1 h2 h3 h4 h5 h6 h7
  congr 1
  · funext u; exact h1
  · funext c; ext u : 2; exact h3 c
  · ext u : 2; exact h2
  · funext u; exact h5 u u (fun _ => rfl)
  · funext c; exact h4 c c (fun _ => rfl)
  · funext u; exact h6
  · funext u; exact h7

theorem join_queryEquivalence_eq (qy qy' : Query)
    (h : AbstractProtocol3.Equivalence AbstractPreprepare.QueryEquivalence
      AbstractEphemeralVote.QueryEquivalence
        AbstractEphemeralVote.QueryEquivalence qy qy') : qy = qy' := by
  obtain ⟨h1, h2, h3⟩ := h
  cases qy; cases qy'
  simp only at h1 h2 h3
  rw [preprepare_queryEquivalence_eq _ _ h1, vote_queryEquivalence_eq _ _ h2,
    vote_queryEquivalence_eq _ _ h3]

theorem join_contextEquivalence_refl (ctx : Context) :
    AbstractProtocol3.Equivalence (fun c c' : PreprepareAPI.Context => c = c')
      (fun c c' : EphemeralVoteAPI.Context => c = c')
      (fun c c' : EphemeralVoteAPI.Context => c = c') ctx ctx :=
  ⟨rfl, rfl, rfl⟩

theorem queryEquivalence_refl (qy : EphemeralBroadcastAPI.Query) :
    AbstractEphemeralBroadcast.QueryEquivalence qy qy := by
  refine ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, rfl, rfl⟩
  · intro c c' hc
    have : c = c' := by funext pf; ext u; exact hc pf
    rw [this]
  · rintro u u' ok ok' ⟨hu, hok⟩
    have e1 : u = u' := by funext pf; ext x : 2; exact hu pf
    have e2 : ok = ok' := by ext x; exact hok
    rw [e1, e2]

theorem side_queryContextCompatible {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3)) :
    let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
     (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let vx := AbstractProtocol3.spec spec1 spec2 spec3
    ProofBuilder.QueryContextCompatible codec
      EphemeralBroadcastImplementation.context vx.Eqvqy vx.Eqvctx := by
  intro spec1 spec2 spec3 vx evt ctx qy qy' h
  rw [join_queryEquivalence_eq qy qy' h]
  exact join_contextEquivalence_refl _

theorem side_queryEquivalencePreserved {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3)) :
    let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
     (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let vx := AbstractProtocol3.spec spec1 spec2 spec3
    ProofBuilder.QueryEquivalencePreserved codec vx.Eqvqy
      AbstractEphemeralBroadcast.QueryEquivalence
        EphemeralBroadcastImplementation.interface := by
  intro spec1 spec2 spec3 vx evt qy qy' h
  rw [join_queryEquivalence_eq qy qy' h]
  exact queryEquivalence_refl _

theorem side_contextEquivalencePreserved {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3)) :
    let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
     (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let vx := AbstractProtocol3.spec spec1 spec2 spec3
    ProofBuilder.ContextEquivalencePreserved codec
      EphemeralBroadcastImplementation.context vx.Eqvqy vx.Eqvctx Eq := by
  intro spec1 spec2 spec3 vx evt qy ctx ctx' h
  obtain ⟨-, h⟩ := h
  subst h
  exact join_contextEquivalence_refl _

theorem param_refinement_maps
    (aparams : List (Option EphemeralBroadcastAPI.Parameters)) :
    let cparams :=
      ProofBuilder.mapParams EphemeralBroadcastImplementation.pp aparams
    JoinNetwork2.computeParams0 (JoinNetwork2.computeParams0 cparams) =
      aparams.map
        (Option.map fun p => (EphemeralBroadcastImplementation.pp p).1.1) ∧
    JoinNetwork2.computeParams1 (JoinNetwork2.computeParams0 cparams) =
      aparams.map
        (Option.map fun p => (EphemeralBroadcastImplementation.pp p).1.2) ∧
    JoinNetwork2.computeParams1 cparams = aparams.map
        (Option.map fun p => (EphemeralBroadcastImplementation.pp p).2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply List.ext_getElem
    · simp [JoinNetwork2.computeParams0, JoinNetwork2.computeParams1,
          ProofBuilder.mapParams]
    · intro i h1 h2
      simp only [JoinNetwork2.computeParams0, JoinNetwork2.computeParams1,
        ProofBuilder.mapParams, Dafny.Seq.gen, List.getElem_ofFn,
          List.getElem_map]
      have hi : i < aparams.length := by simpa using h2
      cases hx : aparams[i]'hi <;> simp [hx]

theorem tick_condition_at {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (st : State P1 P2 P3) :
    let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
     (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let vx := AbstractProtocol3.spec spec1 spec2 spec3
    vx.Tickp st → AbstractEphemeralBroadcast.TickOk
        (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
            interpretNode st) := by
  intro spec1 spec2 spec3 vx ⟨h1, h2, h3⟩
  change AbstractPreprepare.TickOkHelper st.extra.pp.deadline st.time at h1
  change AbstractEphemeralVote.TickOkHelper st.extra.p.deadline st.time at h2
  change AbstractEphemeralVote.TickOkHelper st.extra.c.deadline st.time at h3
  show (interpretDeadline st.delay st.extra st.nodes).isSome →
    st.time ≤ (interpretDeadline st.delay st.extra st.nodes).get!
  intro hs
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
  rw [hw, Option.get!_some]
  obtain ⟨-, -, hc⟩ :=
      interpretDeadline_some_cases st.delay st.extra st.nodes w hw
  unfold AbstractPreprepare.TickOkHelper at h1
  unfold AbstractEphemeralVote.TickOkHelper at h2 h3
  rcases hc with hc | ⟨-, -, p, hp, rfl⟩ | ⟨-, -, -, -, p, hp, rfl⟩
  · have := h3 (by rw [hc]; rfl)
    rw [hc, Option.get!_some] at this
    exact this
  · have := h2 (by rw [hp]; rfl)
    rw [hp, Option.get!_some] at this
    unfold Time at *
    omega
  · have := h1 (by rw [hp]; rfl)
    rw [hp, Option.get!_some] at this
    unfold Time at *
    omega

theorem init_condition_at {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (aparams : List (Option EphemeralBroadcastAPI.Parameters))
    (st : State P1 P2 P3) (hpat : ProofBuilder.honestNodes st.nodes =
        ProofBuilder.honestNodes aparams) :
    let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
     (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let cparams :=
      ProofBuilder.mapParams EphemeralBroadcastImplementation.pp aparams
    let vx := AbstractProtocol3.spec spec1 spec2 spec3
    (vx.Init pcall0 cparams) st → Sane st ∧ ProofBuilder.PublicInit
        (S := AbstractEphemeralBroadcast.sig
          (Codec.Bytes (JoinProgram3.U3 M1 M2 M3) →
            AbstractEphemeralBroadcast.PrivateCall (Private P1 P2 P3))
          (Private P1 P2 P3) (JoinProgram3.U3 M1 M2 M3)) aparams
        AbstractEphemeralBroadcast.Init
        (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
            interpretNode st) := by
  intro spec1 spec2 spec3 cparams vx ⟨⟨hpin1, hin1, hex1, hsend1, hdl1⟩,
    ⟨hpin2, hin2, hps2, hdl2⟩, ⟨hpin3, hin3, hps3, hdl3⟩⟩
  obtain ⟨e0, e1, e2⟩ := param_refinement_maps aparams
  change ProofBuilder.Params.PublicAt
    (fun p : PreprepareAPI.Parameters => p.toPublicParameters)
    st.extra.pp.params
    (JoinNetwork2.computeParams0 (JoinNetwork2.computeParams0 cparams)) at hpin1
  change ProofBuilder.Params.PublicAt
    (fun p : EphemeralVoteAPI.Parameters => p.toPublicParameters)
    st.extra.p.params
    (JoinNetwork2.computeParams1 (JoinNetwork2.computeParams0 cparams)) at hpin2
  change ProofBuilder.Params.PublicAt
    (fun p : EphemeralVoteAPI.Parameters => p.toPublicParameters)
    st.extra.c.params (JoinNetwork2.computeParams1 cparams) at hpin3
  rw [e0] at hpin1
  rw [e1] at hpin2
  rw [e2] at hpin3
  change AbstractPreprepare.InitNodes
      (AbstractProtocol3.nodes1 st.nodes) at hin1
  change AbstractEphemeralVote.InitNodes
      (AbstractProtocol3.nodes2 st.nodes) at hin2
  change AbstractEphemeralVote.InitNodes
      (AbstractProtocol3.nodes3 st.nodes) at hin3
  change AbstractPreprepare.ExistsHonest
      (AbstractProtocol3.nodes1 st.nodes) at hex1
  change st.extra.pp.send.isNone = true at hsend1
  change st.extra.pp.deadline.isNone = true at hdl1
  change st.extra.p.deadline.isNone = true at hdl2
  change st.extra.c.deadline.isNone = true at hdl3
  change st.extra.p.pstable = true at hps2
  change st.extra.c.pstable = true at hps3
  have hpos :
      0 < Partition.count (AbstractEphemeralBroadcast.seqHonest st.nodes) := by
    rw [← seqHonest_nodes1]
    exact ProofBuilder.Params.existsHonest_iff_count.1 hex1
  have hnode : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
      st.nodes[i]!.get!.pp.recv = none ∧ st.nodes[i]!.get!.p.recv = none ∧
      st.nodes[i]!.get!.p.send = none ∧ st.nodes[i]!.get!.p.vproof = none ∧
      st.nodes[i]!.get!.c.recv = none ∧ st.nodes[i]!.get!.c.send = none ∧
      st.nodes[i]!.get!.c.vproof = none ∧ ¬ RetiredAt st.nodes[i]!.get! := by
    intro i hi hs
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    have a1 :=
        hin1 i n.pp (by rw [honestNode_iff_getElem!, getElem!_nodes1, hn]; rfl)
    have a2 :=
        hin2 i n.p (by rw [honestNode_iff_getElem!, getElem!_nodes2, hn]; rfl)
    have a3 :=
        hin3 i n.c (by rw [honestNode_iff_getElem!, getElem!_nodes3, hn]; rfl)
    simp only [Option.isNone_iff_eq_none] at a1 a2 a3
    simp only [hn, Option.get!_some]
    refine ⟨a1.1, a2.1, a2.2.1, a2.2.2.1, a3.1, a3.2.1, a3.2.2.1, ?_⟩
    unfold RetiredAt
    rw [a1.2, a2.2.2.2, a3.2.2.2]
    simp
  obtain ⟨j, nd, hjn⟩ := hex1
  obtain ⟨hj, hjs⟩ := hjn.guard
  rw [← AbstractProtocol3.nodes1_spec] at hj
  rw [getElem!_nodes1, Option.isSome_map] at hjs
  obtain ⟨a, ha'⟩ :=
    (ProofBuilder.Params.honestNode_iff_of_honestNodes_eq hpat j).1
    (honestNode_iff_guard.2 ⟨hj, hjs⟩)
  have ha : aparams[j]! = some a := honestNode_iff_getElem!.1 ha'
  have hpin : ∀ (i : Nat) (p : EphemeralBroadcastAPI.Parameters),
      HonestNode aparams i p → p.leader0 = st.extra.pp.params.leader0 ∧
        p.view = st.extra.pp.params.view := fun i p hp =>
    ⟨congrArg PreprepareAPI.PublicParameters.leader0
      (hpin1 i _ (honestNode_map.2 ⟨p, hp, rfl⟩)),
      congrArg PreprepareAPI.PublicParameters.view
        (hpin1 i _ (honestNode_map.2 ⟨p, hp, rfl⟩))⟩
  have hv1 : a.view = st.extra.pp.params.view := (hpin j a ha').2
  have hv2 : a.view = st.extra.p.params.view :=
    congrArg EphemeralVoteAPI.PublicParameters.view
      (hpin2 j _ (honestNode_map.2 ⟨a, ha', rfl⟩))
  have hv3 : a.view = st.extra.c.params.view :=
    congrArg EphemeralVoteAPI.PublicParameters.view
      (hpin3 j _ (honestNode_map.2 ⟨a, ha', rfl⟩))
  have hview1 :
      st.extra.pp.params.view = st.extra.p.params.view := by rw [← hv1, ← hv2]
  have hview2 :
      st.extra.pp.params.view = st.extra.c.params.view := by rw [← hv1, ← hv3]
  obtain ⟨hj0, hj1', -, -, hj4, -, -, -⟩ := hnode j hj hjs
  have hnpp : ¬ AllPreprepareDelivered st.nodes := fun h => by
    have := h j ⟨hj, hjs⟩; rw [hj0] at this; exact absurd this (by decide)
  have hnp : ¬ AllPrepareDelivered st.nodes := fun h => by
    have := h j ⟨hj, hjs⟩; rw [hj1'] at this; exact absurd this (by decide)
  have hnc : ¬ AllCommitDelivered st.nodes := fun h => by
    have := h j ⟨hj, hjs⟩; rw [hj4] at this; exact absurd this (by decide)
  have hcp : computePrepareSend st.nodes = none := by
    cases h : computePrepareSend st.nodes with
    | none => rfl
    | some v =>
      obtain ⟨k, hk, hks, he⟩ :=
          computePrepareSend_isSome_node st.nodes (by rw [h]; rfl)
      rw [(hnode k hk hks).2.2.1, h] at he
      cases he
  have hcc : computeCommitSend st.nodes = none := by
    cases h : computeCommitSend st.nodes with
    | none => rfl
    | some v =>
      obtain ⟨k, hk, hks, he⟩ :=
          computeCommitSend_isSome_node st.nodes (by rw [h]; rfl)
      rw [(hnode k hk hks).2.2.2.2.2.1, h] at he
      cases he
  have hsend1' : st.extra.pp.send = none := Option.isNone_iff_eq_none.mp hsend1
  have hdl1' : st.extra.pp.deadline = none := Option.isNone_iff_eq_none.mp hdl1
  have hdl2' : st.extra.p.deadline = none := Option.isNone_iff_eq_none.mp hdl2
  have hdl3' : st.extra.c.deadline = none := Option.isNone_iff_eq_none.mp hdl3
  have hnoret : ¬ SomeRetired st.nodes :=
      fun ⟨i, hi, his, hr⟩ => (hnode i hi his).2.2.2.2.2.2.2 hr
  have hok : Sane st := by
    refine ⟨?_, hview1, hview2, ?_, ?_, ?_, ?_, hpos, ?_, ?_, ?_,
      fun i ⟨hi, his⟩ => ?_, fun h => ?_⟩
    · intro i ⟨hi, his⟩
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := hnode i hi his
      refine ⟨by rw [a3, a6], fun _ h => by rw [a2] at h; simp at h,
        fun _ h => by rw [a5] at h; simp at h, fun h => absurd h a7,
        fun ⟨h, _⟩ => by rw [a0] at h; simp at h, fun h => by rw [a0] at h; simp at h,
        fun h => by rw [a1] at h; simp at h, fun _ h => by rw [a2] at h; simp at h,
        fun _ h => by rw [a5] at h; simp at h, fun h => by rw [a5] at h; simp at h,
        fun ⟨h, _⟩ => by rw [a2] at h; simp at h,
        fun h => absurd (Or.inl h) a7, fun h => absurd (Or.inr (Or.inl h)) a7,
        fun h => absurd (Or.inr (Or.inr h)) a7⟩
    · intro h; rw [hsend1'] at h; exact absurd h (by decide)
    · intro _; exact hdl1
    · intro ⟨hl1, hl2, hr⟩; exact absurd hr ((hnode _ hl1 hl2).2.2.2.2.2.2.2)
    · intro h; rw [hdl1'] at h; exact absurd h (by decide)
    · intro h; rw [hdl2'] at h; exact absurd h (by decide)
    · intro _; exact hdl2
    · intro _; exact hdl1
    · obtain ⟨-, -, -, -, a4, -⟩ := hnode i hi his
      exact ⟨fun ⟨h, _⟩ => by rw [hsend1'] at h; simp at h, fun h => by rw [a4] at h; simp at h,
        fun _ => by rw [a4]; rfl, fun ⟨_, h, _⟩ => by rw [hsend1']
                                                                                               at h; simp at h⟩
    · rw [hdl3'] at h; exact absurd h (by decide)
  refine ⟨hok, ?_, ?_⟩
  · intro i p hp
    obtain ⟨hpl, hpv⟩ := hpin i p hp
    exact EphemeralBroadcastAPI.PublicParameters.ext hpl hpv
  have hlen := ProofBuilder.semiInterpretNodes_spec interpretNode codec st
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (AbstractEphemeralBroadcast.initNodes_iff _).2 fun i ⟨hi, his⟩ => ?_
    simp only [ProofBuilder.semiInterpretStateExtra] at hi his ⊢
    rw [hlen] at hi
    rw [getElem!_interpretNodes, Option.isSome_map] at his
    obtain ⟨a0, a1, -, a3, a4, a5, -, a7⟩ := hnode i hi his
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp his
    rw [hn] at a0 a1 a3 a4 a5 a7
    simp only [Option.get!_some] at a0 a1 a3 a4 a5 a7
    simp only [getElem!_interpretNodes, hn, Option.map_some, Option.get!_some,
      interpretNodeHelper,
      a0, a1, a3, a4, a5, a7, Option.isNone_none, Bool.false_eq_true, and_self, decide_false, not_false_eq_true]
  · show 0 < Partition.count (AbstractEphemeralBroadcast.seqHonest
        (ProofBuilder.semiInterpretNodes interpretNode codec st))
    rw [seqHonest_semiInterpretNodes]
    exact hpos
  · show (interpretExtraState codec st).send.isNone = true
    simp only [interpretExtraState, interpretSend, hsend1', hcp,
      Option.isSome_none,
      Bool.false_eq_true, and_false, ↓reduceIte, Option.isNone_none]
  · show decide (InterpretProtocolStable st) = true
    refine decide_eq_true
        (Or.inr ⟨fun h => ?_, hps2, hps3, fun i ⟨hi, his⟩ => ?_, fun h => ?_⟩)
    · rw [hsend1'] at h; exact absurd h.1 (by decide)
    · obtain ⟨a0, a1, -⟩ := hnode i hi his
      simp only [a0, a1, Option.isSome_none, Bool.false_eq_true,
          false_imp_iff, and_self]
    · exact absurd h.1 hnp
  · show (interpretDeadline st.delay st.extra st.nodes).isNone = true
    unfold interpretDeadline
    simp only [hdl3', hdl2', hdl1', Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl

theorem state_condition_at {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (aparams : List (Option EphemeralBroadcastAPI.Parameters))
    (st : State P1 P2 P3) :
    let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
     (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let cparams :=
      ProofBuilder.mapParams EphemeralBroadcastImplementation.pp aparams
    let vx := AbstractProtocol3.spec spec1 spec2 spec3
    ProofBuilder.TransparentSemiReducedConditionsStateAt crypto codec
      interpretExtraState
      interpretNode Invar (ProofBuilder.InitAt cparams (vx.Init pcall0 cparams))
      (ProofBuilder.PublicInit (S := AbstractEphemeralBroadcast.sig
          (Codec.Bytes (JoinProgram3.U3 M1 M2 M3) →
            AbstractEphemeralBroadcast.PrivateCall (Private P1 P2 P3))
          (Private P1 P2 P3) (JoinProgram3.U3 M1 M2 M3)) aparams
        AbstractEphemeralBroadcast.Init) vx.Tickp
      AbstractEphemeralBroadcast.TickOk st := by
  intro spec1 spec2 spec3 cparams vx
  exact ⟨fun hi =>
    let h := init_condition_at pcall0 crypto codec aparams st
      (hi.1.trans (ProofBuilder.honestNodes_mapParams _ _)) hi.2.2
    h,
    fun ⟨_, htick⟩ => tick_condition_at pcall0 crypto codec cparams st htick⟩

theorem query_condition_at {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (st : State P1 P2 P3) (id : NodeID) (evt : Event) (qy : Query) :
    let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
     (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let vx := AbstractProtocol3.spec spec1 spec2 spec3
    ProofBuilder.TransparentSemiReducedConditionsQueryAt crypto codec
      Invar (vx.Qyp crypto codec pcall0)
      (AbstractEphemeralBroadcast.QueryValid (interpretPrivateCall pcall0 codec)
          crypto codec) interpretExtraState
      interpretNode EphemeralBroadcastImplementation.interface st id evt qy :=
  reachable_queryValid pcall0 crypto cparams codec st id evt qy

theorem broadcastContextStep_of_honest {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce)
    (abs : AbstractEphemeralBroadcast.ExtraTransition (Private P1 P2 P3))
    (h : AbstractEphemeralBroadcast.HonestContextStep
      (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st) ({ base := tr.base, abs := abs } :
        AbstractEphemeralBroadcast.Transition (Private P1 P2 P3) Nonce)) :
    BroadcastContextStep codec st tr := by
  unfold AbstractEphemeralBroadcast.HonestContextStep
    AbstractEphemeralBroadcast.ContextStep at h
  unfold BroadcastContextStep LatchStep
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  · exact ⟨trivial, trivial⟩
  · simp only [hb] at h
    have hh : dest < st.nodes.length ∧ st.nodes[dest]!.isSome → _ :=
      fun hd => h ⟨_, honestNode_iff_get!.2 ⟨by
        simp only [ProofBuilder.semiInterpretStateExtra,
          ProofBuilder.semiInterpretNodes_spec]; exact hd.1, by
        simp only [ProofBuilder.semiInterpretStateExtra]
        rw [interpretNodes_isSome]; exact hd.2, rfl⟩⟩
    refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun hd => ⟨(hh hd).1, (hh hd).2.1⟩⟩
    have := (hh ⟨h1, h2⟩).2.2 _ (honestNode_iff_get!.2 ⟨by
        simp only [ProofBuilder.semiInterpretStateExtra,
          ProofBuilder.semiInterpretNodes_spec]; exact h1, by
        simp only [ProofBuilder.semiInterpretStateExtra]
        rw [interpretNodes_isSome]; exact h2, rfl⟩)
    unfold AbstractEphemeralBroadcast.RetireOk at this
    apply this
    simp only [ProofBuilder.semiInterpretStateExtra]
    rw [interpretNodes_get codec st dest h2]
    simpa [interpretNodeHelper] using h3

theorem transition1_dest {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (tr : Transition P1 P2 P3 Nonce) (ctx0 : Context) (qy : Option Query)
    (d : Nat) (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l) :
    ∃ c1 l1, (transition1 crypto codec tr ctx0 qy).base = .local_ d c1 l1 := by
  simp only [transition1, hb]
  exact ⟨_, _, (lockstep1_local codec d _ l).choose_spec.1⟩

theorem transition2_dest {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (tr : Transition P1 P2 P3 Nonce) (ctx0 : Context) (qy : Option Query)
    (d : Nat) (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l) :
    ∃ c2 l2, (transition2 crypto codec tr ctx0 qy).base = .local_ d c2 l2 := by
  simp only [transition2, hb]
  exact ⟨_, _, (lockstep2_local codec d _ l).choose_spec.1⟩

theorem transition3_dest {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (tr : Transition P1 P2 P3 Nonce) (ctx0 : Context) (qy : Option Query)
    (d : Nat) (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ d c l) :
    ∃ c3 l3, (transition3 crypto codec tr ctx0 qy).base = .local_ d c3 l3 := by
  simp only [transition3, hb]
  exact ⟨_, _, (lockstep3_local codec d _ l).choose_spec.1⟩

theorem child_context_step {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (h2 :
      let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
       (Nonce := Nonce)
      let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      ProofBuilder.QueryValidity crypto codec (AbstractProtocol3.QueryOk
          (spec1.Qyp crypto (AbstractProtocol3.codec1 codec) pcall0.pp)
          (spec2.Qyp crypto (AbstractProtocol3.codec2 codec) pcall0.p)
          (spec3.Qyp crypto (AbstractProtocol3.codec3 codec) pcall0.c)) st
          tr.base qy)
    (hs : Sane st) (hbcs : BroadcastContextStep codec st tr) :
    let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
    AbstractEphemeralVote.ContextStep crypto.hash (AbstractProtocol3.state2 st)
        (transition2 crypto codec tr ctx0 qy) ∧
      AbstractEphemeralVote.ContextStep crypto.hash (AbstractProtocol3.state3 st)
        (transition3 crypto codec tr ctx0 qy) := by
  intro spec1 spec2 spec3 ctx0
  unfold AbstractEphemeralVote.ContextStep
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · simp only [transition2, transition3, hb]
    exact ⟨trivial, trivial⟩
  obtain ⟨c2, l2, e2⟩ := transition2_dest crypto codec tr ctx0 qy d c l hb
  obtain ⟨c3, l3, e3⟩ := transition3_dest crypto codec tr ctx0 qy d c l hb
  rw [e2, e3]
  obtain ⟨hv1, -⟩ :=
      queryValidity_local crypto codec _ st tr.base qy d c l hb h2
  by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
  swap
  · refine ⟨fun node hn => ?_, fun node hn => ?_⟩
    · obtain ⟨a, b, -⟩ := honestNode_iff_get!.1 hn
      exact (hd ⟨by simpa [AbstractProtocol3.state2,
          ← AbstractProtocol3.nodes2_spec] using a,
        by
          have b' : (AbstractProtocol3.nodes2 st.nodes)[d]!.isSome := b
          rwa [getElem!_nodes2, Option.isSome_map] at b'⟩).elim
    · obtain ⟨a, b, -⟩ := honestNode_iff_get!.1 hn
      exact (hd ⟨by simpa [AbstractProtocol3.state3,
          ← AbstractProtocol3.nodes3_spec] using a,
        by
          have b' : (AbstractProtocol3.nodes3 st.nodes)[d]!.isSome := b
          rwa [getElem!_nodes3, Option.isSome_map] at b'⟩).elim
  obtain ⟨q, rfl, -⟩ := hv1 hd
  have hcs := vote_contextStepOk_local pcall0 crypto cparams codec st tr q d c l
    hbcs.1 h2 hb
  obtain ⟨-, hvp⟩ := concrete_validContext pcall0 crypto cparams codec st tr q
    (EnumeratedNetwork.transitionEvent crypto tr.base) (by rw [hb]; trivial)
    (by rw [hb]; exact broadcastContextStep_local hbcs hb hd)
  simp only [hb] at hvp
  have hvc := valid_prepare_commitContext pcall0 crypto cparams codec st tr q
    (EnumeratedNetwork.transitionEvent crypto tr.base) (by rw [hb]; trivial) hs hbcs.1
      (by rw [hb]; exact hvp)
  simp only [hb] at hvc
  have hu2 : c2.unseal_ = c.unseal_ := by
    obtain ⟨l', e, -⟩ := lockstep2_local codec d
      (EphemeralBroadcastImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
    rw [transition2_local crypto codec tr ctx0 q d c l hb] at e2
    simp only [e, EnumeratedNetwork.Transition.local_.injEq] at e2
    rw [← e2.2.1]; rfl
  have hu3 : c3.unseal_ = c.unseal_ := by
    obtain ⟨l', e, -⟩ := lockstep3_local codec d
      (EphemeralBroadcastImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
    rw [transition3_local crypto codec tr ctx0 q d c l hb] at e3
    simp only [e, EnumeratedNetwork.Transition.local_.injEq] at e3
    rw [← e3.2.1]; rfl
  rw [pNodeAt_local st tr d c l hb hd, cNodeAt_local st tr d c l hb hd] at hcs
  refine ⟨fun node hn => ⟨?_, ?_⟩, fun node hn => ⟨?_, ?_⟩⟩
  · obtain ⟨-, -, rfl⟩ := honestNode_iff_get!.1 hn
    rw [show (AbstractProtocol3.state2 st).nodes[d]!.get! = st.nodes[d]!.get!.p
      from nodes2_get st.nodes d]
    exact hcs.1
  · exact (sn_validContext2 st.nodes c2 _ (by rw [hu2]; rfl)).2 hvp
  · obtain ⟨-, -, rfl⟩ := honestNode_iff_get!.1 hn
    rw [show (AbstractProtocol3.state3 st).nodes[d]!.get! = st.nodes[d]!.get!.c
      from nodes3_get st.nodes d]
    exact hcs.2 hvp
  · exact (sn_validContext3 st.nodes c3 _ (by rw [hu3]; rfl)).2 hvc

theorem preprepare_context_step {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) (h2 :
      let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
       (Nonce := Nonce)
      let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      ProofBuilder.QueryValidity crypto codec (AbstractProtocol3.QueryOk
          (spec1.Qyp crypto (AbstractProtocol3.codec1 codec) pcall0.pp)
          (spec2.Qyp crypto (AbstractProtocol3.codec2 codec) pcall0.p)
          (spec3.Qyp crypto (AbstractProtocol3.codec3 codec) pcall0.c)) st
          tr.base qy)
    (hbcs : BroadcastContextStep codec st tr) :
    let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
    AbstractPreprepare.ContextStep (AbstractProtocol3.state1 st)
        (transition1 crypto codec tr ctx0 qy) := by
  intro spec1 spec2 spec3 ctx0
  unfold AbstractPreprepare.ContextStep
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · simp only [transition1, hb]
  obtain ⟨c1, l1, e1⟩ := transition1_dest crypto codec tr ctx0 qy d c l hb
  rw [e1]
  obtain ⟨hv1, -⟩ :=
      queryValidity_local crypto codec _ st tr.base qy d c l hb h2
  intro node hn
  by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
  swap
  · obtain ⟨a, b, -⟩ := honestNode_iff_get!.1 hn
    exact (hd ⟨by simpa [AbstractProtocol3.state1,
        ← AbstractProtocol3.nodes1_spec] using a,
      by
        have b' : (AbstractProtocol3.nodes1 st.nodes)[d]!.isSome := b
        rwa [getElem!_nodes1, Option.isSome_map] at b'⟩).elim
  obtain ⟨q, rfl, -⟩ := hv1 hd
  obtain ⟨hl1, -, -⟩ :=
      latchStep_children crypto codec st tr ctx0 q d c l hbcs.1 hb hd
  obtain ⟨hvpp, -⟩ := concrete_validContext pcall0 crypto cparams codec st tr q
    (EnumeratedNetwork.transitionEvent crypto tr.base) (by rw [hb]; trivial)
    (by rw [hb]; exact broadcastContextStep_local hbcs hb hd)
  simp only [hb] at hvpp
  have hu1 : c1.unseal_ = c.unseal_ := by
    obtain ⟨l', e, -⟩ := lockstep1_local codec d
      (EphemeralBroadcastImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q c) l
    rw [transition1_local crypto codec tr ctx0 q d c l hb] at e1
    simp only [e, EnumeratedNetwork.Transition.local_.injEq] at e1
    rw [← e1.2.1]; rfl
  obtain ⟨-, -, rfl⟩ := honestNode_iff_get!.1 hn
  rw [show (AbstractProtocol3.state1 st).nodes[d]!.get! = st.nodes[d]!.get!.pp
    from nodes1_get st.nodes d, hu1]
  exact ⟨hl1, hvpp⟩

theorem transition_condition_at {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) :
    let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
     (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let vx := AbstractProtocol3.spec spec1 spec2 spec3
    ProofBuilder.TransparentSemiReducedConditionsTransitionAt
      crypto codec vx.ctx0 EphemeralBroadcastImplementation.context Invar
        interpretExtraState interpretNode
      (interpretTransition pcall0 cparams) (vx.extra' crypto codec pcall0)
      (AbstractEphemeralBroadcast.nextBase (interpretPrivateCall pcall0 codec)
          crypto codec) (vx.node' crypto codec pcall0) vx.Tickp
            (vx.Qyp crypto codec pcall0)
        AbstractEphemeralBroadcast.HonestContextStep
      st tr qy := by
  intro spec1 spec2 spec3 vx ⟨hinv, hqv, hcs⟩
  have hbcs := broadcastContextStep_of_honest codec st tr _ hcs
  have hs := (simplify_next pcall0 crypto cparams codec vx.ctx0 st tr qy hqv).2
  have key :
      ∀ X, X = next (applyCodec pcall0 codec) crypto codec vx.ctx0 st tr qy →
      Invar crypto codec X ∧ interpretExtraState codec X =
        AbstractEphemeralBroadcast.nextBase
          ((interpretPrivateCall pcall0) codec) crypto codec
          (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
              interpretNode st)
          { base := tr.base, abs := interpretTransition pcall0 cparams crypto
              codec st tr qy } := by
    rintro X rfl
    exact ⟨(reachable_invar_next pcall0 crypto cparams codec st tr
      qy hinv hbcs hqv),
      reachable_nextExtra pcall0 crypto cparams codec st tr qy hinv hbcs hqv⟩
  exact key _ hs

theorem abs_nextNodes_getElem!
    {ExtraState ExtraTransition Node Context Nonce : Type}
    (nextNode : ProofBuilder.AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition →
        NodeID → Node → Node) (st : ProofBuilder.AbstractState ExtraState Node)
    (tr : AbstractNetwork.Transition Context Nonce ExtraTransition) (i : Nat) :
    (ProofBuilder.nextNodes nextNode st tr)[i]! =
      (st.nodes[i]!).map (nextNode st tr i) := by
  by_cases hi : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.nextNodes] using hi),
        getElem!_pos _ i hi]
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.nextNodes] using hi),
        getElem!_neg _ i hi]
    rfl

theorem transition_node_condition_at {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
    (id : NodeID) :
    let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
     (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let vx := AbstractProtocol3.spec spec1 spec2 spec3
    ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt
      crypto codec vx.ctx0 EphemeralBroadcastImplementation.context Invar
        interpretExtraState interpretNode
      (interpretTransition pcall0 cparams) (vx.extra' crypto codec pcall0)
      (AbstractEphemeralBroadcast.nextBase (interpretPrivateCall pcall0 codec)
          crypto codec) (vx.node' crypto codec pcall0)
      (AbstractEphemeralBroadcast.nextNode (interpretPrivateCall pcall0 codec)
          crypto codec) vx.Tickp (vx.Qyp crypto codec pcall0)
        AbstractEphemeralBroadcast.HonestContextStep
      st tr qy id := by
  intro spec1 spec2 spec3 vx h
  have hok : Sane st := h.1
  have hqv := h.2.1
  have hbcs := broadcastContextStep_of_honest codec st tr _ h.2.2.2.2
  have hid : id < st.nodes.length ∧ st.nodes[id]!.isSome := ⟨h.2.2.1, h.2.2.2.1⟩
  have hn : st.nodes[id]!.get h.2.2.2.1 = st.nodes[id]!.get! := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hid.2
    simp only [hx, Option.get_some, Option.get!_some]
  dsimp only
  rw [hn]
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => rfl
  | local_ d c l =>
    have hR : interpretNode codec
        (next (applyCodec pcall0 codec) crypto codec vx.ctx0 st
            ⟨.local_ d c l, abs⟩ qy) id
        (next (applyCodec pcall0 codec) crypto codec vx.ctx0 st
          ⟨.local_ d c l, abs⟩ qy).nodes[id]!.get! =
        AbstractEphemeralBroadcast.nextNode
          ((interpretPrivateCall pcall0) codec) crypto codec
          (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
              interpretNode st)
          { base := .local_ d c l,
            abs := interpretTransition pcall0 cparams crypto codec st
              ⟨.local_ d c l, abs⟩ qy }
          id (interpretNode codec st id st.nodes[id]!.get!) := by
      exact reachable_node_next_local pcall0 crypto cparams codec st
        ⟨.local_ d c l, abs⟩ qy id hok hbcs hid hqv trivial
    have hS := (simplify_next pcall0 crypto cparams codec vx.ctx0 st
        ⟨.local_ d c l, abs⟩ qy hqv).2
    have key :
        ∀ (X : State P1 P2 P3) (rtr : AbstractNetwork.Transition Context Nonce
        (ExtraTransition P1 P2 P3)),
        X = next (applyCodec pcall0 codec) crypto codec vx.ctx0 st
          ⟨.local_ d c l, abs⟩ qy →
        X.nodes = ProofBuilder.nextNodes (vx.node' crypto codec pcall0) st rtr →
        interpretNode codec X id
          ((vx.node' crypto codec pcall0) st rtr id st.nodes[id]!.get!) =
          AbstractEphemeralBroadcast.nextNode
            ((interpretPrivateCall pcall0) codec) crypto codec
            (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
                interpretNode st)
            { base := .local_ d c l,
              abs := interpretTransition pcall0 cparams crypto codec st
                ⟨.local_ d c l, abs⟩ qy }
            id (interpretNode codec st id st.nodes[id]!.get!) := by
      rintro X rtr rfl hX
      have hR' : interpretNode codec
          (next (applyCodec pcall0 codec) crypto codec vx.ctx0 st
              ⟨.local_ d c l, abs⟩ qy) id
          (next (applyCodec pcall0 codec) crypto codec vx.ctx0 st
            ⟨.local_ d c l, abs⟩ qy).nodes[id]!.get!
          = _ := hR
      rw [← hR']
      show interpretNodeHelper _ = interpretNodeHelper _
      congr 1
      rw [hX, abs_nextNodes_getElem!]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hid.2
      simp only [hx, Option.map_some, Option.get!_some]
    exact key _ _ hS rfl

theorem transition_task_condition_at {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (atask : AbstractEphemeralBroadcast.Task)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) :
    let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
     (Nonce := Nonce)
    let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let vx := AbstractProtocol3.spec spec1 spec2 spec3
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt
      crypto codec vx.ctx0
      EphemeralBroadcastImplementation.context Invar Orders.Nat_
        interpretExtraState interpretNode
      (interpretTransition pcall0 cparams) measure_
        (vx.extra' crypto codec pcall0) (vx.node' crypto codec pcall0)
        vx.Tickp (vx.Qyp crypto codec pcall0) (vx.Fair crypto codec pcall0)
      (AbstractEphemeralBroadcast.Fair (interpretPrivateCall pcall0 codec)
          crypto codec) AbstractEphemeralBroadcast.HonestContextStep atask st tr
        qy := by
  intro spec1 spec2 spec3 vx ⟨hinv, hqv, hcs⟩
  have hbcs := broadcastContextStep_of_honest codec st tr _ hcs
  by_cases hd : atask.dest < st.nodes.length ∧ st.nodes[atask.dest]!.isSome
  · have hS :=
        (simplify_next pcall0 crypto cparams codec vx.ctx0 st tr qy hqv).2
    have hI :=
        reachable_invar_next pcall0 crypto cparams codec st tr qy hinv hbcs hqv
    have hT :=
      reachable_task pcall0 crypto cparams codec atask st tr qy atask.dest
        hinv hbcs hqv hI
    intro brtr rtr ast atr st'
    have hst' :
        st' = next (applyCodec pcall0 codec) crypto codec vx.ctx0 st tr qy := hS
    rw [hst']
    exact hT
  · left
    show AbstractEphemeralBroadcast.FairHelper
      (interpretPrivateCall pcall0 codec) crypto codec
      atask (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
          interpretNode st) _
    rw [AbstractEphemeralBroadcast.fairHelper_old]
    have hnd : ¬ (atask.dest <
        (ProofBuilder.semiInterpretNodes interpretNode codec st).length ∧
        (ProofBuilder.semiInterpretNodes interpretNode codec
            st)[atask.dest]!.isSome) := by
      rw [ProofBuilder.semiInterpretNodes_spec, getElem!_semiInterpretNodes,
          Option.isSome_map]
      exact hd
    simp only [ProofBuilder.semiInterpretStateExtra, hnd, ↓reduceIte]

theorem traversal {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (aparams : List (Option EphemeralBroadcastAPI.Parameters)) :
    Traverses pcall0 crypto codec aparams :=
  ⟨Orders.nat_spec, side_query_relation,
    side_queryContextCompatible pcall0 crypto codec
      (ProofBuilder.mapParams EphemeralBroadcastImplementation.pp aparams),
    side_queryEquivalencePreserved pcall0 crypto codec
      (ProofBuilder.mapParams EphemeralBroadcastImplementation.pp aparams),
    side_contextEquivalencePreserved pcall0 crypto codec
      (ProofBuilder.mapParams EphemeralBroadcastImplementation.pp aparams),
    side_queryValidCompatible pcall0 crypto codec,
    fun st => state_condition_at pcall0 crypto codec aparams st,
    fun st id evt qy => query_condition_at pcall0 crypto codec
      (ProofBuilder.mapParams EphemeralBroadcastImplementation.pp aparams) st id
        evt qy,
    fun st tr qy => transition_condition_at pcall0 crypto codec
      (ProofBuilder.mapParams EphemeralBroadcastImplementation.pp aparams) st tr
        qy,
    fun st tr qy id => transition_node_condition_at pcall0 crypto
      codec (ProofBuilder.mapParams EphemeralBroadcastImplementation.pp aparams)
        st tr qy id,
    fun atask st tr qy => transition_task_condition_at pcall0 crypto codec
      (ProofBuilder.mapParams EphemeralBroadcastImplementation.pp aparams)
      atask st tr qy,
    fun st tr qy ⟨hinv, hqv, hcs⟩ => by
      have hbcs := broadcastContextStep_of_honest codec st tr _ hcs
      have hq : ∀ d c l, tr.base = .local_ d c l →
          ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome) → qy = none :=
        fun d c l hb hd =>
          (queryValidity_local crypto codec _ st tr.base qy d c l hb hqv).2 hd
      obtain ⟨h2, h3⟩ := child_context_step pcall0 crypto
        (ProofBuilder.mapParams EphemeralBroadcastImplementation.pp aparams)
        codec st tr qy hqv hinv hbcs
      refine ⟨?_, ?_, ?_⟩
      · show AbstractPreprepare.ContextStep _ _
        convert preprepare_context_step pcall0 crypto
          (ProofBuilder.mapParams EphemeralBroadcastImplementation.pp aparams)
          codec st tr qy hqv hbcs using 2
        exact sn_transition1 crypto codec _ st tr qy hq
      · show AbstractEphemeralVote.ContextStep crypto.hash _ _
        convert h2 using 2
        exact sn_transition2 crypto codec _ st tr qy hq
      · show AbstractEphemeralVote.ContextStep crypto.hash _ _
        convert h3 using 2
        exact sn_transition3 crypto codec _ st tr qy hq⟩

noncomputable def proof {M1 M2 M3 P1 P2 P3 Nonce : Type} :
    ProofBuilder.Edge Nonce Nat (sig (PrePrivateCall M1 M2 M3 P1 P2 P3) P1 P2 P3
        (JoinProgram3.U3 M1 M2 M3)) (AbstractEphemeralBroadcast.sig
        (Codec.Bytes (JoinProgram3.U3 M1 M2 M3) →
        AbstractEphemeralBroadcast.PrivateCall (Private P1 P2 P3))
        (Private P1 P2 P3) (JoinProgram3.U3 M1 M2 M3)) :=
  let spec1 := AbstractPreprepare.spec (Private := P1) (Message := M1)
    (Nonce := Nonce)
  let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
    (Nonce := Nonce)
  let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
    (Nonce := Nonce)

  { ref := refinement,
    cspec :=
      { ParamsOk := ProofBuilder.TreeFrom2ParamsOk
          (ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.Agree
                (fun p : PreprepareAPI.Parameters => p.toPublicParameters))
            (ProofBuilder.Params.Agree
                (fun p : EphemeralVoteAPI.Parameters => p.toPublicParameters)))
          (ProofBuilder.Params.Agree
              (fun p : EphemeralVoteAPI.Parameters => p.toPublicParameters)),
        vx := AbstractProtocol3.spec spec1 spec2 spec3 },
    aspec := AbstractEphemeralBroadcast.proofSpec,
    apcall := interpretPrivateCall (M1 := M1) (M2 := M2) (M3 := M3)
      (P1 := P1) (P2 := P2) (P3 := P3),
    prog := EphemeralBroadcastImplementation.edge,
    cContextStep := AbstractProtocol3.contextStep spec1 spec2 spec3
      AbstractPreprepare.contextStep
      AbstractEphemeralVote.contextStep AbstractEphemeralVote.contextStep,
    aContextStep := AbstractEphemeralBroadcast.contextStep }

theorem param_refinement {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (aparams : List (Option EphemeralBroadcastAPI.Parameters))
    (h1 :
        (proof (M1 := M1) (M2 := M2) (M3 := M3) (P1 := P1) (P2 := P2) (P3 := P3)
        (Nonce := Nonce)).aspec.ParamsOk aparams) :
    (proof (M1 := M1) (M2 := M2) (M3 := M3) (P1 := P1) (P2 := P2) (P3 := P3)
        (Nonce := Nonce)).cspec.ParamsOk (ProofBuilder.mapParams
        (proof (M1 := M1) (M2 := M2) (M3 := M3) (P1 := P1) (P2 := P2) (P3 := P3)
        (Nonce := Nonce)).prog.pp aparams) := by
  obtain ⟨e0, e1, e2⟩ := param_refinement_maps aparams
  obtain ⟨pub, hpub⟩ : ProofBuilder.Params.Agree
      (fun p : EphemeralBroadcastAPI.Parameters => p.toPublicParameters)
        aparams := h1
  simp only [proof, ProofBuilder.TreeFrom2ParamsOk,
      EphemeralBroadcastImplementation.edge]
  rw [e0, e1, e2]
  have hev : ∀ (g : _ → EphemeralVoteAPI.Parameters),
      (∀ p, (g p).view = p.view) → ProofBuilder.Params.Agree
        (fun p : EphemeralVoteAPI.Parameters => p.toPublicParameters)
        (aparams.map (Option.map g)) := by
    intro g hg
    refine ⟨{ view := pub.view }, fun k q hq => ?_⟩
    obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq
    exact EphemeralVoteAPI.PublicParameters.ext
      ((hg a).trans
          (congrArg EphemeralBroadcastAPI.PublicParameters.view (hpub k a ha)))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨{ leader0 := pub.leader0, view := pub.view }, fun k q hq => ?_⟩
    obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq
    exact PreprepareAPI.PublicParameters.ext
      (congrArg EphemeralBroadcastAPI.PublicParameters.leader0 (hpub k a ha))
      (congrArg EphemeralBroadcastAPI.PublicParameters.view (hpub k a ha))
  · exact hev _ (fun p => rfl)
  · exact hev _ (fun p => rfl)

theorem proof_ok {M1 M2 M3 P1 P2 P3 Nonce : Type} [DecidableEq M1]
    [DecidableEq M2] [DecidableEq M3] : ProofBuilder.EdgeOk
      (proof (M1 := M1) (M2 := M2) (M3 := M3) (P1 := P1) (P2 := P2) (P3 := P3)
        (Nonce := Nonce)) := by
  intro pcall crypto addr codec params _
  exact ⟨param_refinement params, traversal pcall crypto codec params⟩

theorem proof_from {M1 M2 M3 P1 P2 P3 Nonce : Type} [DecidableEq M1]
    [DecidableEq M2] [DecidableEq M3] :
    ProofBuilderImplementation.EdgeFrom ProofBuilder.Params.UI
      (fun dir => ProofBuilder.TreeFrom2ParamsOk
        (ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.UIE dir)
            (ProofBuilder.Params.UI dir)) (ProofBuilder.Params.UI dir))
      (proof (M1 := M1) (M2 := M2) (M3 := M3) (P1 := P1) (P2 := P2) (P3 := P3)
          (Nonce := Nonce)) :=
  ⟨proof_ok, fun _ _ _ => trivial,
      fun _ _ h => EphemeralBroadcastImplementation.pp_ui h⟩

end EphemeralBroadcastRestriction
