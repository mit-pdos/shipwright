import Lib4.Multiview.Refinement
import Lib4.Pbft3.ParamsQuorum

open Runtime (NodeID Event Signature Future)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace MultiviewRestriction

theorem query_checkPrepareCertificateEquivalence {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (cparams : List (Option MultiviewAPI.Parameters)) (qy qy' : Query)
    (view : View)
    (h1 : ProofBuilder.TreeOverNatQueryEquiv
        (@AbstractView.spec P M Nonce) qy qy') :
    let ccheck :=
      MultiviewImplementation.checkEarlierPrepareCertificateImpl qy view
    let ccheck' :=
      MultiviewImplementation.checkEarlierPrepareCertificateImpl qy' view
    AbstractView.CheckPrepareCertificateEquivalence ccheck ccheck' := by
  intro ccheck ccheck' pcert
  have he := h1 pcert.view
  simp only [ProofBuilder.TreeOverNatQueryEquivAt, AbstractView.spec,
    AbstractView.QueryEquivalence] at he
  simp only [AbstractView.CheckPrepareCertificateEquivalenceAt, ccheck, ccheck',
    MultiviewImplementation.checkEarlierPrepareCertificateImpl,
    MultiviewImplementation.checkEarlierPrepareCertificateHelper]
  split_ifs
  · rfl
  · exact he.2.2.2.1 pcert

theorem mv_initAt {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option MultiviewAPI.Parameters)) (st : State P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M)) (view : View)
    (h : ProofBuilder.TreeOverNatInitAt MultiviewImplementation.pp
        (@AbstractView.spec P M Nonce) pcall0 cparams st view) :
    ∃ hx : Dafny.IMap.Mem st.extra view, ViewsInNodes st.nodes view ∧
      AbstractView.Init pcall0
        ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra view hx,
          ProofBuilder.nodesOverNat st.nodes view⟩ := by
  obtain ⟨hx, hk, hi⟩ := h
  refine ⟨hx, fun id ⟨hid, hs⟩ => ?_, hi.2⟩
  rw [getElem!_pos st.nodes id hid] at hs ⊢
  have := hk id hid hs
  rwa [Option.get_eq_get!] at this

theorem mv_initPin {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option MultiviewAPI.Parameters)) (st : State P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M)) (view : View)
    (h : ProofBuilder.TreeOverNatInitAt MultiviewImplementation.pp
        (@AbstractView.spec P M Nonce) pcall0 cparams st view)
    (hx : Dafny.IMap.Mem st.extra view) :
    ProofBuilder.Params.PublicAt ViewAPI.Parameters.toPublicParameters
      (Dafny.IMap.get st.extra view hx).params
      (JoinNetwork.computeParams cparams MultiviewImplementation.pp view) := by
  obtain ⟨_, -, hi⟩ := h
  exact hi.1

theorem mv_init_params (cparams : List (Option MultiviewAPI.Parameters))
    (nodes : List (Option Node)) (view : View)
    (params : AbstractView.Parameters) (id0 : Nat) (hid : id0 < nodes.length)
    (hs : nodes[id0]!.isSome = true)
    (hpat : EnumeratedNetwork.honestNodes nodes = EnumeratedNetwork.honestNodes cparams)
    (hpin : ProofBuilder.Params.PublicAt ViewAPI.Parameters.toPublicParameters
      params
      (JoinNetwork.computeParams cparams MultiviewImplementation.pp view)) :
    id0 < cparams.length ∧ cparams[id0]!.isSome = true ∧
    params.view = view ∧ params.leader0 = cparams[id0]!.get!.leader0 ∧
    params.duration0 = cparams[id0]!.get!.duration0 := by
  obtain ⟨a, ha⟩ :=
    (ProofBuilder.Params.honestNode_iff_of_honestNodes_eq hpat id0).1
    ⟨nodes[id0]!.get!, honestNode_iff_get!.2 ⟨hid, hs, rfl⟩⟩
  have h := hpin id0 _ (by
    rw [ProofBuilder.Params.computeParams_map, honestNode_map]
    exact ⟨a, ha, rfl⟩)
  have hg := honestNode_iff_getElem!.1 ha
  rw [hg, Option.get!_some]
  exact ⟨ha.lt, rfl, (congrArg ViewAPI.PublicParameters.view h).symm,
    (congrArg ViewAPI.PublicParameters.leader0 h).symm,
    (congrArg ViewAPI.PublicParameters.duration0 h).symm⟩

theorem reachable_stateInvar {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (aparams : List (Option MultiviewAPI.Parameters)) (st : State P)
    (hpat : ProofBuilder.honestNodes st.nodes = ProofBuilder.honestNodes
        (ProofBuilder.mapParams Function_.identity aparams)) (h1 :
      let spec := @AbstractView.spec P M Nonce
      let cparams := ProofBuilder.mapParams Function_.identity aparams
      let init := ProofBuilder.TreeOverNatInit MultiviewImplementation.pp
        spec pcall0 cparams
      init st) :
    Invar' pcall0 codec st := by
  set cparams := ProofBuilder.mapParams Function_.identity aparams
  have hA := fun v => mv_initAt pcall0 cparams st crypto codec v (h1 v)
  obtain ⟨hx0, hn0, hi0⟩ := hA 0
  have hsup := hi0.2.1
  simp only [mv_seqHonest_over_nat st.nodes 0 hn0] at hsup
  obtain ⟨id0, hid0, hs0⟩ : ∃ id0, id0 < st.nodes.length ∧
      st.nodes[id0]!.isSome = true := by
    have hpos : Partition.count (AbstractMultiview.seqHonest st.nodes) > 0 :=
      hsup
    obtain ⟨i, hi, hv⟩ := (Partition.count1 _).1 hpos
    have hil : i < st.nodes.length := by
      simpa [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes] using hi
    refine ⟨i, hil, ?_⟩
    simp only [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes,
        List.getElem_map] at hv
    rw [getElem!_pos st.nodes i hil]; exact hv
  have hP := fun v => mv_init_params cparams st.nodes v _ id0 hid0 hs0 hpat
    (mv_initPin pcall0 cparams st crypto codec v (h1 v) (hA v).1)
  have hN : ∀ v (hx : Dafny.IMap.Mem st.extra v) id,
      id < (ProofBuilder.nodesOverNat st.nodes v).length ∧
      (ProofBuilder.nodesOverNat st.nodes v)[id]!.isSome = true →
      (ProofBuilder.nodesOverNat st.nodes v)[id]!.get! =
        AbstractView.initNode := by
    intro v hx id hid
    obtain ⟨_, _, hi⟩ := hA v
    exact (AbstractView.initNodes_iff _).1 hi.1 id hid
  refine ⟨fun v => ⟨(hA v).1, (hA v).2.1, (hP v).2.2.1⟩,
    ⟨0, fun v _ id ⟨hid, hs, hm⟩ => ?_⟩, hsup, fun v h0 h1' => ?_⟩
  ·
    obtain ⟨hx, hn, -⟩ := hA v
    have hb := mv_nodesOverNat_bang st.nodes v hn id
    have hi := hN v hx id ⟨by simpa [mv_nodesOverNat_length] using hid,
      by rw [hb, Option.isSome_map]; exact hs⟩
    rw [hb] at hi
    rcases hnd : st.nodes[id]! with _ | m
    · rw [hnd] at hs; cases hs
    · rw [hnd] at hi; simp only [Option.map_some, Option.get!_some] at hi
      simp only [Option.get!_some]; rw [hi]; rfl
  ·
    obtain ⟨_, _, hi⟩ := hA v
    obtain ⟨_, _, hi1⟩ := hA (v+1)
    obtain ⟨-, -, -, hl0, hd0⟩ := hP v
    obtain ⟨-, -, -, hl1, hd1⟩ := hP (v+1)
    have hsend : (Dafny.IMap.get st.extra v h0).send.isNone = true := hi.2.2.1
    have hsend1 : (Dafny.IMap.get st.extra (v+1) h1').send.isNone = true :=
        hi1.2.2.1
    have hpcerts : (Dafny.IMap.get st.extra v h0).pcerts = ∅ := hi.2.2.2.1
    have hvd : (Dafny.IMap.get st.extra v h0).vdeadline.isNone = true :=
      hi.2.2.2.2.2.2.2.1
    have hNv := hN v h0
    have hNv1 := hN (v+1) h1'
    simp only [Option.isNone_iff_eq_none] at hsend hsend1 hvd
    refine ⟨⟨(hP v).2.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [hsend]
    · rintro ⟨hl, hs, hp, -⟩
      rw [hNv _ ⟨hl, hs⟩] at hp; simp [AbstractView.initNode] at hp
    · simp [hsend]
    · intro pc hm; simp [hpcerts] at hm
    · simp [hvd]
    · intro id hid
      simp only [hNv id hid]
      simp [AbstractView.initNode]
    · exact hl0.trans hl1.symm
    · exact hd0.trans hd1.symm
    · simp [hsend1]
    · simp [hsend1]
    · rintro ⟨hl, hs, -⟩
      rw [hNv _ ⟨hl, hs⟩]; simp [AbstractView.initNode]
    · rintro id ⟨hl, hl', hs, hs'⟩
      simp only [hNv id ⟨hl, hs⟩, hNv1 id ⟨hl', hs'⟩]
      simp [AbstractView.initNode]

theorem mv_semi_nodes_bang {M P : Type} (codec : Codec.Bytes (View × M))
    (st : State P) (i : Nat) :
    (ProofBuilder.semiInterpretNodes interpretNode codec st)[i]! =
      st.nodes[i]!.map (interpretNode codec st i) := by
  by_cases hi : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.semiInterpretNodes] using hi),
      getElem!_pos st.nodes i hi]
    simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen,
        Fin.getElem_fin]
    rcases st.nodes[i] with _ | m <;> rfl
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.semiInterpretNodes] using hi),
      getElem!_neg st.nodes i hi]
    rfl

theorem mv_semi_seqHonest {M P : Type}
    (codec : Codec.Bytes (View × M)) (st : State P) :
    AbstractMultiview.seqHonest
      (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      AbstractMultiview.seqHonest st.nodes := by
  apply List.ext_getElem
  · simp [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes,
        ProofBuilder.semiInterpretNodes]
  · intro i h1 h2
    simp only [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes,
      ProofBuilder.semiInterpretNodes,
      Dafny.Seq.getElem_gen, Fin.getElem_fin, List.getElem_map]
    split <;> simp_all

theorem mv_initNode_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option MultiviewAPI.Parameters)) (st : State P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (h : ∀ v, ProofBuilder.TreeOverNatInitAt MultiviewImplementation.pp
        (@AbstractView.spec P M Nonce) pcall0 cparams st v)
    (id : Nat) (hid : id < st.nodes.length) (hs : st.nodes[id]!.isSome = true)
    (v : View) : Dafny.IMap.Mem st.nodes[id]!.get! v ∧
      (st.nodes[id]!.get! v).get! = AbstractView.initNode := by
  obtain ⟨hx, hn, hi⟩ := mv_initAt pcall0 cparams st crypto codec v (h v)
  have hm := hn id ⟨hid, hs⟩
  refine ⟨hm, ?_⟩
  have hb := mv_nodesOverNat_bang st.nodes v hn id
  have := (AbstractView.initNodes_iff _).1 hi.1 id ⟨by simpa
                                                        [mv_nodesOverNat_length]
                                                        using hid,
    by rw [hb, Option.isSome_map]; exact hs⟩
  rw [hb] at this
  rcases hnd : st.nodes[id]! with _ | m
  · rw [hnd] at hs; cases hs
  · rw [hnd] at this; simpa using this

theorem mv_interpretInit_node {M P : Type} (codec : Codec.Bytes (View × M))
    (st : State P) (id : Nat) (n : Node)
    (h : ∀ v, Dafny.IMap.Mem n v ∧ (n v).get! = AbstractView.initNode) :
    interpretNode codec st id n = AbstractMultiview.initNode := by
  unfold interpretNode
  simp only [(h 0).1, ite_true, (h 0).2, AbstractView.initNode,
    Option.isSome_none, Bool.false_eq_true, ite_false]
  have : ¬ (Dafny.IMap.Mem n
      (pickFirstNodeCertView n 0 (anyDormantView st.nodes)) ∧
      (n (pickFirstNodeCertView n 0
          (anyDormantView st.nodes))).get!.ccert.isSome = true) := by
    rintro ⟨-, hc⟩; rw [(h _).2] at hc; simp [AbstractView.initNode] at hc
  simp only [this, ite_false]
  rfl

theorem mv_mapParams_identity
    (aparams : List (Option MultiviewAPI.Parameters)) :
    ProofBuilder.mapParams Function_.identity aparams = aparams := by
  apply List.ext_getElem
  · simp [ProofBuilder.mapParams]
  · intro i h1 h2
    simp only [ProofBuilder.mapParams, Dafny.Seq.getElem_gen, Fin.getElem_fin]
    split <;> simp_all [Function_.identity, id_eq]

theorem mv_interpretNode_time {M P : Type} (codec : Codec.Bytes (View × M))
    (st : State P) (id : Nat) (n : Node) (h : Dafny.IMap.Mem n 0) :
    (interpretNode codec st id n).time = (n 0).get!.time := by
  unfold interpretNode
  simp only [h, ite_true]
  split <;> rfl

theorem reachable_state {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (aparams : List (Option MultiviewAPI.Parameters)) (st : State P) :
    let spec := @AbstractView.spec P M Nonce
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    let init := ProofBuilder.TreeOverNatInit MultiviewImplementation.pp
      spec pcall0 cparams
    let tickp := ProofBuilder.TreeOverNatQueryTickOk spec

    ProofBuilder.TransparentSemiReducedConditionsStateAt crypto codec
      (interpretExtra pcall0)
      interpretNode (Invar pcall0) (ProofBuilder.InitAt cparams init)
      (ProofBuilder.PublicInit (S := AbstractMultiview.sig
          (Codec.Bytes (View × M) →
            AbstractMultiview.PrivateCall (Private P)) (Private P)
          (View × M)) aparams
        AbstractMultiview.Init) tickp
      AbstractMultiview.TickOk st := by
  intro spec cparams init tickp
  have hcp : cparams = aparams := mv_mapParams_identity aparams
  refine ⟨fun hi => ?_, fun ⟨hinv, htick⟩ => ?_⟩
  · have hpat : ProofBuilder.honestNodes st.nodes =
        ProofBuilder.honestNodes aparams :=
      hi.1.trans (ProofBuilder.honestNodes_mapParams _ _)
    have hinit := hi.2.2
    have hI : Invar' pcall0 codec st :=
      reachable_stateInvar (Nonce := Nonce) pcall0 crypto codec aparams st
      hi.1 hinit
    have hA := fun v => mv_initAt pcall0 cparams st crypto codec v (hinit v)
    have hN := mv_initNode_at pcall0 cparams st crypto codec hinit
    obtain ⟨hx0, hn0, hi0⟩ := hA 0
    have hpv0 : (Dafny.IMap.get st.extra 0 hx0).params.view = 0 := (hI.1 0).2.2
    have hsend0 : (Dafny.IMap.get st.extra 0 hx0).send = none :=
      Option.isNone_iff_eq_none.mp hi0.2.2.1
    have hcs0 : (Dafny.IMap.get st.extra 0 hx0).cstable = true := hi0.2.2.2.2.1
    have hcm0 : (Dafny.IMap.get st.extra 0 hx0).committing = false := by
      have := hi0.2.2.2.2.2.2.1; simpa using this
    obtain ⟨id0, hid0, hs0⟩ : ∃ id0, id0 < st.nodes.length ∧
        st.nodes[id0]!.isSome = true := by
      have hsup := hI.2.2.1
      have hpos :
          Partition.count (AbstractMultiview.seqHonest st.nodes) > 0 := hsup
      obtain ⟨i, hi, hv⟩ := (Partition.count1 _).1 hpos
      have hil : i < st.nodes.length := by
        simpa [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes] using hi
      refine ⟨i, hil, ?_⟩
      simp only [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes,
          List.getElem_map] at hv
      rw [getElem!_pos st.nodes i hil]; exact hv
    have hE : interpretExtra pcall0 codec st =
        let extra0 := Dafny.IMap.get st.extra 0 hx0
        { params :=
            { leader0 := extra0.params.leader0, duration0 :=
               extra0.params.duration0 },
          priv := interpretPrivate st,
          send := if extra0.send.isNone = true ∨ extra0.send.get!.1.isNone = true then none
            else some (extra0.send.get!.1.get!, extra0.send.get!.2),
          committed0 := decide (AllNodesCommitted st.nodes 0),
          committable := if CommittableView st.nodes
              (pickFirstCommittableView st.nodes 0
                  (anyDormantView st.nodes)) then
            some (decide (∃ h : Dafny.IMap.Mem st.extra
                (pickFirstCommittableView st.nodes 0 (anyDormantView st.nodes)),
              (Dafny.IMap.get st.extra _ h).send.isSome = true ∧
              (Dafny.IMap.get st.extra _ h).send.get!.1.isSome = true))
            else none,
          committing := extra0.committing && decide (ExtraCommitting st),
          pstable := extra0.cstable } := by
      unfold interpretExtra interpretExtraHelper
      exact dite_eq_left_of_eq_true (eq_true hx0)
    have hP : PartialInvar pcall0 codec st := by
      refine ⟨fun v hx => ?_, fun vb v0 _ h1 hs => ?_, fun v _ h hs => ?_⟩
      · obtain ⟨_, _, hi⟩ := hA v
        refine ⟨fun _ => ⟨hi.2.2.2.2.2.1, fun _ => hi.2.2.2.2.1⟩, ?_⟩
        intro id hid
        rw [(AbstractView.initNodes_iff _).1 hi.1 id hid]
        simp [AbstractView.initNode]
      · obtain ⟨_, _, hi⟩ := hA (v0+1)
        have := hi.2.2.1
        rw [Option.isNone_iff_eq_none] at this
        rw [this] at hs; cases hs
      · obtain ⟨_, _, hi⟩ := hA v
        have := hi.2.2.1
        rw [Option.isNone_iff_eq_none] at this
        rw [this] at hs; cases hs
    refine ⟨⟨hI, hP⟩, ?_, ?_⟩
    ·
      intro i p hp
      have h0 := mv_initPin pcall0 cparams st crypto codec 0 (hinit 0) hx0 i _
        (by rw [hcp, ProofBuilder.Params.computeParams_map, honestNode_map]
            exact ⟨p, hp, rfl⟩)
      show MultiviewAPI.Parameters.toPublicParameters p =
          (interpretExtra pcall0 codec st).params
      rw [hE]
      exact MultiviewAPI.PublicParameters.ext
        (congrArg ViewAPI.PublicParameters.leader0 h0)
        (congrArg ViewAPI.PublicParameters.duration0 h0)
    simp only [AbstractMultiview.Init, AbstractMultiview.InitHelper,
      ProofBuilder.semiInterpretStateExtra, hE, hsend0, hcs0, hcm0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [AbstractMultiview.initNodes_iff]
      intro id ⟨hid, hs⟩
      have hid' : id < st.nodes.length := by
        simpa [ProofBuilder.semiInterpretNodes] using hid
      rw [mv_semi_nodes_bang] at hs ⊢
      rw [Option.isSome_map] at hs
      have hN' := hN id hid' hs
      rcases hnd : st.nodes[id]! with _ | n
      · rw [hnd] at hs; cases hs
      · rw [hnd] at hN'
        simp only [Option.map_some, Option.get!_some] at hN' ⊢
        exact mv_interpretInit_node codec st id n hN'
    · rw [mv_semi_seqHonest]
      simpa [ProofBuilder.semiInterpretNodes] using hI.2.2.1
    · simp
    · have hnc : ¬ CommittableView st.nodes
          (pickFirstCommittableView st.nodes 0 (anyDormantView st.nodes)) := by
        rintro ⟨hl, hs, -, hp, -⟩
        rw [(hN _ hl hs _).2] at hp
        simp [AbstractView.initNode] at hp
      simp only [hnc, ite_false, Option.isNone_none]
    · intro h
      have hc := (of_decide_eq_true h) id0 ⟨hid0, hs0⟩
      rw [(hN id0 hid0 hs0 0).2] at hc
      simp [AbstractView.initNode] at hc
    · trivial
    · simp
  · intro hstable id
    rw [AbstractMultiview.nodeTickOk_iff]
    rintro ⟨hid, hs⟩
    simp only [ProofBuilder.semiInterpretStateExtra] at hstable hid hs ⊢
    obtain ⟨hx0, hn0, -⟩ := hinv.1.1 0
    have hid' : id <
        st.nodes.length := by simpa [ProofBuilder.semiInterpretNodes] using hid
    rw [mv_semi_nodes_bang] at hs ⊢
    rw [Option.isSome_map] at hs
    have hm : Dafny.IMap.Mem st.nodes[id]!.get! 0 := hn0 id ⟨hid', hs⟩
    have hb := mv_nodesOverNat_bang st.nodes 0 hn0 id
    have ht := ((AbstractView.nodeTickOk_iff _ _).1 ((htick 0 hx0).2 hstable id)
      ⟨by simpa [mv_nodesOverNat_length] using hid',
      by rw [hb, Option.isSome_map]; exact hs⟩).1
    rw [hb] at ht
    rcases hnd : st.nodes[id]! with _ | n
    · rw [hnd] at hs; cases hs
    · rw [hnd] at ht hm
      simp only [Option.map_some, Option.get!_some] at ht ⊢
      rw [mv_interpretNode_time codec st id n hm]
      exact ht

theorem privateCertificateValue_proxy_at {M P : Type}
    (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (ex : ExtraState P) (view : View)
    (pcert : ValueCertificate) (h1 : Dafny.IMap.Mem ex view) :
    let vcodec := JoinProgram.codecAt codec view
    let epcertx := checkEarlierPrepareCertificateProxy pcall0 codec ex view
    AbstractView.privateCertificateValue (pcall0 vcodec).pcertx epcertx
        (Dafny.IMap.get ex view h1).priv view pcert =
      checkEarlierPrepareCertificateProxy pcall0 codec ex (view+1) pcert :=
  (mv_proxy_succ pcall0 codec ex view h1 pcert).symm

theorem viewProofCheck_extensional {P : Type} (vcertx : P → (ValueCertificate →
      Option ViewValue) → ViewProof →
        Option (Option ValueCertificate)) (priv : P)
    (lcertx rcertx : ValueCertificate → Option ViewValue) (vproof : ViewProof)
    (h1 : AbstractView.PrivateViewProofCheckMonotonic vcertx)
    (h2 : ∀ pcert, lcertx pcert = rcertx pcert) :
    vcertx priv lcertx vproof = vcertx priv rcertx vproof := by
  have hlr :
      AbstractView.CheckEarlierPrepareCertificateMonotonic lcertx rcertx :=
    fun p _ => (h2 p).symm
  have hrl :
      AbstractView.CheckEarlierPrepareCertificateMonotonic rcertx lcertx :=
    fun p _ => h2 p
  by_cases hl : (vcertx priv lcertx vproof).isSome = true
  · exact (h1 lcertx rcertx priv vproof hlr hl).symm
  · by_cases hr : (vcertx priv rcertx vproof).isSome = true
    · exact h1 rcertx lcertx priv vproof hrl hr
    · rw [Option.not_isSome_iff_eq_none.mp hl,
          Option.not_isSome_iff_eq_none.mp hr]

theorem viewProof_localization {P M Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option MultiviewAPI.Parameters))
    (codec : Codec.Bytes (View × M)) (st : State P)
    (id : NodeID) (evt : Event) (qy : Query) (view : View) (vproof : ViewProof)
    (h1 : Invar' pcall0 codec st) (h2 :
      let spec := @AbstractView.spec P M Nonce
      let qyp := ProofBuilder.TreeOverNatQueryValid spec crypto codec pcall0
      qyp st id evt qy) :
    ∃ h : Dafny.IMap.Mem st.extra view,
      let vcodec := JoinProgram.codecAt codec view
      let priv := (Dafny.IMap.get st.extra view h).priv
      let epcertx :=
        checkEarlierPrepareCertificateProxy pcall0 codec st.extra view
      let apcertx := AbstractView.privateCertificateValue (pcall0 vcodec).pcertx
        epcertx priv view
      let ccheck :=
        MultiviewImplementation.checkEarlierPrepareCertificateImpl qy (view+1)
      let res := (qy.fn view).checkReceivedNewViewMessage ccheck vproof ()
      let pcert := (pcall0 vcodec).vcertx priv apcertx vproof
      AbstractView.CheckPrepareCertificateLocalizes ccheck apcertx ∧
      AbstractView.CheckViewProofLocalizesAt priv apcertx epcertx ccheck view
        vproof res pcert := by
  obtain ⟨hx, -, hpv⟩ := h1.1 view
  refine ⟨hx, ?_⟩
  intro vcodec priv epcertx apcertx ccheck res pcert
  have hl : AbstractView.CheckPrepareCertificateLocalizes ccheck apcertx := by
    intro cert
    exact (check_earlier_prepare_certificate_localization_state_aux pcall0
      crypto cparams codec st id evt qy (view+1) h1.1 h2 cert).trans
        (mv_proxy_succ pcall0 codec st.extra view hx cert)
  refine ⟨hl, ?_⟩
  obtain ⟨hx', hq⟩ := h2 view
  simp only [AbstractView.spec, AbstractView.QueryValid,
      AbstractView.QueryValidHelper] at hq
  have hpv' : (Dafny.IMap.get st.extra view hx').params.view = view := hpv
  have := hq.2.1.1 epcertx ccheck vproof
  simp only [hpv'] at this
  exact this

theorem viewProof_localization_args {M P Nonce : Type}
    (args : NextArgs M P Nonce) (view : View) (vproof : ViewProof)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (qy : Query) (hqy : args.qy = some qy) :
    ∃ h : Dafny.IMap.Mem args.st.extra view,
      let vcodec := JoinProgram.codecAt args.codec view
      let priv := (Dafny.IMap.get args.st.extra view h).priv
      let epcertx := checkEarlierPrepareCertificateProxy args.pcall0 args.codec
        args.st.extra view
      let apcertx :=
        AbstractView.privateCertificateValue (args.pcall0 vcodec).pcertx
        epcertx priv view
      let ccheck :=
        MultiviewImplementation.checkEarlierPrepareCertificateImpl qy (view+1)
      let res := (qy.fn view).checkReceivedNewViewMessage ccheck vproof ()
      let pcert := (args.pcall0 vcodec).vcertx priv apcertx vproof
      AbstractView.CheckPrepareCertificateLocalizes ccheck apcertx ∧
      AbstractView.CheckViewProofLocalizesAt priv apcertx epcertx ccheck view
        vproof res pcert := by
  have hb := h2.1.2 (by rw [hqy]; rfl)
  rcases hbase : args.tr.base with g | ⟨dest, ctx, l⟩
  · rw [hbase] at hb; exact hb.elim
  have hq := h2.2.1
  unfold QueryValidityHelper at hq
  rw [hqy, hbase] at hq
  exact viewProof_localization args.pcall0 args.crypto args.cparams args.codec
    args.st dest _ qy view vproof h1 hq

theorem privateCall_commit_checkViewProofEquivalence {P M Nonce : Type}
    (pcall0 : PrePrivateCall M P) (qy : Query) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (cparams : List (Option MultiviewAPI.Parameters)) (st : State P)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature)
    (lcheck rcheck : ViewProof → Future)
    (view : View) (h1 : Invar' pcall0 codec st)
    (h2 : AbstractView.CheckViewProofEquivalent lcheck rcheck)
    (h3 : Dafny.IMap.Mem st.extra view) (h4 :
      let spec := @AbstractView.spec P M Nonce
      let qyp := ProofBuilder.TreeOverNatQueryValid spec crypto codec pcall0
      qyp st id (.message msg sigs) qy) :
    let codecv := JoinProgram.codecAt codec view
    (pcall0 codecv).commit lcheck (Dafny.IMap.get st.extra view h3).priv id msg
      sigs =
      (pcall0 codecv).commit rcheck (Dafny.IMap.get st.extra view h3).priv
        id msg sigs := by
  obtain ⟨_, hq⟩ := h4 view
  simp only [AbstractView.spec, AbstractView.QueryValid,
      AbstractView.QueryValidHelper] at hq
  exact hq.2.2.2.2.2.2 _ _ _ _ _ _ h2

theorem privateCall_viewProof_unsealEquivalence {P M Nonce : Type}
    (pcall0 : PrePrivateCall M P) (qy : Query) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (cparams : List (Option MultiviewAPI.Parameters)) (st : State P)
    (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) (lunseal runseal : PreprepareAPI.UnsealQ)
    (view : View) (h1 : Invar' pcall0 codec st)
    (h2 : AbstractView.UnsealEquivalent lunseal runseal)
    (h3 : Dafny.IMap.Mem st.extra view) (h4 :
      let spec := @AbstractView.spec P M Nonce
      let qyp := ProofBuilder.TreeOverNatQueryValid spec crypto codec pcall0
      qyp st id (.message msg sigs) qy) :
    let codecv := JoinProgram.codecAt codec view
    (pcall0 codecv).vproof lunseal (Dafny.IMap.get st.extra view h3).priv id msg
      sigs =
      (pcall0 codecv).vproof runseal (Dafny.IMap.get st.extra view h3).priv
        id msg sigs := by
  obtain ⟨_, hq⟩ := h4 view
  simp only [AbstractView.spec, AbstractView.QueryValid,
      AbstractView.QueryValidHelper] at hq
  exact hq.2.2.2.2.2.1 _ _ _ _ _ _ h2

theorem committed_node_has_viewProof {P M : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (id : NodeID) (view : View)
    (h1 : Invar' pcall0 codec st) (h2 : PartialInvarViews pcall0 codec st)
    (h3 : id < st.nodes.length) (h4 : st.nodes[id]!.isSome = true)
    (h5 : Dafny.IMap.Mem st.nodes[id]!.get! view)
    (h6 : (st.nodes[id]!.get! view).get!.ccert.isSome = true) :
    (st.nodes[id]!.get! view).get!.vproof.isSome = true := by
  obtain ⟨hx, hn, _⟩ := h1.1 view
  have hv := (h2 view hx).2 id
  have hb : (ProofBuilder.nodesOverNat st.nodes view)[id]! =
      some (st.nodes[id]!.get! view).get! := by
    rw [mv_nodesOverNat_bang st.nodes view hn]
    rcases hnd : st.nodes[id]! with _ | m
    · rw [hnd] at h4; cases h4
    · rfl
  simp only [PartialNodeInvarAt1, mv_nodesOverNat_length, hb,
    Option.isSome_some, Option.get!_some] at hv
  obtain ⟨-, -, -, hc4, -, -⟩ := hv ⟨h3, trivial⟩
  by_contra hc
  have := hc4 (by simpa using hc)
  rw [Option.isNone_iff_eq_none] at this
  rw [this] at h6
  exact absurd h6 (by simp)

theorem mvf8_interpretExtra_priv {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) :
    (interpretExtra pcall0 codec st).priv = interpretPrivate st := by
  simp only [interpretExtra, interpretExtraHelper]
  split <;> rfl

theorem mvf8_check_for_viewProof_eq {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (view : View)
    (cert : ValueCertificate) : checkPrepareCertificateForViewProof pcall0 codec
      (interpretPrivate st) view cert =
      checkEarlierPrepareCertificateProxy pcall0 codec st.extra view cert := by
  simp only [checkPrepareCertificateForViewProof,
    checkPrepareCertificateForViewProofHelper,
    checkEarlierPrepareCertificateProxy,
      checkEarlierPrepareCertificateProxyPriv, interpretPrivate]
  by_cases hm : Dafny.IMap.Mem st.extra cert.view
  · have e0 : extraPrivs st.extra cert.view =
        some (Dafny.IMap.get st.extra cert.view hm).priv := by
      unfold extraPrivs; simp only [hm, ↓reduceDIte]
    have hm' := Dafny.IMap.mem_of_eq_some _ _ _ e0
    simp only [hm, hm', ↓reduceDIte, not_true_eq_false]
    rw [Dafny.IMap.get_of_eq_some _ _ _ e0 hm']
  · have e0 : extraPrivs st.extra cert.view = none := by
      unfold extraPrivs; simp only [hm, ↓reduceDIte]
    have hm' := Dafny.IMap.not_mem_of_eq_none _ _ e0
    simp only [hm, hm', ↓reduceDIte, not_false_eq_true]

theorem mvf8_queryValid_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option MultiviewAPI.Parameters))
    (codec : Codec.Bytes (View × M)) (st : State P)
    (id : NodeID) (evt : Event) (qy : Query)
    (h : ProofBuilder.TreeOverNatQueryValid (@AbstractView.spec P M Nonce)
        crypto codec pcall0 st id evt qy) (key : View) :
    ∃ hk : Dafny.IMap.Mem st.extra key,
      AbstractView.QueryValidHelper (pcall0 (JoinProgram.codecAt codec key))
        crypto (JoinProgram.codecAt codec key)
        ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra key hk,
          ProofBuilder.nodesOverNat st.nodes key⟩ id
            (JoinProgram.eventFor key codec.dec evt) (qy.fn key) :=
  h key

theorem mvf8_started_below_bound (nodes : List (Option Node))
    (h : ExistsDormantView nodes)
    (id : Nat) (hid : id < nodes.length ∧ nodes[id]!.isSome = true)
    (v : View) (hm : Dafny.IMap.Mem nodes[id]!.get! v)
    (hvp : (nodes[id]!.get! v).get!.vproof.isSome = true) :
    v < anyDormantView nodes := by
  by_contra hc
  have hd : DormantView nodes (anyDormantView nodes) := by
    unfold anyDormantView; simp only [h, ↓reduceDIte]; exact
        Classical.choose_spec h
  have := hd v (by unfold View at *; omega) id ⟨hid.1, hid.2, hm⟩
  simp_all

theorem mvf8_establish_unsealEquivalence_aux {P M Nonce : Type}
    (unseal0 : MultiviewAPI.UnsealQ) (qy : Query) (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option MultiviewAPI.Parameters))
    (codec : Codec.Bytes (View × M)) (st : State P)
    (id : NodeID) (evt : Event) (h1 : Invar' pcall0 codec st) (h2 :
      let spec := @AbstractView.spec P M Nonce
      let qyp := ProofBuilder.TreeOverNatQueryValid spec crypto codec pcall0
      qyp st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (msg : Runtime.Message) (sigs : List Signature)
      (hevt : evt = .message msg sigs)
    (view : View) (vmsg : M) (hdec : codec.dec msg = some (view, vmsg)) :
    let apcall := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec
      (interpretExtra pcall0) interpretNode st
    let anode := interpretNode codec st id st.nodes[id]!.get!
    let asp := AbstractMultiview.proxy unseal0 (apcall codec) crypto ast anode
    let vunseal := unsealAtView pcall0 codec view unseal0 asp.extra.priv
    let unseal_ := MultiviewImplementation.unsealImpl qy view unseal0
    AbstractView.UnsealEquivalent vunseal unseal_ := by
  intro apcall ast anode asp vunseal unseal_
  have hpriv : asp.extra.priv = interpretPrivate st :=
      mvf8_interpretExtra_priv pcall0 codec st
  show ∀ vp, vunseal vp () = unseal_ vp ()
  intro vp
  simp only [vunseal, unseal_, hpriv]
  by_cases hv0 : view = 0
  · subst hv0
    simp only [unsealAtView, MultiviewImplementation.unsealImpl, ↓reduceIte,
      MultiviewImplementation.unsealImplZero]
    rcases unseal0 vp () with _ | _ | v <;> rfl
  · have hm1 : Dafny.IMap.Mem (interpretPrivate st).extra (view - 1) :=
        (h1.1 (view - 1)).1
    obtain ⟨hm1', hloc1, hat⟩ :=
      viewProof_localization pcall0 crypto cparams codec st id evt qy
      (view - 1) vp h1 h2
    have hvv : view - 1 + 1 = view := by unfold View at *; omega
    simp
      only [unsealAtView, hv0, ↓reduceIte, MultiviewImplementation.unsealImpl,
      MultiviewImplementation.unsealImplNonzero,
        MultiviewImplementation.unsealImplHelper]
    have hm1n : ¬ ¬ Dafny.IMap.Mem (interpretPrivate st).extra (view - 1) :=
        not_not.mpr hm1
    simp only [hm1n, ↓reduceDIte]
    obtain ⟨hk, hqv⟩ := mvf8_queryValid_at pcall0 crypto cparams codec st id evt
        qy h2 (view - 1)
    obtain ⟨-, -, -, -, hmono, -, -⟩ := hqv
    have eg : Dafny.IMap.get (interpretPrivate st).extra (view - 1) hm1 =
        Dafny.IMap.get st.extra (view - 1) hm1' := rfl
    have hpt : ∀ c, checkPrepareCertificateForViewProof pcall0 codec
        (interpretPrivate st) view c = AbstractView.privateCertificateValue
          (pcall0 (JoinProgram.codecAt codec (view - 1))).pcertx
          (checkEarlierPrepareCertificateProxy pcall0 codec st.extra (view - 1))
          (Dafny.IMap.get st.extra (view - 1) hm1').priv (view - 1) c := by
      intro c
      rw [mvf8_check_for_viewProof_eq,
          privateCertificateValue_proxy_at pcall0 codec st.extra
            (view-1) c hm1',
        hvv]
    have hext := viewProofCheck_extensional _
      (Dafny.IMap.get st.extra (view - 1) hm1').priv _ _ vp hmono hpt
    simp only [eg, hext]
    have hsel : ∀ c : ValueCertificate,
        (if c.view = view - 1 then
          (pcall0 (JoinProgram.codecAt codec (view - 1))).pcertx
            (Dafny.IMap.get st.extra (view - 1) hm1').priv c
        else checkPrepareCertificateForViewProof pcall0 codec
              (interpretPrivate st) view c) =
        AbstractView.privateCertificateValue
          (pcall0 (JoinProgram.codecAt codec (view - 1))).pcertx
          (checkEarlierPrepareCertificateProxy pcall0 codec st.extra (view - 1))
          (Dafny.IMap.get st.extra (view - 1) hm1').priv (view - 1) c := by
      intro c
      split_ifs with hc
      · simp [AbstractView.privateCertificateValue,
            AbstractView.privateCertificateValueHelper, hc]
      · rw [hpt]
    simp only [hsel]
    have hat' := hat hloc1
    revert hat'
    generalize AbstractView.privateCertificateValue
          (pcall0 (JoinProgram.codecAt codec (view - 1))).pcertx
          (checkEarlierPrepareCertificateProxy pcall0 codec st.extra (view - 1))
          (Dafny.IMap.get st.extra (view - 1) hm1').priv (view - 1) = A
    generalize (pcall0 (JoinProgram.codecAt codec (view - 1))).vcertx
      (Dafny.IMap.get st.extra (view - 1) hm1').priv A vp = pc
    generalize (qy.fn (view - 1)).checkReceivedNewViewMessage
        (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy
            (view - 1 + 1)) vp () = r
    intro ⟨e1, e2⟩
    rcases pc with _ | _ | c
    · have : r = none := by simpa using e1
      subst this; simp [MultiviewImplementation.unsealHelper2]
    · have hr : r.isSome = true := by simpa using e1
      have := (e2 rfl).1 rfl
      rcases r with _ | _ | ⟨v, c'⟩
      · simp at hr
      · simp [MultiviewImplementation.unsealHelper2]
      · simp at this
    · obtain ⟨-, f2⟩ := e2 rfl
      obtain ⟨g1, g2, g3⟩ := f2 rfl
      rcases r with _ | _ | ⟨v, c'⟩
      · simp at e1
      · simp at g1
      · simp only [Option.get!_some] at g2 g3
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at g3
        subst g2
        simp [MultiviewImplementation.unsealHelper2, ← g3]

theorem mvf8_viewZeroSend_aux {P M : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (view : View) (h1 : Invar' pcall0 codec st)
    (h2 : AllSendProvenanceInvar pcall0 codec st) : ViewZeroSend st view := by
  induction view using Nat.strong_induction_on with
  | _ view ih =>
    intro hm1 ⟨hs1, hv1⟩
    obtain ⟨vproof, hp⟩ := h2 (view+1) (Nat.succ_pos _) hm1 hs1
    simp only [Nat.add_sub_cancel] at hp
    obtain ⟨h0, h1', hpm, hvs⟩ := hp
    simp only [SendProvenanceInvarViewState] at hvs
    obtain ⟨-, hres, -, hsome, hnone⟩ := hvs
    revert hpm hres hsome hnone
    generalize (pcall0 (JoinProgram.codecAt codec view)).vcertx
      (Dafny.IMap.get st.extra view h0).priv
      (AbstractView.privateCertificateValue
        (pcall0 (JoinProgram.codecAt codec view)).pcertx
        (checkEarlierPrepareCertificateProxy pcall0 codec st.extra view)
        (Dafny.IMap.get st.extra view h0).priv view) vproof = R
    intro hpm hres hsome hnone
    rcases R with _ | _ | c
    · simp at hres
    · have := hnone rfl
      rw [Option.isNone_iff_eq_none] at this
      rw [this] at hv1; cases hv1
    · simp only [Option.isSome_some, Option.get!_some, true_and, ite_true]
          at hpm hsome
      obtain ⟨-, hle, -, hes, heq⟩ := hsome trivial
      by_cases hc : c.view = 0
      · have hpm0 : Dafny.IMap.Mem st.extra 0 := hc ▸ hpm
        refine ⟨hpm0, ?_⟩
        have hg : Dafny.IMap.get st.extra c.view hpm =
            Dafny.IMap.get st.extra 0 hpm0 := by
          revert hpm; rw [hc]; intro hpm; rfl
        rw [← hg]; exact ⟨hes, heq⟩
      · have hk : c.view - 1 + 1 = c.view := by unfold View at *; omega
        have hpm' : Dafny.IMap.Mem st.extra (c.view - 1 + 1) := hk ▸ hpm
        have hg : Dafny.IMap.get st.extra (c.view - 1 + 1) hpm' =
            Dafny.IMap.get st.extra c.view hpm := by
          revert hpm'; rw [hk]; intro hpm'; rfl
        obtain ⟨h00, hs0, he0⟩ := ih (c.view - 1)
          (by unfold View at *; omega) hpm'
          ⟨by rw [hg]; exact hes, by rw [hg, heq]; exact hv1⟩
        exact ⟨h00, hs0, by rw [he0, hg, heq]⟩

theorem mvf8_commit_ok_iff {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (unseal0 : MultiviewAPI.UnsealQ)
    (st : State P) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) (view : View) (vmsg : M)
    (hdec : codec.dec msg = some (view, vmsg))
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h6 : Dafny.IMap.Mem st.extra view)
    (hm : Dafny.IMap.Mem st.nodes[id]!.get! view)
    (unseal_ : PreprepareAPI.UnsealQ) (hU : AbstractView.UnsealEquivalent
      (unsealAtView pcall0 codec view unseal0 (interpretPrivate st))
      unseal_) (hVP : (pcall0 (JoinProgram.codecAt codec view)).vproof
        (unsealAtView pcall0 codec view unseal0 (interpretPrivate st))
        (Dafny.IMap.get st.extra view h6).priv id msg sigs =
      (pcall0 (JoinProgram.codecAt codec view)).vproof unseal_
        (Dafny.IMap.get st.extra view h6).priv id msg sigs)
    (hC : (pcall0 (JoinProgram.codecAt codec view)).commit
        (checkViewProofForCommit pcall0 codec view unseal0
            (interpretPrivate st))
        (Dafny.IMap.get st.extra view h6).priv id msg sigs =
      (pcall0 (JoinProgram.codecAt codec view)).commit
        (ViewAPI.checkViewProof unseal_)
        (Dafny.IMap.get st.extra view h6).priv id msg sigs) :
    let ex := Dafny.IMap.get st.extra view h6
    let pcall := pcall0 (JoinProgram.codecAt codec view)
    let commitR :=
      pcall.commit (ViewAPI.checkViewProof unseal_) ex.priv id msg sigs
    let vpR := pcall.vproof unseal_ ex.priv id msg sigs
    (PrivateCommitOk pcall0 codec unseal0 (interpretPrivate st) id msg sigs ↔
      CommittableView st.nodes view ∧ ex.send.isSome = true ∧
        commitR.isSome = true ∧
      commitR.get!.2 = ex.send.get!.1 ∧
      ((st.nodes[id]!.get! view).get!.vproof.isNone = true →
        vpR.isSome = true ∧ (unseal_ vpR.get! ()).isSome = true)) ∧
    privateCommitHelper pcall0 codec unseal0 (interpretPrivate st) id msg sigs =
      if PrivateCommitOk pcall0 codec unseal0 (interpretPrivate st)
        id msg sigs then
        some commitR.get!.2 else none := by
  intro ex pcall commitR vpR
  refine ⟨?_, ?_⟩
  · have hn : (interpretPrivate st).nodes = st.nodes := rfl
    have hx : (interpretPrivate st).extra = st.extra := rfl
    simp only [PrivateCommitOk, hdec, Option.isSome_some, true_and, hn]
    simp only [hx]
    have hU' :
      ∀ vp, unsealAtView pcall0 codec view unseal0 (interpretPrivate st) vp () =
      unseal_ vp () := hU
    simp only [hC, hVP, hU']
    constructor
    · rintro ⟨-, -, _, -, hcv, a, b, c, d⟩
      exact ⟨hcv, a, b, c, d⟩
    · rintro ⟨hcv, a, b, c, d⟩
      exact ⟨h3.1, h3.2, h6, hm, hcv, a, b, c, d⟩
  · unfold privateCommitHelper
    split_ifs with hok
    · simp only [hdec]
      have hx : Dafny.IMap.Mem (interpretPrivate st).extra view := h6
      rw [dite_eq_left_of_eq_true (eq_true hx)]
      exact congrArg (fun o => some o.get!.2) hC
    · rfl

theorem mvf8_first_committable (nodes : List (Option Node)) (v bound : View)
    (hc : CommittableView nodes v) (hv : v < bound) :
    CommittableView nodes (pickFirstCommittableView nodes 0 bound) ∧
      pickFirstCommittableView nodes 0 bound ≤ v := by
  have hs := pickFirstCommittableView_spec nodes 0 bound
  generalize pickFirstCommittableView nodes 0 bound = r at hs ⊢
  unfold FirstCommittableView at hs
  unfold View at *
  have g1 : ¬ 0 ≥ bound := by omega
  simp only [g1, ite_false] at hs
  by_cases g2 : CommittableView nodes 0
  · simp only [g2, ite_true] at hs; subst hs; exact ⟨g2, Nat.zero_le _⟩
  simp only [g2, ite_false] at hs
  obtain ⟨-, hrb, hnone, hlast⟩ := hs
  by_cases g3 : r ≤ v
  · have : r < bound := by omega
    simp only [this, ite_true] at hlast
    exact ⟨hlast, g3⟩
  · exact absurd hc (hnone v ⟨Nat.zero_le _, Nat.lt_of_not_le g3⟩)

theorem mvf8_first_node_cert (node : Node) (v bound : View)
    (hm : Dafny.IMap.Mem node v) (hc : (node v).get!.ccert.isSome = true)
    (hv : v < bound) :
    Dafny.IMap.Mem node (pickFirstNodeCertView node 0 bound) ∧
      (node (pickFirstNodeCertView node 0 bound)).get!.ccert.isSome = true := by
  have hs := pickFirstNodeCertView_spec node 0 bound
  generalize pickFirstNodeCertView node 0 bound = r at hs ⊢
  unfold FirstNodeCertView at hs
  unfold View at *
  have g1 : ¬ 0 ≥ bound := by omega
  simp only [g1, ite_false] at hs
  by_cases g2 : Dafny.IMap.Mem node 0 ∧ (node 0).get!.ccert.isSome = true
  · simp only [g2] at hs; subst hs; exact g2
  simp only [g2, ite_false] at hs
  obtain ⟨-, hrb, hnone, hlast⟩ := hs
  by_cases g3 : r ≤ v
  · have : r < bound := by omega
    simp only [this, ite_true] at hlast
    exact hlast
  · have := hnone v ⟨Nat.zero_le _, Nat.lt_of_not_le g3, hm⟩
    simp_all

theorem mvf8_abs_checkViewProof {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (unseal0 : MultiviewAPI.UnsealQ)
    (priv : Private P) (node : AbstractMultiview.Node) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) :
    AbstractMultiview.CheckViewProof (interpretPrivateCall pcall0 codec)
      unseal0 priv node id (.message msg sigs) := by
  intro hs
  simp only [interpretPrivateCall, privateViewProof, privateViewProofHelper]
      at hs ⊢
  split at hs
  · simp at hs
  · split_ifs at hs ⊢ with ha hb hc
    · exact ⟨hc.2.1, hc.2.2⟩
    all_goals simp at hs

theorem mvf8_interpret_ccert {M P : Type} (codec : Codec.Bytes (View × M))
    (st : State P) (id : NodeID) (n : Node) (v : View)
    (h0 : Dafny.IMap.Mem n 0) (hv : Dafny.IMap.Mem n v)
    (hc : (n v).get!.ccert.isSome = true) (hb : v < anyDormantView st.nodes) :
    (interpretNode codec st id n).ccert.isSome = true := by
  have hf := mvf8_first_node_cert n v (anyDormantView st.nodes) hv hc hb
  unfold interpretNode
  simp only [h0, ite_true]
  by_cases hc0 : (n 0).get!.ccert.isSome = true
  · simp [hc0]
  · simp only [hc0, Bool.false_eq_true, ite_false, Option.isSome_none]
    simp [hf.1, hf.2]

theorem mvf8_convert_committable (nodes : List (Option Node))
    (view : View) (h1 : ViewsInNodes nodes view) :
    (CommittableView nodes view ↔ CommittableView1
        (ProofBuilder.nodesOverNat nodes view)) := by
  have hs : AbstractMultiview.seqHonest (ProofBuilder.nodesOverNat nodes view) =
      AbstractMultiview.seqHonest nodes := mv_seqHonest_over_nat nodes view h1
  unfold CommittableView CommittableView1
  rw [hs, mv_nodesCommitSends_over_nat nodes view h1]
  exact mv_node_cond_and nodes view h1 _
      (fun n => n.pcert.isSome = true ∧ n.pcommit = true)

theorem mvf8_sent_below_bound {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (view : View) (h1 : Invar' pcall0 codec st)
    (h6 : Dafny.IMap.Mem st.extra view)
    (hs : (Dafny.IMap.get st.extra view h6).send.isSome = true) :
    view < anyDormantView st.nodes := by
  obtain ⟨hx1, -, -⟩ := h1.1 (view+1)
  obtain ⟨-, hn, -⟩ := h1.1 view
  have hns := (h1.2.2.2 view h6 hx1).1.2.2.2.1 hs
  simp only [NoNodesStartedView1, not_forall] at hns
  obtain ⟨id, ⟨hl, hsm⟩, hvp⟩ := hns
  have hb := mv_nodesOverNat_bang st.nodes view hn id
  rw [mv_nodesOverNat_length] at hl
  rw [hb, Option.isSome_map] at hsm
  rw [hb] at hvp
  have hm := hn id ⟨hl, hsm⟩
  refine mvf8_started_below_bound st.nodes h1.2.1 id ⟨hl, hsm⟩ view hm ?_
  rcases hnd : st.nodes[id]! with _ | n
  · rw [hnd] at hsm; cases hsm
  · rw [hnd] at hvp; simp only [Option.map_some, Option.get!_some] at hvp
    simp only [Option.get!_some]
    simpa [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] using hvp

theorem mvf8_committable_facts {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (view : View) (h1 : Invar' pcall0 codec st)
    (h7 : PartialInvar pcall0 codec st) (h6 : Dafny.IMap.Mem st.extra view)
    (hc : CommittableView st.nodes view)
    (hs : (Dafny.IMap.get st.extra view h6).send.isSome = true) :
    let E := interpretExtra pcall0 codec st
    E.committable.isSome = true ∧
      (E.committable.get! = true → E.send.isSome = true) ∧
    (if E.committable.get! = true then some E.send.get!.1 else none) =
      (Dafny.IMap.get st.extra view h6).send.get!.1 := by
  intro E
  obtain ⟨hx0, -, -⟩ := h1.1 0
  have hb := mvf8_sent_below_bound pcall0 codec st view h1 h6 hs
  set cv :=
      pickFirstCommittableView st.nodes 0 (anyDormantView st.nodes) with hcv
  obtain ⟨hcc, hle⟩ := mvf8_first_committable st.nodes view _ hc hb
  rw [← hcv] at hcc hle
  obtain ⟨hxc, hnc, -⟩ := h1.1 cv
  obtain ⟨hxc1, -, -⟩ := h1.1 (cv+1)
  have hsc : (Dafny.IMap.get st.extra cv hxc).send.isSome = true :=
    (h1.2.2.2 cv hxc hxc1).1.2.2.1
      ((mvf8_convert_committable st.nodes cv hnc).1 hcc)
  have heq : (Dafny.IMap.get st.extra cv hxc).send.get!.1 =
      (Dafny.IMap.get st.extra view h6).send.get!.1 := by
    by_cases he : cv = view
    · subst he; rfl
    · have hk : view - 1 + 1 = view := by unfold View at *; omega
      have hg : ∀ (w : Nat) (hw : Dafny.IMap.Mem st.extra w) (e : w = view),
          Dafny.IMap.get st.extra w hw = Dafny.IMap.get st.extra view h6 := by
        intro w hw e; subst e; rfl
      have h6' : Dafny.IMap.Mem st.extra (view - 1 + 1) := hk ▸ h6
      obtain ⟨_, _, hq⟩ :=
        committableView_matchingEarlierSend_aux st cv (view - 1) h7.2.1
        ((mvf8_convert_committable st.nodes cv hnc).1 hcc)
        (by unfold View at *; omega) h6' (by rw [hg _ h6' hk]; exact hs)
      rw [hq, hg _ h6' hk]
  have hcom : E.committable = some (decide (∃ h : Dafny.IMap.Mem st.extra cv,
      (Dafny.IMap.get st.extra cv h).send.isSome = true ∧
      (Dafny.IMap.get st.extra cv h).send.get!.1.isSome = true)) := by
    simp only [E, interpretExtra, interpretExtraHelper]
    rw [dite_eq_left_of_eq_true (eq_true hx0)]
    simp only [← hcv, hcc, ite_true]
  have hsend : E.send = if (Dafny.IMap.get st.extra 0 hx0).send.isNone = true ∨
      (Dafny.IMap.get st.extra 0 hx0).send.get!.1.isNone = true then none
      else some ((Dafny.IMap.get st.extra 0 hx0).send.get!.1.get!,
        (Dafny.IMap.get st.extra 0 hx0).send.get!.2) := by
    simp only [E, interpretExtra, interpretExtraHelper]
    rw [dite_eq_left_of_eq_true (eq_true hx0)]
  rw [hcom]
  by_cases hv : (Dafny.IMap.get st.extra cv hxc).send.get!.1.isSome = true
  · have hd : decide (∃ h : Dafny.IMap.Mem st.extra cv,
        (Dafny.IMap.get st.extra cv h).send.isSome = true ∧
        (Dafny.IMap.get st.extra cv h).send.get!.1.isSome = true) = true :=
      decide_eq_true ⟨hxc, hsc, hv⟩
    obtain ⟨h00, hs0, he0⟩ : ∃ h00 : Dafny.IMap.Mem st.extra 0,
        (Dafny.IMap.get st.extra 0 h00).send.isSome = true ∧
        (Dafny.IMap.get st.extra 0 h00).send.get!.1 =
          (Dafny.IMap.get st.extra cv hxc).send.get!.1 := by
      by_cases hc0 : cv = 0
      · have hg : ∀ (w : Nat) (hw : Dafny.IMap.Mem st.extra w) (e : w = cv),
            Dafny.IMap.get st.extra w hw = Dafny.IMap.get st.extra cv hxc := by
          intro w hw e; subst e; rfl
        exact
            ⟨hx0, by rw [hg 0 hx0 hc0.symm]; exact hsc, by
                      rw [hg 0 hx0 hc0.symm]⟩
      · have hk : cv - 1 + 1 = cv := by unfold View at *; omega
        have hg : ∀ (w : Nat) (hw : Dafny.IMap.Mem st.extra w) (e : w = cv),
            Dafny.IMap.get st.extra w hw = Dafny.IMap.get st.extra cv hxc := by
          intro w hw e; subst e; rfl
        have hxc' : Dafny.IMap.Mem st.extra (cv - 1 + 1) := hk ▸ hxc
        obtain ⟨h00, hs0, he0⟩ :=
          mvf8_viewZeroSend_aux pcall0 codec st (cv - 1) h1 h7.2.2 hxc'
          ⟨by rw [hg _ hxc' hk]; exact hsc, by rw [hg _ hxc' hk]; exact hv⟩
        exact ⟨h00, hs0, by rw [he0, hg _ hxc' hk]⟩
    have hs0' : (Dafny.IMap.get st.extra 0 hx0).send.isSome = true := hs0
    have he0' : (Dafny.IMap.get st.extra 0 hx0).send.get!.1 =
        (Dafny.IMap.get st.extra cv hxc).send.get!.1 := he0
    have hcond : ¬ ((Dafny.IMap.get st.extra 0 hx0).send.isNone = true ∨
        (Dafny.IMap.get st.extra 0 hx0).send.get!.1.isNone = true) := by
      rintro (h | h)
      · rw [Option.isNone_iff_eq_none] at h; rw [h] at hs0'; cases hs0'
      · rw [he0', Option.isNone_iff_eq_none] at h; rw [h] at hv; cases hv
    rw [hsend]
    simp only [hcond, ite_false]
    rw [hd]
    refine ⟨rfl, fun _ => rfl, ?_⟩
    simp only [Option.get!_some, ite_true]
    rw [he0', heq]
    have hvv : (Dafny.IMap.get st.extra view h6).send.get!.1.isSome = true :=
        heq ▸ hv
    exact Option.some_get! _ hvv
  · have hd : decide (∃ h : Dafny.IMap.Mem st.extra cv,
        (Dafny.IMap.get st.extra cv h).send.isSome = true ∧
        (Dafny.IMap.get st.extra cv h).send.get!.1.isSome = true) = false :=
      decide_eq_false (fun ⟨_, _, h'⟩ => hv h')
    rw [hd]
    refine ⟨rfl, (fun h => by cases h), ?_⟩
    simp only [Option.get!_some, Bool.false_eq_true, ite_false]
    rw [← heq]
    simp only [Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at hv
    exact hv.symm

theorem match_commitReceiveTransitionOk {P M Nonce : Type}
    (unseal0 : MultiviewAPI.UnsealQ) (qy : Query) (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option MultiviewAPI.Parameters))
    (codec : Codec.Bytes (View × M)) (st : State P)
    (id : NodeID) (evt : Event) (h1 : Invar' pcall0 codec st) (h2 :
      let spec := @AbstractView.spec P M Nonce
      let qyp := ProofBuilder.TreeOverNatQueryValid spec crypto codec pcall0
      qyp st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (msg : Runtime.Message) (sigs : List Signature)
      (hevt : evt = .message msg sigs)
    (view : View) (vmsg : M) (hdec : codec.dec msg = some (view, vmsg))
    (h6 : Dafny.IMap.Mem st.extra view)
    (h7 : PartialInvar pcall0 codec st) :
    let ast := ProofBuilder.semiInterpretStateExtra codec
      (interpretExtra pcall0) interpretNode st
    let anode := interpretNode codec st id st.nodes[id]!.get!
    let codecv := JoinProgram.codecAt codec view
    let spv :=
      proxy (pcall0 codecv) st (Dafny.IMap.get st.extra view h6) st.nodes
      st.nodes[id]!.get! view
    let apcall := interpretPrivateCall pcall0
    let asp := AbstractMultiview.proxy unseal0 (apcall codec) crypto ast anode

    let lhs :=
      AbstractView.CommitReceiveTransitionOk codec (pcall0 codecv) spv id evt
      (MultiviewImplementation.unsealImpl qy view unseal0)
    let rhs := AbstractMultiview.CommitReceiveTransitionOk codec (apcall codec)
        asp id evt unseal0
    (lhs → rhs) ∧
    (rhs ∧ (interpretNode codec st id st.nodes[id]!.get!).ccert.isNone =
        true → lhs) := by
  intro ast anode codecv spv apcall asp lhs rhs
  subst hevt
  have hn : ViewsInNodes st.nodes view := (h1.1 view).2.1
  have hm : Dafny.IMap.Mem st.nodes[id]!.get! view := hn id h3
  have hpriv := mvf8_interpretExtra_priv pcall0 codec st
  have hU :
      AbstractView.UnsealEquivalent (unsealAtView pcall0 codec view unseal0
      (interpretPrivate st))
        (MultiviewImplementation.unsealImpl qy view unseal0) := by
    have h :=
      mvf8_establish_unsealEquivalence_aux unseal0 qy pcall0 crypto cparams
      codec st id _ h1 h2 h3 msg sigs rfl view vmsg hdec
    simp
        only [AbstractMultiview.proxy_old, ProofBuilder.semiInterpretStateExtra,
        hpriv] at h
    exact h
  have hVP :=
    privateCall_viewProof_unsealEquivalence pcall0 qy crypto codec cparams st
    id msg sigs _ _ view h1 hU h6 h2
  have hCE : AbstractView.CheckViewProofEquivalent
      (checkViewProofForCommit pcall0 codec view unseal0 (interpretPrivate st))
      (ViewAPI.checkViewProof
          (MultiviewImplementation.unsealImpl qy view unseal0)) := by
    intro vp
    have hu := hU vp
    simp only [checkViewProofForCommit, ViewAPI.checkViewProof,
        RuntimeLibrary.futureOptionBool, hu]
    split_ifs with h0
    · subst h0
      simp only [MultiviewImplementation.unsealImpl, ite_true,
                 MultiviewImplementation.unsealImplZero]
      rcases unseal0 vp () with _ | _ | v <;> simp
    · rfl
  have hC := privateCall_commit_checkViewProofEquivalence pcall0 qy crypto codec
    cparams st id msg sigs
    _ _ view h1 hCE h6 h2
  obtain ⟨hOK, hH⟩ :=
    mvf8_commit_ok_iff pcall0 codec unseal0 st id msg sigs view vmsg
    hdec h3 h6 hm _ hU hVP hC
  simp only [lhs, rhs, AbstractView.CommitReceiveTransitionOk,
    AbstractMultiview.CommitReceiveTransitionOk, spv, asp, proxy,
      AbstractMultiview.proxy_old, apcall,
    interpretPrivateCall, privateCommit, ast,
      ProofBuilder.semiInterpretStateExtra, hpriv, hm,
    ite_true, summarize, hdec, Option.isSome_some, true_and]
  have hcvp :=
      mvf8_abs_checkViewProof pcall0 codec unseal0 (interpretPrivate st)
      anode id msg sigs
  constructor
  · rintro ⟨hs, hcm, hcs, hl5, -, hcv⟩
    have hcm' := of_decide_eq_true hcm
    have hok := hOK.2 ⟨hcm', hs, hcs, hl5, hcv⟩
    obtain ⟨f1, f2, f3⟩ :=
        mvf8_committable_facts pcall0 codec st view h1 h7 h6 hcm' hs
    rw [hH]
    simp only [hok, ite_true, Option.isSome_some]
    exact ⟨f1, f2, trivial, congrArg some (hl5.trans f3.symm), hcvp⟩
  · rintro ⟨⟨-, -, hhs, -, -⟩, hanode⟩
    have hok : PrivateCommitOk pcall0 codec unseal0 (interpretPrivate st)
        id msg sigs := by
      by_contra hn
      rw [hH] at hhs
      simp [hn] at hhs
    obtain ⟨hcm, hs, hcs, hl5, hcv⟩ := hOK.1 hok
    refine ⟨hs, decide_eq_true hcm, hcs, hl5, ?_, hcv⟩
    by_contra hc
    have hc' : (st.nodes[id]!.get! view).get!.ccert.isSome = true := by
      simpa [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] using hc
    have hvp := committed_node_has_viewProof pcall0 codec st id view h1 h7.1
        h3.1 h3.2 hm hc'
    have hb := mvf8_started_below_bound st.nodes h1.2.1 id h3 view hm hvp
    have h0 : Dafny.IMap.Mem st.nodes[id]!.get! 0 := (h1.1 0).2.1 id h3
    have := mvf8_interpret_ccert codec st id _ view h0 hm hc' hb
    rw [Option.isNone_iff_eq_none] at hanode
    rw [hanode] at this; cases this

theorem reachable_query {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (aparams : List (Option MultiviewAPI.Parameters)) (st : State P)
    (id : NodeID) (evt : Event) (qy : Query) (h1 : Invar' pcall0 codec st) (h2 :
      let spec := @AbstractView.spec P M Nonce
      let qyp := ProofBuilder.TreeOverNatQueryValid spec crypto codec pcall0
      qyp st id evt qy)
    (h3 : id < st.nodes.length)
    (h4 : st.nodes[id]!.isSome = true) :
    let apcall := interpretPrivateCall pcall0
    let spec := @AbstractView.spec P M Nonce
    let qyp := ProofBuilder.TreeOverNatQueryValid spec crypto codec pcall0

    ProofBuilder.TransparentSemiReducedConditionsQueryAt crypto codec
      (Invar pcall0) qyp
      (AbstractMultiview.QueryValid (apcall codec) crypto codec)
        (interpretExtra pcall0) interpretNode
      MultiviewImplementation.interface st id evt qy := by
  intro apcall spec qyp ⟨hinv, hq⟩ node hn u sp
  simp only [sp, AbstractMultiview.NowCommitOkAt,
    MultiviewImplementation.interface, MultiviewImplementation.nowCommitImpl]
  intro hcc
  have hnode : node = interpretNode codec st id st.nodes[id]!.get! := by
    obtain ⟨-, -, e⟩ := honestNode_iff_get!.1 hn
    rw [← e]
    simp only [ProofBuilder.semiInterpretStateExtra, mv_semi_nodes_bang]
    rcases hnd : st.nodes[id]! with _ | n
    · rw [hnd] at h4; cases h4
    · rfl
  obtain ⟨hx0, -, -⟩ := h1.1 0
  have hP : PartialInvar pcall0 codec st := hinv.2
  rcases evt with _ | t | ⟨msg, sigs⟩
  · simp [MultiviewImplementation.nowCommitHelper,
        AbstractMultiview.CommitReceiveTransitionOk]
  · simp [MultiviewImplementation.nowCommitHelper,
        AbstractMultiview.CommitReceiveTransitionOk]
  rcases hd : codec.dec msg with _ | ⟨view, vmsg⟩
  · simp [MultiviewImplementation.nowCommitHelper,
        AbstractMultiview.CommitReceiveTransitionOk, hd]
  have hnc :
      MultiviewImplementation.nowCommitHelper codec (.message msg sigs) qy u =
      (qy.fn view).nowCommit
        (MultiviewImplementation.unsealImpl qy view u) := by
    simp [MultiviewImplementation.nowCommitHelper, hd]
  rw [hnc]
  obtain ⟨hx, hn, hpv⟩ := h1.1 view
  have hm : Dafny.IMap.Mem st.nodes[id]!.get! view := hn id ⟨h3, h4⟩
  have hM := match_commitReceiveTransitionOk u qy pcall0 crypto
      (ProofBuilder.mapParams Function_.identity aparams) codec st id
    _ h1 hq ⟨h3, h4⟩ msg sigs rfl view vmsg hd hx hP
  simp only at hM
  rw [← hnode] at hM
  obtain ⟨hk, hqv⟩ := hq view
  have hbang := mv_nodesOverNat_bang st.nodes view hn id
  have hsome :
      (ProofBuilder.nodesOverNat st.nodes view)[id]!.isSome = true := by
    rw [hbang, Option.isSome_map]; exact h4
  have hok := (hqv.1 _ (honestNode_iff_get!.2
    ⟨by rw [mv_nodesOverNat_length]; exact h3, hsome, rfl⟩)).1
    (MultiviewImplementation.unsealImpl qy view u)
  have hev :
      JoinProgram.eventFor view codec.dec (Runtime.Event.message msg sigs) =
      .message msg sigs := by
    simp [JoinProgram.eventFor, hd]
  have hnd : (ProofBuilder.nodesOverNat st.nodes view)[id]!.get! =
      (st.nodes[id]!.get! view).get! := by
    rw [hbang]
    rcases hnd : st.nodes[id]! with _ | n
    · rw [hnd] at h4; cases h4
    · rfl
  have hpv' : (Dafny.IMap.get st.extra view hk).params.view = view := hpv
  have hpx :=
    mv_proxy_eq (pcall0 (JoinProgram.codecAt codec view)) crypto st view
    st.nodes[id]!.get! hk hm hn hpv'
  simp only [AbstractView.NowCommitOkAt, hev, hnd, ← hpx] at hok
  have hcodec :
      AbstractView.CommitReceiveTransitionOk (JoinProgram.codecAt codec view)
      (pcall0 (JoinProgram.codecAt codec view))
      (proxy (pcall0 (JoinProgram.codecAt codec view)) st
        (Dafny.IMap.get st.extra view hk) st.nodes
        st.nodes[id]!.get! view) id (.message msg sigs)
          (MultiviewImplementation.unsealImpl qy view u) =
      AbstractView.CommitReceiveTransitionOk codec
        (pcall0 (JoinProgram.codecAt codec view))
      (proxy (pcall0 (JoinProgram.codecAt codec view)) st
        (Dafny.IMap.get st.extra view hk) st.nodes
        st.nodes[id]!.get! view) id (.message msg sigs)
          (MultiviewImplementation.unsealImpl qy view u) := by
    apply mv_commit_receive_codec
    intro msg' sigs' e
    injection e with e1; subst e1
    simp [JoinProgram.codecAt, JoinProgram.decoderAt, hd]
  rw [hcodec] at hok
  obtain ⟨hiff, hval⟩ := hok
  have hEq : ((qy.fn view).nowCommit
      (MultiviewImplementation.unsealImpl qy view u)).isSome = true ↔
      AbstractMultiview.CommitReceiveTransitionOk codec (apcall codec)
        (AbstractMultiview.proxy u (apcall codec) crypto
          (ProofBuilder.semiInterpretStateExtra codec (interpretExtra pcall0)
              interpretNode st) node)
        id (.message msg sigs) u := by
    rw [hiff]
    exact ⟨hM.1, fun h => hM.2 ⟨h, hcc⟩⟩
  refine ⟨hEq, fun hs => ?_⟩
  have hl := hiff.1 hs
  obtain ⟨-, hsv, hcv, -⟩ := hl
  simp only [proxy] at hsv hcv
  obtain ⟨f1, f2, f3⟩ := mvf8_committable_facts pcall0 codec st view h1 hP hk
    (of_decide_eq_true hcv) hsv
  rw [hval hs]
  simp only [proxy, AbstractMultiview.proxy_old,
      ProofBuilder.semiInterpretStateExtra]
  rw [← f3]
  split_ifs with hc
  · exact ⟨f2 hc, rfl⟩
  · rfl

end MultiviewRestriction
