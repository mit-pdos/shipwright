import Lib4.LogMultiview.Defs
import Framework.Std.Lemmas
import Framework.Link.AbstractProof
import Framework.Link.ParamsProof
import Lib4.Pbft3.ParamsQuorum

open Runtime (NodeID)
open ProtocolDefinitions (View)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogMultiviewRestriction

theorem mapParams_identity {T : Type} (l : List (Option T)) :
    ProofBuilder.mapParams Function_.identity l = l := by
  apply List.ext_getElem
  · simp [ProofBuilder.mapParams]
  · intro i h1 h2
    simp only [ProofBuilder.mapParams, Dafny.Seq.getElem_gen]
    cases l[i] <;> rfl

theorem computeParams_get {MPP PP : Type} (params : List (Option MPP))
    (pgen : Nat → MPP → PP) (k i : Nat) (h : i < params.length) :
    (JoinNetwork.computeParams params pgen k)[i]! =
      (match params[i] with | some p => some (pgen k p) | none => none) := by
  rw [List.getElem!_eq_getElem _ _
      (by simpa [JoinNetwork.computeParams] using h)]
  simp only [JoinNetwork.computeParams, Dafny.Seq.getElem_gen, Fin.getElem_fin]
  rfl

theorem param_refinement {M1 M2 P Nonce : Type}
    (aparams : List (Option LogMultiviewAPI.Parameters))
    (h1 : (proof (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).aspec.ParamsOk
        aparams) :
    (proof (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).cspec.ParamsOk
      (ProofBuilder.mapParams
        (proof (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).prog.pp
        aparams) := by
  show ProofBuilder.TreeOverNatParamsOk
    (ProofBuilder.Params.Agree LogViewAPI.Parameters.toPublicParameters)
    LogMultiviewImplementation.pp
      (ProofBuilder.mapParams Function_.identity aparams)
  rw [mapParams_identity]
  intro k
  obtain ⟨pub, hpub⟩ := h1
  refine ⟨⟨pub.leader0, pub.duration0, k⟩, fun i q hq => ?_⟩
  rw [ProofBuilder.Params.computeParams_map, honestNode_map] at hq
  obtain ⟨a, ha, rfl⟩ := hq
  have h := hpub i a ha
  exact LogViewAPI.PublicParameters.ext
    (congrArg LogMultiviewAPI.PublicParameters.leader0 h)
    (congrArg LogMultiviewAPI.PublicParameters.duration0 h) rfl

theorem nextNodes_some {ES ET Node Ctx Nonce : Type}
    (nextNode : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → NodeID → Node → Node)
    (st : ProofBuilder.AbstractState ES Node)
    (tr : AbstractNetwork.Transition Ctx Nonce ET)
    (id : Nat) (n : Node) (h : st.nodes[id]! = some n) :
    (ProofBuilder.nextNodes nextNode st tr)[id]! =
      some (nextNode st tr id n) := by
  have hid : id < st.nodes.length := by
    by_contra hc
    rw [getElem!_neg st.nodes id hc] at h; cases h
  have h' : id < (ProofBuilder.nextNodes nextNode st tr).length := by
    rw [nextNodes_length]; exact hid
  rw [getElem!_pos (ProofBuilder.nextNodes nextNode st tr) id h']
  rw [getElem!_pos st.nodes id hid] at h
  simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
  simp only [h]

theorem treeOverNatVertexNode_mem_iff {PP M PC NN : Type}
    {S : ProofBuilder.Sig PP PC M} (vx : ProofBuilder.Vertex S NN)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (Nat × M)) (pcall : PC)
    (st : ProofBuilder.AbstractState (Nat → Option S.ExtraState)
        (Nat → Option S.Node))
    (tr : AbstractNetwork.Transition (JoinProgram.MapContext Nat S.Context) NN
        (Nat → S.ExtraTransition))
    (id : NodeID) (node : Nat → Option S.Node) (key : Nat) : Dafny.IMap.Mem
      (ProofBuilder.treeOverNatVertexNode vx crypto codec pcall st tr id
      node) key ↔ Dafny.IMap.Mem st.extra key ∧ Dafny.IMap.Mem node key := by
  simp only [Dafny.IMap.Mem, ProofBuilder.treeOverNatVertexNode]
  by_cases h : (st.extra key).isSome = true ∧
      (node key).isSome = true <;> simp [h]

theorem stepState_viewsInNodes {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) :
    ViewsInNodes (stepState pcall0 cparams crypto codec st tr qy) := by
  intro id view ⟨hid, hs⟩
  obtain ⟨_, _, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  rw [hlen] at hid
  have hs0 : st.nodes[id]!.isSome = true := by rw [← hsome id hid]; exact hs
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs0
  have hnv : Dafny.IMap.Mem n view := by
    have := h1.2.1 id view ⟨hid, hs0⟩; rwa [hn] at this
  obtain ⟨_, _, hn'⟩ := abstract_next_facts
    (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Tickp
    ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).extra'
        crypto codec pcall0)
    ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).node' crypto
        codec pcall0) st
    { base := ProofBuilder.restrictTransition LogMultiviewImplementation.context
        crypto codec
        (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).ctx0 qy
          tr.base, abs := tr.abs }
  rcases hn' with e | e
  · show Dafny.IMap.Mem
        (stepState pcall0 cparams crypto codec st tr qy).nodes[id]!.get! view
    unfold stepState; rw [e, hn]; exact hnv
  · show Dafny.IMap.Mem
        (stepState pcall0 cparams crypto codec st tr qy).nodes[id]!.get! view
    unfold stepState; rw [e, nextNodes_some   _ _ _ id n hn, Option.get!_some]
    exact (treeOverNatVertexNode_mem_iff _ _ _ _ _ _ _ _ _).2 ⟨h1.1 view, hnv⟩

theorem semiInterpretNodes_some {Message ExtraState1 Node1 Node2 : Type}
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2) (codec : Codec.Bytes Message)
    (st : ProofBuilder.AbstractState ExtraState1 Node1)
    (id : Nat) (n : Node1) (h : st.nodes[id]! = some n) :
    (ProofBuilder.semiInterpretNodes refn codec st)[id]! =
      some (refn codec st id n) := by
  have hid : id < st.nodes.length := by
    by_contra hc
    rw [getElem!_neg st.nodes id hc] at h; cases h
  have h' : id < (ProofBuilder.semiInterpretNodes refn codec st).length := by
    rw [ProofBuilder.semiInterpretNodes_spec]; exact hid
  rw [getElem!_pos (ProofBuilder.semiInterpretNodes refn codec st) id h']
  rw [getElem!_pos st.nodes id hid] at h
  simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen,
      Fin.getElem_fin]
  simp only [h]

theorem semiInterpretNodes_is_some {Message ExtraState1 Node1 Node2 : Type}
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2) (codec : Codec.Bytes Message)
    (st : ProofBuilder.AbstractState ExtraState1 Node1)
    (id : Nat) (hid : id < st.nodes.length) :
    (ProofBuilder.semiInterpretNodes refn codec st)[id]!.isSome =
      st.nodes[id]!.isSome := by
  have h' : id < (ProofBuilder.semiInterpretNodes refn codec st).length := by
    rw [ProofBuilder.semiInterpretNodes_spec]; exact hid
  rw [getElem!_pos (ProofBuilder.semiInterpretNodes refn codec st) id h',
    getElem!_pos st.nodes id hid]
  simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen,
      Fin.getElem_fin]
  split <;> simp_all

theorem init_view_at {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (aparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P)
    (h1 : ProofBuilder.TreeOverNatInit LogMultiviewImplementation.pp
        (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
        Nonce) pcall0 (ProofBuilder.mapParams Function_.identity aparams) st)
    (view : View) :
    ∃ h : Dafny.IMap.Mem st.extra view,
      (∀ i, i < st.nodes.length → st.nodes[i]!.isSome = true →
        Dafny.IMap.Mem st.nodes[i]!.get! view) ∧ AbstractLogView.Init pcall0
        ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra view h,
          ProofBuilder.nodesOverNat st.nodes view⟩ := by
  obtain ⟨h, hk, hi⟩ := h1 view
  rw [mapParams_identity] at hi
  refine ⟨h, fun i hi' hs => ?_, hi.2⟩
  have := hk i hi' (by rw [getElem!_pos st.nodes i hi'] at hs; exact hs)
  rw [getElem!_pos st.nodes i hi'] at hs ⊢
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  simp only [hn, Option.get!_some, Option.get_some] at this ⊢
  exact this

theorem init_viewsInNodes {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (aparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P)
    (h1 : ProofBuilder.TreeOverNatInit LogMultiviewImplementation.pp
        (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
        Nonce) pcall0 (ProofBuilder.mapParams Function_.identity aparams) st) :
    ViewsInNodes st := by
  intro id view ⟨hid, hs⟩
  obtain ⟨_, hk, _⟩ :=
      init_view_at (Nonce := Nonce) pcall0 aparams crypto codec st h1 view
  exact hk id hid hs

theorem initNode_at_view {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (aparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P)
    (h1 : ProofBuilder.TreeOverNatInit LogMultiviewImplementation.pp
        (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
        Nonce) pcall0 (ProofBuilder.mapParams Function_.identity aparams) st)
    (id : NodeID) (view : View)
    (hid : id < st.nodes.length) (hs : st.nodes[id]!.isSome = true) :
    Dafny.IMap.Mem st.nodes[id]!.get! view ∧
    (st.nodes[id]!.get! view).get! = AbstractLogView.initNode := by
  obtain ⟨_, hk, hI⟩ :=
      init_view_at (Nonce := Nonce) pcall0 aparams crypto codec st h1 view
  have hm := hk id hid hs
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  rw [hn, Option.get!_some] at hm ⊢
  have hb : (ProofBuilder.nodesOverNat st.nodes view)[id]! =
      some (Dafny.IMap.get n view hm) := by
    rw [nodesOverNat_bang, hn]; simp [hm]
  have := (AbstractLogView.initNodes_iff _).1 hI.2.1 id
    ⟨by simpa [ProofBuilder.nodesOverNat] using hid, by rw [hb]; rfl⟩
  simp only [hb, Option.get!_some] at this
  refine ⟨hm, ?_⟩
  rw [Dafny.IMap.get_eq n view hm, Option.get!_some]; exact this

theorem init_pin_at {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (aparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P)
    (h1 : ProofBuilder.TreeOverNatInit LogMultiviewImplementation.pp
        (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
        Nonce) pcall0 (ProofBuilder.mapParams Function_.identity aparams) st)
    (view : View) (h : Dafny.IMap.Mem st.extra view) :
    ProofBuilder.Params.PublicAt LogViewAPI.Parameters.toPublicParameters
      (Dafny.IMap.get st.extra view h).params.toPublicParameters
      (JoinNetwork.computeParams aparams
          LogMultiviewImplementation.pp view) := by
  obtain ⟨h', -, hi⟩ := h1 view
  rw [mapParams_identity] at hi
  exact hi.1

theorem seqHonest_over_nat {P : Type} (st : State P) (h1 : ViewsInNodes st)
    (view : View) :
    AbstractLogView.seqHonest (ProofBuilder.nodesOverNat st.nodes view) =
      AbstractLogView.seqHonest st.nodes := by
  apply List.ext_getElem
  · simp [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes,
        ProofBuilder.nodesOverNat]
  · intro i h1' h2
    have hi : i < st.nodes.length := by
      simpa [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes] using h2
    simp only [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes, List.getElem_map]
    have := (nodesOverNat_honest st h1 view i).2 hi
    rw [getElem!_pos _ i (by simpa [ProofBuilder.nodesOverNat] using hi),
      getElem!_pos st.nodes i hi] at this
    exact this

theorem init_honest_witness {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (aparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P)
    (h1 : ProofBuilder.TreeOverNatInit LogMultiviewImplementation.pp
        (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
        Nonce) pcall0 (ProofBuilder.mapParams Function_.identity aparams) st) :
    ∃ wid, wid < st.nodes.length ∧ st.nodes[wid]!.isSome = true := by
  obtain ⟨_, _, hI⟩ :=
      init_view_at (Nonce := Nonce) pcall0 aparams crypto codec st h1 0
  have hq := hI.2.2.1
  simp only at hq
  rw [seqHonest_over_nat st
      (init_viewsInNodes (Nonce := Nonce) pcall0 aparams crypto codec st h1) 0]
      at hq
  obtain ⟨wid, hw, hv⟩ := (Partition.count1 _).1 hq
  have hw' : wid < st.nodes.length := by
    simpa [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes] using hw
  refine ⟨wid, hw', ?_⟩
  simp only [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes, List.getElem_map]
      at hv
  rw [getElem!_pos st.nodes wid hw']; exact hv

theorem init_params_shared {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (aparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P)
    (hpat : EnumeratedNetwork.honestNodes st.nodes = EnumeratedNetwork.honestNodes aparams)
    (h1 : ProofBuilder.TreeOverNatInit LogMultiviewImplementation.pp
        (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
        Nonce) pcall0 (ProofBuilder.mapParams Function_.identity aparams) st)
    (view : View) (h : Dafny.IMap.Mem st.extra view)
    (h0 : Dafny.IMap.Mem st.extra 0) :
    (Dafny.IMap.get st.extra view h).params.view = view ∧
    (Dafny.IMap.get st.extra view h).params.leader0 =
      (Dafny.IMap.get st.extra 0 h0).params.leader0 ∧
    (Dafny.IMap.get st.extra view h).params.duration0 =
      (Dafny.IMap.get st.extra 0 h0).params.duration0 := by
  obtain ⟨wid, hw, hws⟩ :=
      init_honest_witness (Nonce := Nonce) pcall0 aparams crypto codec st h1
  obtain ⟨a, ha⟩ :=
    (ProofBuilder.Params.honestNode_iff_of_honestNodes_eq hpat wid).1
    ⟨st.nodes[wid]!.get!, honestNode_iff_get!.2 ⟨hw, hws, rfl⟩⟩
  have e1 :=
    init_pin_at (Nonce := Nonce) pcall0 aparams crypto codec st h1 view h wid _
    (by rw [ProofBuilder.Params.computeParams_map, honestNode_map];
         exact ⟨a, ha, rfl⟩)
  have e0 :=
    init_pin_at (Nonce := Nonce) pcall0 aparams crypto codec st h1 0 h0 wid _
    (by rw [ProofBuilder.Params.computeParams_map, honestNode_map];
         exact ⟨a, ha, rfl⟩)
  have l1 : (Dafny.IMap.get st.extra view h).params.leader0 = a.leader0 :=
    (congrArg LogViewAPI.PublicParameters.leader0 e1).symm
  have l0 : (Dafny.IMap.get st.extra 0 h0).params.leader0 = a.leader0 :=
    (congrArg LogViewAPI.PublicParameters.leader0 e0).symm
  have d1 : (Dafny.IMap.get st.extra view h).params.duration0 = a.duration0 :=
    (congrArg LogViewAPI.PublicParameters.duration0 e1).symm
  have d0 : (Dafny.IMap.get st.extra 0 h0).params.duration0 = a.duration0 :=
    (congrArg LogViewAPI.PublicParameters.duration0 e0).symm
  exact ⟨(congrArg LogViewAPI.PublicParameters.view e1).symm, l1.trans l0.symm,
      d1.trans d0.symm⟩

theorem init_ok {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (aparams : List (Option LogMultiviewAPI.Parameters)) (st : State P)
    (hpat : EnumeratedNetwork.honestNodes st.nodes = EnumeratedNetwork.honestNodes aparams)
    (h1 : ProofBuilder.TreeOverNatInit LogMultiviewImplementation.pp
        (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
        Nonce) pcall0 (ProofBuilder.mapParams Function_.identity aparams) st) :
      InvarAt st ∧
    HonestSendsNonNull st ∧
    ViewCertsConsistent pcall0 codec st ∧
    AllProofsCertified pcall0 codec st ∧
    AbstractLogView.InitCheckMonotonic pcall0 ∧
    TimingInvar st ∧
    ChangeInvar st ∧
    CertInvar pcall0 codec st ∧
    DormantInvar st ∧
    AllCertsPinned st ∧ AllCertsLinked st ∧ DormantViewsPristine st ∧
    ProofBuilder.PublicInit (S := AbstractLogMultiview.sig
        (Codec.Bytes (Message M1 M2) → AbstractLogMultiview.PrivateCall
          (Private P)) (Private P) (Message M1 M2)) aparams
      AbstractLogMultiview.Init
      (ProofBuilder.semiInterpretStateExtra codec (interpretExtra pcall0)
          interpretNode st) := by
  have hS : ViewsInState st := fun view =>
      (init_view_at (Nonce := Nonce) pcall0 aparams crypto codec st h1 view).1
  have hVN : ViewsInNodes st :=
      init_viewsInNodes (Nonce := Nonce) pcall0 aparams crypto codec st h1
  have hX : ∀ view (h : Dafny.IMap.Mem st.extra view),
      AbstractLogView.Init pcall0
        ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra view h,
          ProofBuilder.nodesOverNat st.nodes view⟩ := by
    intro view h
    obtain ⟨_, _, hI⟩ :=
        init_view_at (Nonce := Nonce) pcall0 aparams crypto codec st h1 view
    exact hI
  have hN : ∀ (id : NodeID) (view : View),
      id < st.nodes.length → st.nodes[id]!.isSome = true →
      (st.nodes[id]!.get! view).get! = AbstractLogView.initNode :=
    fun id view hid hs =>
      (initNode_at_view (Nonce := Nonce) pcall0 aparams crypto codec st h1
        id view hid hs).2
  have hsend : ∀ view (h : Dafny.IMap.Mem st.extra view),
      (Dafny.IMap.get st.extra view h).send = none := by
    intro view h
    have := (hX view h).2.2.2.1
    simpa using this
  have hAPC : AllProofsCertified pcall0 codec st := by
    refine ⟨?_, ?_, ?_⟩
    · intro id view ⟨hid, hs, _, hv, _⟩
      rw [hN id view hid hs] at hv; simp [AbstractLogView.initNode] at hv
    · intro view h ⟨hs, _⟩
      rw [hsend view h] at hs; simp at hs
    · intro view p h hp
      have := (hX view h).2.2.2.2.2.2.1
      simp only at this
      rw [this] at hp; exact absurd hp (Set.notMem_empty _)
  refine ⟨⟨hS, hVN, fun view h =>
      (init_params_shared (Nonce := Nonce) pcall0 aparams crypto codec
      st hpat h1 view h (hS 0)).1, fun h0 view h =>
        (init_params_shared (Nonce := Nonce) pcall0 aparams crypto codec
          st hpat h1 view h
      h0).2⟩, ?_, ?_, ?_, (hX 0 (hS 0)).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro view h hs; rw [hsend view h] at hs; simp at hs
  · intro view h pc hpc
    have := (hX view h).2.2.2.2.2.1
    simp only at this
    rw [this] at hpc; exact absurd hpc (Set.notMem_empty _)
  · exact hAPC
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro id view ⟨hid, hs, _⟩
      rw [hN id view hid hs]; simp [AbstractLogView.initNode]
    · intro id view ⟨hid, hs, _, hv⟩
      rw [hN id view hid hs] at hv; simp [AbstractLogView.initNode] at hv
    · intro id view ⟨hid, hs, _, hv⟩
      rw [hN id view hid hs] at hv; simp [AbstractLogView.initNode] at hv
    · intro id view h ⟨hid, hs, _, hv⟩
      rw [hN id view hid hs] at hv; simp [AbstractLogView.initNode] at hv
    · intro view h hv
      have := (hX view h).2.2.2.2.2.2.2.2.2.2.1
      simp only at this
      rw [Option.isNone_iff_eq_none] at this
      rw [this] at hv; simp at hv
  · refine ⟨?_, ?_⟩
    · intro id w ⟨hid, hs, _, _, hv⟩
      rw [hN id w hid hs] at hv; simp [AbstractLogView.initNode] at hv
    · intro id w ⟨hid, hs, _, hv⟩
      rw [hN id (w + 1) hid hs] at hv; simp [AbstractLogView.initNode] at hv
  · refine ⟨?_, ?_, ?_⟩
    · intro id view h ⟨hid, hs, _, hv⟩
      rw [hN id view hid hs] at hv; simp [AbstractLogView.initNode] at hv
    · intro id view ⟨hid, hs, _, hv⟩
      rw [hN id view hid hs] at hv; simp [AbstractLogView.initNode] at hv
    · intro id view ⟨hid, hs, _, hv⟩
      rw [hN id view hid hs] at hv; simp [AbstractLogView.initNode] at hv
  · refine ⟨0, fun view _ id ⟨hid, hs, _⟩ => ?_⟩
    rw [hN id view hid hs]; simp [AbstractLogView.initNode]
  · intro id view h ⟨hid, hs, _, hv⟩
    rw [hN id view hid hs] at hv; simp [AbstractLogView.initNode] at hv
  · intro id view ⟨hid, hs, _, hv, _⟩
    rw [hN id view hid hs] at hv; simp [AbstractLogView.initNode] at hv
  · intro view h _
    have hc := (hX view h).2.2.2.2.2.2.2.2.1
    have hv := (hX view h).2.2.2.2.2.2.2.2.2.1
    simp only at hc hv
    refine ⟨hv, fun _ => ⟨hc, ?_⟩⟩
    rw [hsend view h]; rfl
  ·
    have hIN : ∀ (id : NodeID), id < st.nodes.length →
        st.nodes[id]!.isSome = true →
        interpretNodeAt st.nodes[id]!.get! = AbstractLogMultiview.initNode := by
      intro id hid hs
      have hm0 :=
          (initNode_at_view (Nonce := Nonce) pcall0 aparams crypto codec st
          h1 id 0 hid hs).1
      have hnc : ¬ NodeCommitted st.nodes[id]!.get! := by
        rintro ⟨v, _, hv, _⟩
        rw [hN id v hid hs] at hv; simp [AbstractLogView.initNode] at hv
      simp only [interpretNodeAt, hnc, ↓reduceIte, hm0,
          hN id 0 hid hs, true_and]
      simp [AbstractLogView.initNode, AbstractLogMultiview.initNode]
    have hR : ∀ r, ¬ HeldRequestAt (M1 := M1) (M2 := M2) st r := by
      rintro r (⟨id, view, _, hid, hs, _, hv, _⟩
          | ⟨view, _, h, hs, _⟩ | ⟨view, p, _, h, hp, _⟩ |
        ⟨h, hp⟩ | ⟨id, hid, hs, _, hv, _⟩)
      · rw [hN id view hid hs] at hv; simp [AbstractLogView.initNode] at hv
      · rw [hsend view h] at hs; simp at hs
      · have := (hX view h).2.2.2.2.2.2.1
        simp only at this
        rw [this] at hp; exact Set.notMem_empty _ hp
      · have := (hX 0 h).2.2.2.2.2.2.1
        simp only at this
        rw [this] at hp; exact Set.notMem_empty _ hp
      · rw [hN id 0 hid hs] at hv; simp [AbstractLogView.initNode] at hv
    have hPf : ∀ q, ¬ HeldProofAt st q := by
      rintro q (⟨id, hid, hs, _, hv, _⟩ | ⟨id, view, _, hid, hs, _, hv, _⟩)
      · rw [hN id 0 hid hs] at hv; simp [AbstractLogView.initNode] at hv
      · rw [hN id view hid hs] at hv; simp [AbstractLogView.initNode] at hv
    refine ⟨?_, ?_, ?_⟩
    ·
      intro i p hp
      have h0 := init_pin_at (Nonce := Nonce) pcall0 aparams crypto codec st
        h1 0 (hS 0) i _
        (by rw [ProofBuilder.Params.computeParams_map, honestNode_map];
             exact ⟨p, hp, rfl⟩)
      show LogMultiviewAPI.Parameters.toPublicParameters p =
        (ProofBuilder.semiInterpretStateExtra codec (interpretExtra pcall0)
            interpretNode st).extra.params
      simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra,
          hS 0, dite_true]
      exact LogMultiviewAPI.PublicParameters.ext
        (congrArg LogViewAPI.PublicParameters.leader0 h0)
        (congrArg LogViewAPI.PublicParameters.duration0 h0)
    · rw [AbstractLogMultiview.initNodes_iff]
      intro id ⟨hid, hs⟩
      simp only [ProofBuilder.semiInterpretStateExtra] at hid hs ⊢
      rw [ProofBuilder.semiInterpretNodes_spec] at hid
      have hs0 : st.nodes[id]!.isSome = true := by
        rw [← semiInterpretNodes_is_some interpretNode codec st id hid]; exact
            hs
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs0
      rw [semiInterpretNodes_some _ _ _ id n hn, Option.get!_some]
      have := hIN id hid hs0
      rw [hn, Option.get!_some] at this
      exact this
    · simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra]
      refine ⟨?_, ?_⟩
      · ext r; simp only [interpretReqs, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false]
        exact hR r
      · ext q; simp only [interpretProofs, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false]
        exact hPf q

theorem tickOk_at {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (aparams : List (Option LogMultiviewAPI.Parameters)) (st : State P)
    (h1 : InvarAt st)
    (h2 : ProofBuilder.TreeOverNatQueryTickOk
        (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
        Nonce) st) : AbstractLogMultiview.TickOk
      (ProofBuilder.semiInterpretStateExtra codec (interpretExtra pcall0)
          interpretNode st) := by
  intro hstab id
  rw [AbstractLogMultiview.nodeTickOk_iff]
  rintro ⟨hid, hs⟩
  simp only [ProofBuilder.semiInterpretStateExtra] at hstab hid hs ⊢
  rw [ProofBuilder.semiInterpretNodes_spec] at hid
  have hs0 : st.nodes[id]!.isSome = true := by
    rw [← semiInterpretNodes_is_some interpretNode codec st id hid]; exact hs
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs0
  have hn0 : Dafny.IMap.Mem n 0 := by
    have := h1.2.1 id 0 ⟨hid, hs0⟩; rwa [hn] at this
  rw [semiInterpretNodes_some _ _ _ id n hn, Option.get!_some]
  have ht := (h2 0 (h1.1 0)).2.2 hstab id
  have hk : (ProofBuilder.nodesOverNat st.nodes 0)[id]! =
      some (Dafny.IMap.get n 0 hn0) := by rw [nodesOverNat_bang, hn]; simp [hn0]
  have hlen : id < (ProofBuilder.nodesOverNat st.nodes 0).length := by
    simpa [ProofBuilder.nodesOverNat] using hid
  have ht' :=
      ((AbstractLogView.nodeTickOk_iff _ _).1 ht ⟨hlen, by rw [hk]; rfl⟩).1
  simp only [hk, Option.get!_some] at ht'
  simp only [interpretNode, interpretNodeAt, hn0, ↓reduceIte]
  have : (n 0).get! = Dafny.IMap.get n 0 hn0 := by
    rw [Dafny.IMap.get_eq n 0 hn0]; rfl
  rw [this]; exact ht'

theorem stepState_facts {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    InvarAt st' ∧
    (st.stable = true → st'.stable = true) ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ id : NodeID, id < st.nodes.length → st'.nodes[id]!.isSome =
        st.nodes[id]!.isSome) ∧
    (interpretExtra pcall0 codec st').params =
      (interpretExtra pcall0 codec st).params ∧
    (∀ view : View,
      ∃ (h : Dafny.IMap.Mem st.extra view) (h' : Dafny.IMap.Mem st'.extra view),
        (Dafny.IMap.get st'.extra view h').params =
          (Dafny.IMap.get st.extra view h).params) ∧
    st'.delay = st.delay := by
  intro st'
  obtain ⟨hstab, hdel, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  have hmem : ∀ view, Dafny.IMap.Mem st'.extra view := fun view =>
      (stepState_extra_mem pcall0 cparams crypto codec st tr qy view).2
      (h1.1 view)
  have hpar : ∀ view (h : Dafny.IMap.Mem st.extra view)
      (h' : Dafny.IMap.Mem st'.extra view),
      (Dafny.IMap.get st'.extra view h').params =
        (Dafny.IMap.get st.extra view h).params :=
    fun view h h' =>
      (view_step_frozen pcall0 cparams crypto codec st tr qy view h h').1
  refine
    ⟨⟨hmem, stepState_viewsInNodes pcall0 cparams crypto codec st tr qy h1, ?_,
    ?_⟩, hstab, hlen, hsome, ?_, fun view =>
      ⟨h1.1 view, hmem view, hpar _ _ _⟩, hdel⟩
  · intro view h'
    rw [hpar view (h1.1 view) h']; exact h1.2.2.1 view (h1.1 view)
  · intro h0' view h'
    rw [hpar view (h1.1 view) h', hpar 0 (h1.1 0) h0']
    exact h1.2.2.2 (h1.1 0) view (h1.1 view)
  · simp only [interpretExtra, hmem 0, h1.1 0, dite_true,
        hpar 0 (h1.1 0) (hmem 0)]

end LogMultiviewRestriction
