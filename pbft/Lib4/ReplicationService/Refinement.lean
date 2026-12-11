import Lib4.ReplicationService.Levels
import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.RSMZChild
import Framework.HonestNodeProof
import Framework.Link.ParamsProof
import Framework.Link.AbstractProof

open Runtime (NodeID Event)
open ProtocolDefinitions (SeqNum ViewValue Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open ZeroExtensionRanks (toFull)

namespace ReplicationServiceRestriction

noncomputable def aState {LM P1 P3 P5 : Type} (A : ReplicationServiceAPI.App)
    (codec : Codec.Bytes (MessageL LM)) (st : State P1 P3 P5 A.Machine A.Result) :
    AbstractReplicationService.State (Private P1 P3 P5 A.Machine A.Result)
      A.toServiceType :=
  ProofBuilder.semiInterpretStateExtra codec (interpretExtra A)
    (interpretNode A.opcodec) st

def RepNodeOk {T : ReplicationServiceAPI.ServiceType}
    (opcodec : Codec.Bytes T.Operation) (id : NodeID)
    (node : Node T.Machine T.Result)
    (anode : AbstractReplicationService.Node T) : Prop :=
  let pays := node.first.issued
  ∃ h : (decodeAll opcodec pays).isSome = true,
    anode.issued = (decodeAll opcodec pays).get h ∧
    anode.issued.length = pays.length ∧
    (∀ k : Nat, k < pays.length → (opcodec.dec pays[k]!).isSome = true) ∧
    (∀ k : Nat, ∀ hk : k < pays.length ∧ k < anode.issued.length,
      ∀ hd : (opcodec.dec pays[k]!).isSome = true,
        anode.issued[k]'hk.2 = (opcodec.dec pays[k]!).get hd) ∧
    anode.notified = node.first.notified

theorem option_get_d {α : Type} (o : Option α) (d : α) (h : o.isSome = true) :
    o.getD d = o.get h := by
  cases o
  · cases h
  · rfl

theorem interpretIssued {LM P1 P3 P5 : Type} {T : ReplicationServiceAPI.ServiceType}
    (opcodec : Codec.Bytes T.Operation)
    (codec : Codec.Bytes (MessageL LM)) (st : State P1 P3 P5 T.Machine T.Result)
    (i : NodeID) (n : Node T.Machine T.Result)
    (h : (decodeAll opcodec n.first.issued).isSome = true) :
    (interpretNodeAt opcodec codec st i n).issued =
      (decodeAll opcodec n.first.issued).get h := by
  rw [← option_get_d _ [] h]
  simp only [interpretNodeAt]
  cases decodeAll opcodec n.first.issued <;> rfl

theorem semi_nodes_getElem! {Message ExtraState1 Node1 Node2 : Type}
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2) (codec : Codec.Bytes Message)
    (st : ProofBuilder.AbstractState ExtraState1 Node1)
    (i : Nat) : (ProofBuilder.semiInterpretNodes refn codec st)[i]! =
      (st.nodes[i]!).map (refn codec st i) := by
  by_cases h : i < st.nodes.length
  · rw [getElem!_pos _ i (by simp [ProofBuilder.semiInterpretNodes]; exact h),
      getElem!_pos st.nodes i h]
    simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [getElem!_neg _ i (by simp [ProofBuilder.semiInterpretNodes]; omega),
      getElem!_neg st.nodes i h]
    rfl

theorem aState_nodes {LM P1 P3 P5 : Type} (A : ReplicationServiceAPI.App)
    (codec : Codec.Bytes (MessageL LM)) (st : State P1 P3 P5 A.Machine A.Result) :
    (aState A codec st).nodes.length = st.nodes.length ∧
    ∀ i : Nat, (aState A codec st).nodes[i]! =
      (st.nodes[i]!).map (interpretNodeAt A.opcodec codec st i) := by
  refine ⟨by simp [aState, ProofBuilder.semiInterpretStateExtra,
    ProofBuilder.semiInterpretNodes], fun i => ?_⟩
  simp only [aState, ProofBuilder.semiInterpretStateExtra]
  rw [semi_nodes_getElem!]
  rfl

theorem rep_nodes {LM P1 P3 P5 : Type} (A : ReplicationServiceAPI.App)
    (codec : Codec.Bytes (MessageL LM)) (st : State P1 P3 P5 A.Machine A.Result)
    (h : NodesOk A st) :
    let ast := aState A codec st
    ast.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → ast.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (∀ i : Nat, ∀ hi : i < st.nodes.length ∧ st.nodes[i]!.isSome = true,
      ∀ hi' : ast.nodes[i]!.isSome = true,
        RepNodeOk A.opcodec i (st.nodes[i]!.get hi.2)
          (ast.nodes[i]!.get hi')) := by
  intro ast
  obtain ⟨hl, hg⟩ := aState_nodes A codec st
  refine ⟨hl, fun i _ => by simp only [ast, hg, Option.isSome_map], ?_⟩
  intro i hi hi'
  have e : ast.nodes[i]!.get hi' = interpretNodeAt A.opcodec codec st i
      (st.nodes[i]!.get hi.2) := by simp only [ast, hg, Option.get_map]
  rw [e]
  have hdec := h.1 i hi
  obtain ⟨d1, d2, d3⟩ := decodeAll_ok A.opcodec _ hdec
  refine ⟨d1, ?_, ?_, hdec, ?_, rfl⟩
  · exact interpretIssued A.opcodec codec st i _ d1
  · rw [interpretIssued A.opcodec codec st i _ d1, d2 d1]
  · intro k hk hd
    have h1 :
        (interpretNodeAt A.opcodec codec st i (st.nodes[i]!.get hi.2)).issued =
        (decodeAll A.opcodec (st.nodes[i]!.get hi.2).first.issued).get d1 :=
      interpretIssued A.opcodec codec st i _ d1
    rw [List.getElem_of_eq h1, d3 d1 k (by rw [← d2 d1, ← h1]; exact hk.2)
      (by rw [← h1]; exact hk.2)]
    exact option_get_congr
        (by rw [getElem!_pos _ k (by rw [← d2 d1, ← h1]; exact hk.2)]) _ _

theorem honest_cvs_from_authentic {LM P1 P3 P5 : Type}
    (A : ReplicationServiceAPI.App)
    (codec : Codec.Bytes (MessageL LM)) (st : State P1 P3 P5 A.Machine A.Result)
    (cvs : List ClientValueCodec.ClientValue) (h1 : NodesOk A st)
    (h2 : ∀ cv ∈ cvs, AuthenticCV st cv) :
    ∀ cv ∈ cvs, ∀ hd : (A.opcodec.dec cv.pay).isSome = true,
      ∀ hs : (aState A codec st).nodes[cv.src]!.isSome = true,
        ∃ hc : cv.cnt < ((aState A codec st).nodes[cv.src]!.get hs).issued.length,
          ((aState A codec st).nodes[cv.src]!.get hs).issued[cv.cnt] =
            (A.opcodec.dec cv.pay).get hd := by
  obtain ⟨hl, hsome, hrep⟩ := rep_nodes A codec st h1
  intro cv hcv hd hs
  have hsrc : cv.src < st.nodes.length := by
    rw [← hl]
    by_contra hc
    rw [getElem!_neg (aState A codec st).nodes cv.src hc] at hs
    exact absurd hs (by simp; rfl)
  have hss : st.nodes[cv.src]!.isSome = true := by rw [← hsome _ hsrc]; exact hs
  obtain ⟨hc, hp, -⟩ := h2 cv hcv ⟨hsrc, hss⟩
  obtain ⟨-, -, hlen, hdec, hpt, -⟩ := hrep _ ⟨hsrc, hss⟩ hs
  refine ⟨by rw [hlen]; exact hc, ?_⟩
  rw [hpt _ ⟨hc, by rw [hlen]; exact hc⟩ (hdec _ hc)]
  exact option_get_congr (by rw [hp]) _ _

noncomputable def aVx {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App) :
    AbstractReplicationService.Vertex (Codec.Bytes (MessageL LM) →
        AbstractReplicationService.PrivateCall
          (Private P1 P3 P5 A.Machine A.Result))
      RSMImplementation.PrivateParameters
      (Private P1 P3 P5 A.Machine A.Result) A.toServiceType (MessageL LM) Nonce :=
  AbstractReplicationService.spec A.toService

theorem param_refinement {Machine : Type}
    (aparams : List (Option (RSMImplementation.ImplParameters Machine)))
    (h : ProofBuilder.Params.Agree
        ReplicationServiceAPI.Parameters.toPublicParameters aparams)
    (hI : RSMImplementation.rsImplParamsOk aparams) (dir : Runtime.Directory)
    (hD : ProofBuilder.Params.DirectoryAt ReplicationServiceAPI.Parameters.dir
      dir aparams) :
    ChildParamsOk (ProofBuilder.mapParams RSMImplementation.pp aparams) := by
  obtain ⟨i0, p0, hp0, hinit⟩ := ProofBuilder.Params.exists_paramInit
    hI.2.2.1 h hI.2.2.2
  simp only [ChildParamsOk, ProofBuilder.TreeFrom2ParamsOk,
    ProofBuilder.Params.computeParams0_map, ProofBuilder.Params.computeParams1_map,
    ProofBuilder.Params.mapParams_map, List.map_map, Option.map_comp_map]
  refine ⟨⟨(RSMImplementation.pp p0).1.toPublicParameters, fun k p hk => ?_⟩,
    ⟨ZeroExtensionSpec.toPublic (fun _ => ()) (RSMImplementation.pp p0).2,
      fun k p hk => ?_⟩⟩
  · obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hk
    obtain ⟨-, hpriv⟩ := hinit k a ha
    have hd := Runtime.Directory.Indexed.ext_dir
      ((hD k a ha).trans (hD i0 p0 hp0).symm)
    show (RSMImplementation.pp a).1.toPublicParameters = _
    simp only [RSMImplementation.pp, RSMImplementation.replicaIds,
      ReplicationServiceAPI.Parameters.size]
    rw [show a.priv = p0.priv from hpriv, hd]
  · obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hk
    obtain ⟨-, hpriv⟩ := hinit k a ha
    show ZeroExtensionSpec.toPublic _ (RSMImplementation.pp a).2 = _
    simp only [ZeroExtensionSpec.toPublic, RSMReplicas.pp_members]
    rw [show a.priv = p0.priv from hpriv]

theorem query_eq_of_eqv {Result : Type} {qy qy' : Query Result}
    (h : qy.first = qy'.first ∧
      ZeroExtensionSpec.optEqv (fun a b : ReplicaAPI.Query => a = b)
        qy.second qy'.second) :
    qy = qy' := by
  obtain ⟨a, b⟩ := qy
  obtain ⟨a', b'⟩ := qy'
  obtain ⟨h0, h1⟩ := h
  simp only at h0 h1
  subst h0
  cases b <;> cases b' <;> simp only [ZeroExtensionSpec.optEqv] at h1
  · rfl
  · subst h1
    rfl

theorem context_compatible {LM Operation Result : Type}
    (opcodec : Codec.Bytes Operation) (codec : Codec.Bytes (MessageL LM))
    (evt : Event) (ctx : ReplicationServiceAPI.Context Operation)
    (qy : Query Result) (qy' : Query Result) (hq : qy = qy') :
    let c := RSMImplementation.contextHelper opcodec codec evt qy ctx
    let c' := RSMImplementation.contextHelper opcodec codec evt qy' ctx
    c.first = c'.first ∧ c.second = c'.second := by
  subst hq
  exact ⟨rfl, rfl⟩

theorem context_preserved {LM Operation Result : Type}
    (opcodec : Codec.Bytes Operation) (codec : Codec.Bytes (MessageL LM))
    (evt : Event) (qy : Query Result)
    (ctx : ReplicationServiceAPI.Context Operation)
    (ctx' : ReplicationServiceAPI.Context Operation) (h : ctx = ctx') :
    let c := RSMImplementation.contextHelper opcodec codec evt qy ctx
    let c' := RSMImplementation.contextHelper opcodec codec evt qy ctx'
    c.first = c'.first ∧ c.second = c'.second := by
  subst h
  exact ⟨rfl, rfl⟩

theorem interface_preserved {LM Operation Result : Type}
    (rcodec : Codec.Bytes Result)
    (codec : Codec.Bytes (MessageL LM)) (evt : Event) (qy : Query Result)
    (qy' : Query Result) (hq : qy = qy') :
    RSMImplementation.interface (Operation := Operation) rcodec codec evt qy =
      RSMImplementation.interface (Operation := Operation) rcodec codec evt qy' := by
  subst hq
  rfl

theorem side_conditions {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM))
    (aparams : List (Option (RSMImplementation.ImplParameters A.Machine))) :
    let vx := cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A
    let avx := aVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A
    Equivalence_.Relation avx.Eqvqy ∧
    ProofBuilder.QueryContextCompatible codec
      (RSMImplementation.context A.opcodec) vx.Eqvqy vx.Eqvctx ∧
    ProofBuilder.QueryEquivalencePreserved codec vx.Eqvqy avx.Eqvqy
      (RSMImplementation.interface A.rcodec) ∧
    ProofBuilder.ContextEquivalencePreserved codec
      (RSMImplementation.context A.opcodec) vx.Eqvqy vx.Eqvctx avx.Eqvctx ∧
    ProofBuilder.QueryValidCompatible avx.Eqvqy
      (avx.Qyp crypto codec (interpretPrivateCall A pcall0)) := by
  refine ⟨ProofBuilder.relation_eq, ?_, ?_, ?_,
      ProofBuilder.queryValidCompatible_eq _⟩
  · intro evt ctx qy qy' h
    exact context_compatible (Result := A.Result) A.opcodec codec evt ctx qy qy'
      (query_eq_of_eqv (Result := A.Result) h)
  · intro evt qy qy' h
    exact interface_preserved A.rcodec codec evt qy qy'
      (query_eq_of_eqv (Result := A.Result) h)
  · intro evt qy ctx ctx' h
    exact context_preserved (Result := A.Result) A.opcodec codec evt qy ctx ctx' h.2

theorem publicAt_of_paramsFit {LM P1 P3 P5 : Type} (A : ReplicationServiceAPI.App)
    (codec : Codec.Bytes (MessageL LM))
    (aparams : List (Option (RSMImplementation.ImplParameters A.Machine)))
    (st : State P1 P3 P5 A.Machine A.Result)
    (hpat : ProofBuilder.honestNodes st.nodes =
        ProofBuilder.honestNodes aparams) (h : ParamsFit aparams st) :
    ProofBuilder.Params.PublicAt
      ReplicationServiceAPI.Parameters.toPublicParameters
      (ProofBuilder.semiInterpretStateExtra codec (interpretExtra A)
        (interpretNode A.opcodec) st).extra.params aparams := by
  intro i p hp
  obtain ⟨n, hn'⟩ :=
      (ProofBuilder.Params.honestNode_iff_of_honestNodes_eq hpat i).2 ⟨p, hp⟩
  obtain ⟨p', hp', e⟩ := h i n hn'
  obtain rfl := hp.unique hp'
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, e2, -, -⟩ := e
  have a5 := congrArg (·.init) e2
  simp only [RSMImplementation.stackAt] at a5
  simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra,
    interpretExtraAt, interpretParams]
  rw [← a5]

theorem serviceConfigured_of_fit {LM P1 P3 P5 : Type}
    (A : ReplicationServiceAPI.App) (codec : Codec.Bytes (MessageL LM))
    (aparams : List (Option (RSMImplementation.ImplParameters A.Machine)))
    (st : State P1 P3 P5 A.Machine A.Result) (src : Nat)
    (hs : src < st.nodes.length ∧ st.nodes[src]!.isSome = true)
    (hfit : ParamsFit aparams st)
    (hcfg : RSMImplementation.rsConfigured aparams) :
    st.extra.second.a.first.params.capacity > 0 ∧
    st.extra.second.a.first.params.allotment > 0 ∧
    st.extra.second.a.first.params.allotment * (aState A codec st).nodes.length <
      st.extra.second.a.first.params.capacity ∧
    0 < st.extra.second.a.first.params.period ∧
    st.extra.second.a.first.params.period < st.extra.second.a.first.params.window := by
  obtain ⟨p, hp, e⟩ := hfit src _ (honestNode_of_guard hs)
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, -, e3, -⟩ := e
  obtain ⟨c1, c2, c3, c4, c5⟩ := hcfg src p hp
  have a1 := congrArg (·.capacity) e1
  have a2 := congrArg (·.allotment) e1
  have a3 := congrArg (·.period) e1
  have a4 := congrArg (·.window) e1
  simp only [RSMImplementation.stackAt] at a1 a2 a3 a4
  have hl := (aState_nodes A codec st).1
  simp only [hl, ← a1, ← a2, ← a3, ← a4, ← e3]
  exact ⟨c1, c2, c3, c4, c5⟩

theorem cparams1_eq {Machine : Type}
    (aparams : List (Option (RSMImplementation.ImplParameters Machine))) :
    JoinNetwork2.computeParams1 (ProofBuilder.mapParams RSMImplementation.pp aparams) =
      RSMZChild.zRecs aparams := by
  simp only [ProofBuilder.Params.computeParams1_map, ProofBuilder.Params.mapParams_map,
    List.map_map, Option.map_comp_map]
  rfl

theorem cparams0_eq {Machine : Type}
    (aparams : List (Option (RSMImplementation.ImplParameters Machine))) :
    JoinNetwork2.computeParams0 (ProofBuilder.mapParams RSMImplementation.pp aparams) =
      aparams.map (Option.map fun a => (RSMImplementation.pp a).1) := by
  simp only [ProofBuilder.Params.computeParams0_map, ProofBuilder.Params.mapParams_map,
    List.map_map, Option.map_comp_map]
  rfl

theorem state_condition_at {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5) (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (MessageL LM))
    (aparams : List (Option (RSMImplementation.ImplParameters A.Machine)))
    (hV : RSMZChild.EdgeParamsOk (crypto.directory addr) aparams)
    (hpc : pcall0.second.1 = crypto.members)
    (st : State P1 P3 P5 A.Machine A.Result) :
    let vx := cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A
    let avx := aVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A
    ProofBuilder.TransparentSemiReducedConditionsStateAt crypto codec
      (interpretExtra A) (interpretNode A.opcodec)
      (Invar A pcall0 aparams)
      (ProofBuilder.InitAt (ProofBuilder.mapParams RSMImplementation.pp aparams)
          (vx.Init pcall0
              (ProofBuilder.mapParams RSMImplementation.pp aparams)))
      (ProofBuilder.PublicInit aparams
          (avx.Init (interpretPrivateCall A pcall0) aparams)) vx.Tickp
        avx.Tickp st := by
  intro vx avx
  refine ⟨fun hinit => ?_, fun _ => trivial⟩
  obtain ⟨⟨hcfg, hid, hex, hpriv⟩, hpubA, hq, hD⟩ := hV
  obtain ⟨hpat, -, ⟨hpubF, hnF, -, -, hrepF, -⟩, hpubZ, hzdir, hseats, hpatS, -,
    ⟨hls, hpub, hlogged, hreqs, hvr, hfr0⟩⟩ := hinit
  obtain ⟨hpub1, hn1, -, -, hvch, -⟩ := (AbstractReplica.lsInit_iff
    (LM := LM) _ _).1 hls
  rw [cparams1_eq] at hpubZ hpatS hpub1 hpub
  rw [cparams0_eq] at hpubF
  rw [ProofBuilder.Params.computeParams0_map] at hpub1
  rw [ProofBuilder.Params.computeParams1_map] at hpub
  simp only [AbstractProtocol2OptionalBroadcast.state1] at hnF hrepF
  simp only [
    AbstractProtocol2OptionalBroadcast.state2, ZeroExtensionSpec.projAbs,
    AbstractReplica.lsState] at hvch hvr hlogged hreqs hfr0
  have hpat' := hpat.trans (ProofBuilder.honestNodes_mapParams _ _)
  have hlen : st.nodes.length = aparams.length := by
    have := congrArg List.length hpat'
    simpa [ProofBuilder.honestNodes, EnumeratedNetwork.honestNodes] using this
  obtain ⟨i0, a0, ha0⟩ := hex
  have hsame : ∀ i a, HonestNode aparams i a →
      a.priv = a0.priv ∧ a.dir = a0.dir ∧ a.init = a0.init := by
    intro i a ha
    obtain ⟨pv, hpv⟩ := hpriv
    obtain ⟨pu, hpu⟩ := hpubA
    refine ⟨(hpv i a ha).trans (hpv i0 a0 ha0).symm,
      Runtime.Directory.Indexed.ext_dir ((hD i a ha).trans (hD i0 a0 ha0).symm), ?_⟩
    exact congrArg (·.init) ((hpu i a ha).trans (hpu i0 a0 ha0).symm)
  let R := a0.priv.replicas.dir
  have hR : ∀ i a, HonestNode aparams i a → a.priv.replicas.dir = R :=
    fun i a ha => by rw [(hsame i a ha).1]
  obtain ⟨hs, -, hsup⟩ := hq i0 a0 ha0
  have hdsz : crypto.members.size = st.nodes.length := by
    rw [hlen, ← (hid i0 a0 ha0).1, ReplicationServiceAPI.Parameters.size,
      Runtime.Directory.Indexed.size_eq, hD i0 a0 ha0]
    rfl
  have hnd : nDir st = crypto.members := hzdir.trans hpc
  have hrd : rDir st = R := by
    have := hpubZ i0 _ (honestNode_map.2 ⟨a0, ha0, rfl⟩)
    exact (congrArg Prod.snd this).symm
  have hsz : (rDir st).size = a0.priv.replicas.size := by
    rw [hrd, Runtime.Directory.Indexed.size_eq]
  change ProofBuilder.honestNodes (sSt st).nodes = _ at hpatS
  change ZeroExtensionSpec.SeatsOk (nDir st) (rDir st) _ at hseats
  have hpatS' : (sSt st).nodes.map Option.isSome =
      List.ofFn (n := R.size) fun r => aparams[toFull crypto.members R r.1]!.isSome := by
    have := hpatS
    simp only [ProofBuilder.honestNodes, EnumeratedNetwork.honestNodes] at this
    rw [this]
    change List.map Option.isSome (ZeroExtensionSpec.projParams (nDir st) (rDir st)
      (RSMZChild.zRecs aparams)) = _
    rw [hnd, hrd]
    exact RSMZChild.proj_isSome hid hD hR hs
  have hsup' : Quorum.supermajority (rDir st).size
      (Partition.count ((sSt st).nodes.map Option.isSome)) = true := by
    rw [hpatS', hrd]
    have e : (List.ofFn (n := R.size) fun r =>
          aparams[toFull crypto.members R r.1]!.isSome) =
        List.ofFn (n := a0.priv.replicas.size) fun r =>
          aparams[toFull crypto.members a0.priv.replicas.dir r.1]!.isSome := by
      apply List.ext_getElem
      · simp [R, Runtime.Directory.Indexed.size_eq]
      · intro r h1 h2; simp [R]
    rw [e, show R.size = a0.priv.replicas.size from
      (Runtime.Directory.Indexed.size_eq _).symm]
    exact hsup
  obtain ⟨r0, s0, hs0⟩ : ∃ r s, HonestNode (sSt st).nodes r s := by
    have hpos : 0 < Partition.count ((sSt st).nodes.map Option.isSome) := by
      simp [Quorum.supermajority] at hsup'; omega
    obtain ⟨r, hr, hhr⟩ := (Partition.count1 _).1 hpos
    have hl : r < (sSt st).nodes.length := by simpa using hr
    rw [List.getElem_map] at hhr
    obtain ⟨s, e⟩ := Option.isSome_iff_exists.mp hhr
    exact ⟨r, s, by unfold HonestNode; rw [List.getElem?_eq_getElem hl, e]⟩
  have hr0 : r0 < R.size := by
    have := hs0.lt; rw [sSt_nodes_length, hrd] at this; exact this
  have hrec0 : ∃ b, HonestNode aparams (toFull crypto.members R r0) b ∧
      HonestNode (ZeroExtensionSpec.projParams (nDir st) (rDir st)
        (RSMZChild.zRecs aparams)) r0 (RSMImplementation.stackAt b r0) := by
    have h1 : ((sSt st).nodes.map Option.isSome)[r0]? = some true := by
      rw [List.getElem?_map, hs0]; rfl
    rw [hpatS', List.getElem?_ofFn, dite_eq_left hr0] at h1
    simp only [Option.some.injEq] at h1
    have hl0 : toFull crypto.members R r0 < aparams.length := by
      by_contra hc
      rw [getElem!_neg aparams _ hc] at h1
      cases h1
    obtain ⟨b, hb⟩ := (honestNode_iff_guard (nodes := aparams)).2 ⟨hl0, h1⟩
    refine ⟨b, hb, ?_⟩
    rw [hnd, hrd]
    exact (RSMZChild.honest_proj hid hD hR hs).2 ⟨hr0, b, hb, rfl⟩
  obtain ⟨b, hb, hbp⟩ := hrec0
  obtain ⟨eb1, eb2, eb3⟩ := hsame _ b hb
  have hlsP : ∀ a, (∃ i, HonestNode aparams i a) → ∀ r,
      (RSMImplementation.stackAt a r).1.toPublicParameters =
        st.extra.second.a.first.params := by
    rintro a ⟨i, ha⟩ r
    obtain ⟨e1, e2, e3⟩ := hsame i a ha
    rw [(RSMZChild.stackAt_pub a b (e1.trans eb1.symm) (e2.trans eb2.symm)
      (e3.trans eb3.symm) r r0).1]
    exact hpub1 r0 _ (honestNode_map.2 ⟨_, hbp, rfl⟩)
  have hxP : ∀ a, (∃ i, HonestNode aparams i a) → ∀ r,
      (RSMImplementation.stackAt a r).2.toPublicParameters =
        st.extra.second.a.second.params := by
    rintro a ⟨i, ha⟩ r
    obtain ⟨e1, e2, e3⟩ := hsame i a ha
    rw [(RSMZChild.stackAt_pub a b (e1.trans eb1.symm) (e2.trans eb2.symm)
      (e3.trans eb3.symm) r r0).2.1]
    exact hpub r0 _ (honestNode_map.2 ⟨_, hbp, rfl⟩)
  have hfeP : ∀ i a, HonestNode aparams i a →
      (RSMImplementation.pp a).1.toPublicParameters = st.extra.first.params :=
    fun i a ha => hpubF i _ (honestNode_map.2 ⟨a, ha, rfl⟩)
  have hfnodes : ∀ id (h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true),
      (st.nodes[id]!.get h.2).first = AbstractFrontend.initNode := by
    intro id h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h.2
    exact hnF id (st.nodes[id]!.get h.2).first (by
      rw [honestNode_iff_getElem!,
          AbstractProtocol2OptionalBroadcast.nodes1_getElem!]
      simp [hv])
  have hsnodes : ∀ i s, HonestNode (sSt st).nodes i s →
      s.held = ∅ ∧ s.frontier = fun _ => 0 := by
    intro i s hs'
    have e := hn1 i (AbstractReplica.toLS s) (honestNode_map.2 ⟨s, hs', rfl⟩)
    simp only [AbstractReplica.toLS, AbstractReplicatedLogService.Node.mk.injEq] at e
    exact ⟨e.2, hfr0 i s hs'⟩
  have hiss : st.extra.second.a.first.params.issuers = st.nodes.length := by
    rw [← hlsP b ⟨_, hb⟩ r0]
    show b.size = _
    rw [hlen]; exact (hid _ b hb).1
  have hdone : st.extra.second.a.first.done =
      Dafny.Seq.gen st.nodes.length (fun _ => ([] : List A.Result)) := by
    have := congrArg ReplicationServiceAPI.Logged.done hlogged
    simp only [AbstractReplica.LogState.logged, ReplicaAPI.initLogged] at this
    rw [this, hiss]
  have hdone0 : ∀ i : Nat, (st.extra.second.a.first.done[i]!).length = 0 := by
    intro i
    rw [hdone]
    by_cases hi : i < st.nodes.length
    · rw [getElem!_pos _ i (by simpa using hi)]; simp
    · rw [getElem!_neg _ i (by simpa using hi)]; rfl
  have hRle : R.size ≤ st.nodes.length := by
    rw [← hdsz]; exact RSMZChild.sub_size_le hs
  have hnok : NodesOk A st := by
    refine ⟨fun id h i hi => ?_, fun i s hs' => ?_⟩
    · rw [hfnodes id h] at hi
      simp [AbstractFrontend.initNode] at hi
    refine ⟨?_, fun src _ => ?_⟩
    · rw [← hlsP b ⟨_, hb⟩ r0, ← hxP b ⟨_, hb⟩ r0]
      rfl
    · rw [(hsnodes i s hs').2]; exact Nat.zero_le _
  have hr0e : st.extra.first.replied = ∅ := hrepF
  have hfit : ParamsFit aparams st := by
    intro i node hn
    obtain ⟨a, ha⟩ :=
      (ProofBuilder.Params.honestNode_iff_of_honestNodes_eq hpat' i).1 ⟨node, hn⟩
    refine ⟨a, ha, ?_⟩
    rw [hlsP a ⟨i, ha⟩ 0, hxP a ⟨i, ha⟩ 0, (hid i a ha).1, hlen, hR i a ha, hrd]
  have hxdir : st.extra.second.a.second.params.dir.dir.toMembers =
      crypto.members := by
    rw [← hxP b ⟨_, hb⟩ r0]
    exact congrArg Runtime.Directory.toMembers (hD _ b hb)
  have hlive : LiveOk st := by
    have hfe : ∀ i, HonestAt st i → feN st i = AbstractFrontend.initNode := fun i hi => by
      rw [feN_eq st i hi]; exact hfnodes i hi
    refine ⟨⟨?_, fun i hi => ?_⟩, fun i hi => ?_, fun h hh i k r hx => ?_,
      fun i s hs' => ?_⟩
    · rw [← hfeP i0 a0 ha0, ← hlsP b ⟨_, hb⟩ r0]
      show a0.priv.allotment = b.priv.allotment
      rw [eb1]
    · show FeWin _ (feN st i)
      rw [hfe i hi]
      simp only [FeWin, AbstractFrontend.initNode, List.length_nil]
      refine ⟨Nat.le_refl _, Nat.zero_le _, Nat.zero_le _⟩
    · have hfe' : (fSt st).nodes[i]!.get! = AbstractFrontend.initNode := hfe i hi
      rw [hfe']
      refine ⟨?_, fun c _ => ?_, fun c h' r' hx _ => ?_⟩
      · simp only [AbstractFrontend.initNode, Dafny.Map.getD, Dafny.Map.empty,
          Dafny.Map.get?_empty, Option.getD_none]
        exact AbstractFrontend.winner_empty _
      · simp [AbstractFrontend.initNode, Dafny.Map.empty]
      · simp [AbstractFrontend.initNode, Dafny.Map.getD, Dafny.Map.empty] at hx
    · have : (h, i, k, r) ∈ st.extra.first.replied := hx
      rw [hr0e] at this; exact this.elim
    · rw [(hsnodes i s hs').1]
      refine ⟨fun k hk => absurd hk (Finset.notMem_empty _), fun s => ?_,
        fun k hk => absurd hk (Finset.notMem_empty _)⟩
      simp [ReplicatedLogServiceAPI.heldOf]
  refine ⟨⟨⟨fun cv hcv => by rw [hreqs] at hcv; exact absurd hcv (Set.notMem_empty _),
      ⟨by rw [hdone]; simp, fun id _ => by rw [hdone0 id]; exact ⟨Nat.zero_le _,
        Nat.zero_le _⟩⟩, hnok⟩,
    hfit, hxdir, hdsz,
    ⟨by rw [hnd, hrd]; exact hs, hnd, hseats⟩,
    fun x hx => by
      rw [hr0e] at hx
      exact absurd hx (Set.notMem_empty x),
    fun id h => by rw [hfnodes id h]; exact Nat.zero_le _,
    ⟨fun h hh src k r hm => by
      rw [hr0e] at hm
      exact absurd hm (Set.notMem_empty _),
    fun i s hs' src c _ hc1 _ => by
      rw [(hsnodes i s hs').2] at hc1
      exact absurd hc1 (Nat.not_lt_zero c),
    fun src hs => ⟨r0, s0, hs0, by rw [hfnodes src hs]; exact Nat.zero_le _⟩⟩,
    ⟨fun p v hm => by
      have hv0 : st.extra.second.a.first.vouched = ∅ := hvch
      rw [hv0] at hm
      exact absurd hm (Set.notMem_empty _),
    fun cv hcv => by
      have hv0 : st.extra.second.a.first.vouchedReqs = ∅ := hvr
      rw [hv0] at hcv
      exact absurd hcv (Set.notMem_empty _)⟩,
    fun cv hcv => by
      have hv0 : st.extra.second.a.first.vouchedReqs = ∅ := hvr
      rw [hv0] at hcv
      exact absurd hcv (Set.notMem_empty _),
    ⟨hsup', ?_⟩, hlive⟩,
    publicAt_of_paramsFit A codec aparams st hpat' hfit,
    ?_, ?_, ?_⟩
  ·
    have e3 := congrArg FrontendAPI.PublicParameters.replicas (hfeP i0 a0 ha0)
    unfold repsOf
    rw [← e3]
    show RSMImplementation.replicaIds a0 = _
    rw [RSMReplicas.replicaIds_eq, (hid i0 a0 ha0).1, ← hlen, hD i0 a0 ha0]
    apply List.filter_congr
    intro j _
    unfold toM
    rw [hnd, hrd]
    rfl
  · have := congrArg ReplicationServiceAPI.Logged.mach hlogged
    simp only [AbstractReplica.LogState.logged, ReplicaAPI.initLogged] at this
    simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra,
      interpretExtraAt, AbstractReplica.LogState.logged, interpretParams, this]
  · simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra,
      interpretExtraAt, AbstractReplica.LogState.logged, interpretParams,
      ProofBuilder.semiInterpretNodes, hdone]
    rw [Dafny.Seq.length_gen]
  · intro id node h
    obtain ⟨hl, hg⟩ := aState_nodes A codec st
    have h' : id < st.nodes.length ∧ st.nodes[id]!.isSome = true := by
      have a := h.isSome
      have b := h.lt
      change (aState A codec st).nodes[id]!.isSome = true at a
      change id < (aState A codec st).nodes.length at b
      rw [hg, Option.isSome_map] at a
      rw [hl] at b
      exact ⟨b, a⟩
    have e : node = interpretNodeAt A.opcodec codec st id
        (st.nodes[id]!.get h'.2) := by
      have h0 := honestNode_iff_getElem!.1 h
      have := hg id
      simp only [aState] at this
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h'.2
      change (aState A codec st).nodes[id]! = some node at h0
      simp only [aState] at h0
      simp only [this, hv, Option.map_some, Option.some.injEq] at h0
      simp only [hv, Option.get_some]
      exact h0.symm
    rw [e]
    simp only [interpretNodeAt, hfnodes id h', AbstractFrontend.initNode, decodeAll_nil]
    simp

noncomputable def measureAt {LM P1 P3 P5 Machine Result Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (_codec : Codec.Bytes (MessageL LM)) (task : AbstractReplicationService.Task)
    (st : State P1 P3 P5 Machine Result) : Pfx × ProofBuilder.AbstractTask Task :=
  match crypto.members.rank? task.src with
  | some src =>
    let c := (feN st src).notified
    let w := task.cnt + 1 - c
    let a := aSum st src c
    if (dissSet st src c).Nonempty then
      ((w, a, 2, (dissSet st src c).card, 0),
        .extraF (.view (AbstractFrontend.Task.requestF src c
          (toF st (leastOf (dissSet st src c))))))
    else if 0 < a then
      ((w, a, 1, 0, 0),
        .extraF (.client (AbstractReplica.Task.advanceF (advOf st src c) src)))
    else
      ((w, a, 0, (unheard st src c).card, yBit st src c), .extraF (.view (replyTask st src c)))
  | none => ((0, 0, 0, 0, 0), .tickF)

noncomputable def refinement {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App) (pcall0 : PrePrivateCall LM P1 P5)
    (aparams : List (Option (RSMImplementation.ImplParameters A.Machine)))
    (crypto : Cryptosystem Nonce) : Edge P1 P3 P5 A.toServiceType LM Nonce :=
  { pfx0 := (0, 0, 0, 0, 0),
    Less := Orders.NatThenN 4 Orders.Nat_,
    refst := interpretExtra A,
    refn := interpretNode A.opcodec,
    reftr := interpretTransition A pcall0
      (ProofBuilder.mapParams RSMImplementation.pp aparams),
    measure := measureAt crypto,
    Invar := Invar A pcall0 aparams }

noncomputable def childContextStep {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App) :
    (sig (PrePrivateCall LM P1 P5) P1 P3 P5 A.Machine A.Result
      (MessageL LM)).ContextStep Nonce :=
  AbstractProtocol2Sum.contextStep
    (AbstractFrontend.spec (Private := P5) (Nonce := Nonce))
    (ZeroExtensionSpec.vertex (stackSpec (LM := LM) (P1 := P1) (P3 := P3) A))
    none
    (ZeroExtensionSpec.contextStep
      (AbstractReplica.contextStep (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters) (P1 := P1) (P3 := P3)
        (LM := LM) (Nonce := Nonce) A))

noncomputable def proof {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (init0 : A.Machine) : ProofBuilder.Edge Nonce Pfx
        (sig (PrePrivateCall LM P1 P5) P1 P3 P5 A.Machine A.Result (MessageL LM))
        (AbstractReplicationService.sig
        (PrivParams := RSMImplementation.PrivateParameters)
          (Codec.Bytes (MessageL LM) → AbstractReplicationService.PrivateCall
          (Private P1 P3 P5 A.Machine A.Result))
        (Private P1 P3 P5 A.Machine A.Result) A.toServiceType (MessageL LM)) :=
  { ref := refinement A,
    cspec :=
      { ParamsOk := ChildParamsOk,
        vx := childSpec A },
    aspec := AbstractReplicationService.proofSpec A.toService,
    apcall := interpretPrivateCall A,
    prog := RSMImplementation.edge init0 A.opcodec A.rcodec,
    cContextStep := childContextStep A,
    ImplParamsOk := RSMZChild.EdgeParamsOk }

end ReplicationServiceRestriction
