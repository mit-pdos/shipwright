import Lib4H.Chain.RefParams
import Framework.Pbftaux.AbstractProtocolImplementation

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open ProofBuilderImplementation ProofBuilder.Params
open Classical

namespace ChainRestriction

theorem honest_semiInterpret {Message E1 N1 N2 : Type}
    {refn : Codec.Bytes Message → ProofBuilder.AbstractState E1 N1 → NodeID →
      N1 → N2}
    {codec : Codec.Bytes Message} {st : ProofBuilder.AbstractState E1 N1}
    {id : NodeID} {m : N2}
    (h : HonestNode (ProofBuilder.semiInterpretNodes refn codec st) id m) :
    ∃ n, HonestNode st.nodes id n ∧ m = refn codec st id n := by
  have h' : (ProofBuilder.semiInterpretNodes refn codec st)[id]? = some (some m) := h
  rw [AbstractProtocolImplementation.semiInterpretNodes_getElem?] at h'
  cases hn : st.nodes[id]? with
  | none => rw [hn] at h'; cases h'
  | some o =>
    rw [hn] at h'
    cases o with
    | none => simp at h'
    | some n =>
      simp only [Option.map_some, Option.some.injEq] at h'
      exact ⟨n, hn, h'.symm⟩

theorem viewRecord {P : Type} {st : State P} (hlive : LiveViews st)
    {id : NodeID} {n : Node} (hn : HonestNode st.nodes id n) (w : View) :
    ∃ x, n w = some x ∧ viewNode n w = x ∧
      HonestNode (ProofBuilder.nodesOverNat st.nodes w) id x := by
  have hid : id < st.nodes.length := (List.getElem?_eq_some_iff.mp hn).1
  have hget : st.nodes[id] = some n := by
    have hn' : st.nodes[id]? = some (some n) := hn
    rw [List.getElem?_eq_getElem hid] at hn'; simpa using hn'
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((hlive w).2 id hid n hget)
  exact ⟨x, hx, by simp [viewNode, hx],
    honestNode_nodesOverNat st.nodes id n w x hn hx⟩

abbrev ChildInit {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option ChainAPI.Parameters)) (st : State P) : Prop :=
  ProofBuilder.InitAt cparams
    ((childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Init pcall0 cparams) st

theorem viewRecord_params_init {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option ChainAPI.Parameters)) (st : State P)
    (h : ProofBuilder.TreeOverNatInit ChainImplementation.pp
      (AbstractHotStuffView.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0 cparams st)
    (w : View) (e : AbstractHotStuffView.ExtraState P) (he : st.extra w = some e)
    (i : Nat) (p : ChainAPI.Parameters) (hp : cparams[i]? = some (some p)) :
    e.params.leader0 = p.leader0 := by
  obtain ⟨hm, _, hpub, _⟩ := h w
  have hge : Dafny.IMap.get st.extra w hm = e := by
    have := Dafny.IMap.get_eq st.extra w hm
    rw [he] at this
    exact (Option.some.inj this).symm
  have hq : HonestNode (JoinNetwork.computeParams cparams ChainImplementation.pp w)
      i (ChainImplementation.pp w p) := by
    rw [ProofBuilder.Params.computeParams_map]
    exact honestNode_map.2 ⟨p, hp, rfl⟩
  have h0 := hpub i _ hq
  rw [hge] at h0
  have h1 := congrArg HotStuffViewAPI.PublicParameters.leader0 h0
  first | simpa [ChainImplementation.pp] using h1.symm | simpa [ChainImplementation.pp] using h1

theorem viewRecord_duration_init {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option ChainAPI.Parameters)) (st : State P)
    (h : ProofBuilder.TreeOverNatInit ChainImplementation.pp
      (AbstractHotStuffView.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0 cparams st)
    (w : View) (e : AbstractHotStuffView.ExtraState P) (he : st.extra w = some e)
    (i : Nat) (p : ChainAPI.Parameters) (hp : cparams[i]? = some (some p)) :
    e.params.duration0 = p.duration0 := by
  obtain ⟨hm, _, hpub, _⟩ := h w
  have hge : Dafny.IMap.get st.extra w hm = e := by
    have := Dafny.IMap.get_eq st.extra w hm
    rw [he] at this
    exact (Option.some.inj this).symm
  have hq : HonestNode (JoinNetwork.computeParams cparams ChainImplementation.pp w)
      i (ChainImplementation.pp w p) := by
    rw [ProofBuilder.Params.computeParams_map]
    exact honestNode_map.2 ⟨p, hp, rfl⟩
  have h0 := hpub i _ hq
  rw [hge] at h0
  have h1 := congrArg HotStuffViewAPI.PublicParameters.duration0 h0
  first | simpa [ChainImplementation.pp] using h1.symm | simpa [ChainImplementation.pp] using h1

theorem viewLeaders_init {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option ChainAPI.Parameters)) (st : State P)
    (hhon : EnumeratedNetwork.honestNodes st.nodes =
      EnumeratedNetwork.honestNodes cparams)
    (h : ProofBuilder.TreeOverNatInit ChainImplementation.pp
      (AbstractHotStuffView.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0 cparams st) :
    ViewLeaders st := by
  intro w e he
  obtain ⟨_, _, _, hinit⟩ := h w
  obtain ⟨i, hi, hv⟩ := exists_true_of_count_pos _ hinit.2.1
  have hi' : i < st.nodes.length := by
    simpa [EnumeratedNetwork.honestNodes, ProofBuilder.nodesOverNat] using hi
  have hsome : (st.nodes[i]'hi').isSome = true := by
    simp only [EnumeratedNetwork.honestNodes, ProofBuilder.nodesOverNat,
      Dafny.Seq.gen, List.getElem_map, List.getElem_ofFn] at hv
    revert hv
    cases st.nodes[i] <;> simp
  obtain ⟨p, hp⟩ : ∃ p, cparams[i]? = some (some p) := by
    have h2 : (EnumeratedNetwork.honestNodes cparams)[i]? = some true := by
      rw [← hhon]; simp [EnumeratedNetwork.honestNodes, hi', hsome]
    simp only [EnumeratedNetwork.honestNodes, List.getElem?_map] at h2
    cases hci : cparams[i]? with
    | none => rw [hci] at h2; cases h2
    | some o =>
      cases o with
      | none => rw [hci] at h2; simp at h2
      | some p => exact ⟨p, rfl⟩
  obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.mp (h 0).1
  have hw := viewRecord_params_init (Nonce := Nonce) pcall0 cparams st h w e he i p hp
  have h0 := viewRecord_params_init (Nonce := Nonce) pcall0 cparams st h 0 e0 he0 i p hp
  simp only [interpretExtra, he0, hw, h0]

theorem durationsAgree_init {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option ChainAPI.Parameters)) (st : State P)
    (hhon : EnumeratedNetwork.honestNodes st.nodes =
      EnumeratedNetwork.honestNodes cparams)
    (h : ProofBuilder.TreeOverNatInit ChainImplementation.pp
      (AbstractHotStuffView.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0 cparams st) :
    DurationsAgree st := by
  intro w e e0 he he0
  obtain ⟨_, _, _, hinit⟩ := h w
  obtain ⟨i, hi, hv⟩ := exists_true_of_count_pos _ hinit.2.1
  have hi' : i < st.nodes.length := by
    simpa [EnumeratedNetwork.honestNodes, ProofBuilder.nodesOverNat] using hi
  have hsome : (st.nodes[i]'hi').isSome = true := by
    simp only [EnumeratedNetwork.honestNodes, ProofBuilder.nodesOverNat,
      Dafny.Seq.gen, List.getElem_map, List.getElem_ofFn] at hv
    revert hv
    cases st.nodes[i] <;> simp
  obtain ⟨p, hp⟩ : ∃ p, cparams[i]? = some (some p) := by
    have h2 : (EnumeratedNetwork.honestNodes cparams)[i]? = some true := by
      rw [← hhon]; simp [EnumeratedNetwork.honestNodes, hi', hsome]
    simp only [EnumeratedNetwork.honestNodes, List.getElem?_map] at h2
    cases hci : cparams[i]? with
    | none => rw [hci] at h2; cases h2
    | some o =>
      cases o with
      | none => rw [hci] at h2; simp at h2
      | some p => exact ⟨p, rfl⟩
  rw [viewRecord_duration_init (Nonce := Nonce) pcall0 cparams st h w e he i p hp,
    viewRecord_duration_init (Nonce := Nonce) pcall0 cparams st h 0 e0 he0 i p hp]

theorem chainEdgeInvar_init {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (cparams : List (Option ChainAPI.Parameters)) (st : State P)
    (hi : ChildInit (Nonce := Nonce) pcall0 cparams st)
    (hco : ConsecutiveHonestN cparams) :
    ChainEdgeInvar pcall0 codec st := by
  have hT := hi.2.2
  obtain ⟨h1, h2, h3⟩ := edgeInvar_init (Nonce := Nonce) ChainImplementation.pp
    pcall0 codec cparams st hT
  have hrec := initRecords_of_init (Nonce := Nonce) ChainImplementation.pp
    pcall0 cparams st hT
  have hdec : ProofsDecode st := fun id n hn u p hp => by
    rw [hrec id n u hn] at hp
    simp [AbstractHotStuffView.initNode] at hp
  refine ⟨h1, h2, h3, liveViews_init (Nonce := Nonce) ChainImplementation.pp
    pcall0 cparams st hT, ⟨hdec, fun id n hn => ?_,
    clocksAgree_init (Nonce := Nonce) pcall0 ChainImplementation.pp cparams st hT,
    viewParams_init (Nonce := Nonce) pcall0 cparams st hi.1 hT,
    pcertsConsistent_init (Nonce := Nonce) pcall0 codec ChainImplementation.pp
      cparams st hT, fun id n w hn hE => ?_, fun id n w e hn _ hP => ?_,
    fun id n w hn => ⟨fun hc => ?_, fun hc => ?_⟩,
    fun id n u val pay prop c hn hv _ _ => ?_,
    fun w e he p c hc => ?_, fun id n w hn hs => ?_,
    fun w e val pay he hs => ?_, fun id n w q hn hq => ?_,
    viewLeaders_init (Nonce := Nonce) pcall0 cparams st hi.1 hT,
    (hT 0).2.2.2.2.2.2.2.2.2.2.2.2,
    durationsAgree_init (Nonce := Nonce) pcall0 cparams st hi.1 hT,
    ⟨0, fun id n u hn he => by
      rw [hrec id n u hn] at he
      simp [AbstractHotStuffView.initNode] at he⟩,
    fun id n hn => by
      rw [hrec id n 0 hn]; simp [AbstractHotStuffView.initNode],
    fun w e he hs => ?_, fun w e v he hs => ?_,
    fun id n w hn hl _ _ => by
      rw [hrec id n w hn] at hl; simp [AbstractHotStuffView.initNode] at hl,
    fun id n w c hn hc _ _ => by
      rw [hrec id n w hn] at hc; simp [AbstractHotStuffView.initNode] at hc,
    fun u _ ex hex => ?_, fun u _ _ ex hex => ?_,
    consecutiveHonestN_transfer hi.1 hco,
    fun id n w hn hp => by
      rw [hrec id n w hn] at hp; simp [AbstractHotStuffView.initNode] at hp⟩⟩
  · obtain ⟨hs, hva, hcl⟩ := h1.2 id n hn
    refine ⟨hs, hva, hcl, fun u hu => ?_, hdec id n hn, fun u => ?_⟩
    · rw [hrec id n u hn] at hu
      simp [AbstractHotStuffView.initNode] at hu
    · rw [hrec id n u hn]; exact VoterEntered.voterEnteredNode_init
  · rw [hrec id n w hn] at hE
    simp [AbstractHotStuffView.initNode] at hE
  · have := hP.1
    rw [hrec id n w hn] at this
    simp [AbstractHotStuffView.initNode] at this
  · rw [hrec id n w hn] at hc; simp [AbstractHotStuffView.initNode] at hc
  · rw [hrec id n w hn] at hc; simp [AbstractHotStuffView.initNode] at hc
  · rw [hrec id n u hn] at hv; simp [AbstractHotStuffView.initNode] at hv
  · obtain ⟨hm, _, _, hinit⟩ := hT w
    have hge : Dafny.IMap.get st.extra w hm = e := by
      have := Dafny.IMap.get_eq st.extra w hm
      rw [he] at this
      exact (Option.some.inj this).symm
    have hn := hinit.2.2.2.2.2.2.2.2.1 (JoinProgram.codecAt codec w)
      (routedAt pcall0 codec (interpretPrivate st)) p
    rw [hge] at hn
    have hn' : ((pcallAt pcall0 codec w).vcertx e.priv
        (routedAt pcall0 codec (interpretPrivate st)) p).isNone = true := hn
    rw [hc] at hn'; cases hn'
  · rw [hrec id n w hn] at hs; simp [AbstractHotStuffView.initNode] at hs
  · obtain ⟨hm, _, _, hinit⟩ := hT w
    have hge : Dafny.IMap.get st.extra w hm = e := by
      have := Dafny.IMap.get_eq st.extra w hm
      rw [he] at this
      exact (Option.some.inj this).symm
    have hn : e.send.isNone = true := by rw [← hge]; exact hinit.2.2.1
    rw [hs] at hn; cases hn
  · rw [hrec id n w hn] at hq; simp [AbstractHotStuffView.initNode] at hq
  ·
    obtain ⟨hm, _, _, hinit⟩ := hT w
    have hge : Dafny.IMap.get st.extra w hm = e := by
      have := Dafny.IMap.get_eq st.extra w hm
      rw [he] at this
      exact (Option.some.inj this).symm
    have hn : e.vdeadline.isNone = true := by rw [← hge]; exact hinit.2.2.2.2.2.2.2.1
    rw [Option.isNone_iff_eq_none] at hn
    rw [hn] at hs; cases hs
  ·
    obtain ⟨hm, _, _, hinit⟩ := hT w
    have hge : Dafny.IMap.get st.extra w hm = e := by
      have := Dafny.IMap.get_eq st.extra w hm
      rw [he] at this
      exact (Option.some.inj this).symm
    have hn : e.send.isNone = true := by rw [← hge]; exact hinit.2.2.1
    rw [hs] at hn; cases hn
  ·
    obtain ⟨hm, _, _, hinit⟩ := hT u
    have hge : Dafny.IMap.get st.extra u hm = ex := by
      have := Dafny.IMap.get_eq st.extra u hm
      rw [hex] at this
      exact (Option.some.inj this).symm
    rw [← hge]
    exact hinit.2.2.2.2.2.1
  ·
    obtain ⟨hm, _, _, hinit⟩ := hT u
    have hge : Dafny.IMap.get st.extra u hm = ex := by
      have := Dafny.IMap.get_eq st.extra u hm
      rw [hex] at this
      exact (Option.some.inj this).symm
    rw [← hge]
    exact ⟨hinit.2.2.2.2.1, Option.isNone_iff_eq_none.mp hinit.2.2.1⟩

theorem state_condition {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (params : List (Option ChainAPI.Parameters))
    (hco : ConsecutiveHonestN params) :
    let ee := refinement pcall0 params crypto
    let cparams := ProofBuilder.mapParams Function_.identity params
    let cvx := (childSpec (M := M) (P := P) (Nonce := Nonce)).vx
    let avx := (AbstractChain.proofSpec (Private := Private P)
      (Message := View × M) (Nonce := Nonce)).vx
    ProofBuilder.TransparentSemiReducedConditionsState crypto codec ee.refst
      ee.refn ee.Invar (ProofBuilder.InitAt cparams (cvx.Init pcall0 cparams))
      (ProofBuilder.PublicInit params
        (avx.Init (interpretPrivateCall pcall0) params))
      cvx.Tickp avx.Tickp := by
  intro ee cparams cvx avx st
  refine ⟨fun hi => ?_, fun ⟨hinv, htick⟩ => ?_⟩
  · have hinv := chainEdgeInvar_init (Nonce := Nonce) pcall0 codec cparams st hi
      (by
        show ConsecutiveHonestN (ProofBuilder.mapParams Function_.identity params)
        rw [mapParams_map]; exact consecutiveHonestN_map _ hco)
    have hT := hi.2.2
    have hrec := initRecords_of_init (Nonce := Nonce) ChainImplementation.pp
      pcall0 cparams st hT
    have hlive := hinv.2.2.2.1
    have hview : ∀ w, ∃ e, st.extra w = some e ∧
        AbstractHotStuffView.Init pcall0
          ⟨st.stable, st.delay, st.time, e,
            ProofBuilder.nodesOverNat st.nodes w⟩ ∧
        ProofBuilder.Params.PublicAt
          (fun p : HotStuffViewAPI.Parameters => p.toPublicParameters) e.params
          (JoinNetwork.computeParams cparams ChainImplementation.pp w) := by
      intro w
      obtain ⟨hm, _, hpub, hinit⟩ := hT w
      exact ⟨_, Dafny.IMap.get_eq st.extra w hm, hinit, hpub⟩
    refine ⟨hinv, ⟨?_, ?_⟩⟩
    ·
      obtain ⟨e, he, _, hpub⟩ := hview 0
      intro i p hp
      have hq : HonestNode
          (JoinNetwork.computeParams cparams ChainImplementation.pp 0) i
          (ChainImplementation.pp 0 p) := by
        rw [computeParams_map]
        show HonestNode (List.map _ (ProofBuilder.mapParams Function_.identity
          params)) _ _
        rw [mapParams_map, List.map_map, Option.map_comp_map]
        exact honestNode_map.2 ⟨p, hp, rfl⟩
      have h0 := hpub i _ hq
      show p.toPublicParameters = (interpretExtra st).params
      simp only [interpretExtra, he]
      rw [← h0]
      rfl
    · refine ⟨?_, ?_, fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_,
        fun w => ?_, ?_⟩
      · intro id m hm
        obtain ⟨n, hn, rfl⟩ := honest_semiInterpret hm
        have hv : ∀ w, viewNode n w = AbstractHotStuffView.initNode :=
          fun w => hrec id n w hn
        show interpretNode n = AbstractChain.initNode
        simp [interpretNode, hv, interpretViewNode, AbstractHotStuffView.initNode,
          AbstractChain.initNode, AbstractChain.initViewNode]
      · obtain ⟨e, _, hinit, _⟩ := hview 0
        have hc : 0 < Partition.count (EnumeratedNetwork.honestNodes
            (ProofBuilder.nodesOverNat st.nodes 0)) := hinit.2.1
        have hs : EnumeratedNetwork.honestNodes
            (ProofBuilder.semiInterpretNodes ee.refn codec st) =
            EnumeratedNetwork.honestNodes st.nodes :=
          AbstractProtocolImplementation.honestNodes_semiInterpretNodes ee.refn
            codec st
        show 0 < Partition.count (EnumeratedNetwork.honestNodes
          (ProofBuilder.semiInterpretNodes ee.refn codec st))
        rw [hs]
        rw [← viewNodes_eq_nodesOverNat st.nodes 0 (hlive 0).2,
          honestNodes_viewNodes] at hc
        exact hc
      · obtain ⟨e, he, hinit, _⟩ := hview w
        show ((st.extra w).bind (·.send)).isNone = true
        rw [he]; exact hinit.2.2.1
      · show ((AbstractHotStuffView.computePrepareSend
          (viewNodes st.nodes w)).bind AbstractChain.blockOf).isNone = true
        rw [computePrepareSend_none st.nodes w hrec]; rfl
      · show (AbstractHotStuffView.computePrecommitSend
          (viewNodes st.nodes w)).isSome = false
        rw [computePrecommitSend_none st.nodes w hrec]; rfl
      · show (AbstractHotStuffView.computeCommitSend
          (viewNodes st.nodes w)).isSome = false
        rw [computeCommitSend_none st.nodes w hrec]; rfl
      · obtain ⟨e, he, hinit, _⟩ := hview w
        show (match st.extra w with
          | some e => e.committing
          | none => false) = false
        rw [he]
        simpa using hinit.2.2.2.2.2.2.1
      ·
        refine ⟨fun codec' msg w hw => ?_, fun codec' msg m hm => ?_⟩
        · simp only [interpretPrivateCall, Option.map_eq_some_iff] at hw
          obtain ⟨m, hm, _⟩ := hw
          exact ⟨m, hm⟩
        · simp [interpretPrivateCall, hm] <;> rfl
  ·
    have hlive := hinv.2.2.2.1
    intro hstable id node hnode
    obtain ⟨n, hn, rfl⟩ := honest_semiInterpret hnode
    have hvt : ∀ w, ∃ e, st.extra w = some e ∧
        AbstractHotStuffView.TickOk
          (⟨st.stable, st.delay, st.time, e,
            ProofBuilder.nodesOverNat st.nodes w⟩ :
            AbstractHotStuffView.State P) := by
      intro w
      have hm : Dafny.IMap.Mem st.extra w := (hlive w).1
      exact ⟨_, Dafny.IMap.get_eq st.extra w hm, htick w hm⟩
    refine ⟨?_, fun w ⟨hcom, hent, hstart⟩ => ?_⟩
    · obtain ⟨e, _, ht⟩ := hvt 0
      obtain ⟨x, _, hvx, hx⟩ := viewRecord hlive hn 0
      have := ((ht.2.1 hstable) id x hx).1
      show st.time ≤ (viewNode n 0).time + st.delay
      rw [hvx]; exact this
    · obtain ⟨e, he, ht⟩ := hvt w
      obtain ⟨x, _, hvx, hx⟩ := viewRecord hlive hn w
      have hcom' : e.committing = true := by
        have : (match st.extra w with
          | some e => e.committing
          | none => false) = true := hcom
        rw [he] at this; exact this
      have hent' : x.eproof.isSome = true := by
        have : (viewNode n w).eproof.isSome = true := hent
        rw [hvx] at this; exact this
      have hstart' : x.start + AbstractHotStuffView.committingTimer st.delay =
          st.time := by
        have : (viewNode n w).start + AbstractChain.committingTimer st.delay =
          st.time := hstart
        rw [hvx] at this; exact this
      have hall := ((ht.2.1 hstable) id x hx).2 ⟨hcom', hent', hstart'⟩
      intro id' node' hnode'
      obtain ⟨n', hn', rfl⟩ := honest_semiInterpret hnode'
      obtain ⟨x', _, hvx', hx'⟩ := viewRecord hlive hn' w
      show (viewNode n' w).ccert.isSome = true
      rw [hvx']
      exact hall id' x' hx'

end ChainRestriction
