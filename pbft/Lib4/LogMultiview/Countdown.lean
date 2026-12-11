import Lib4.LogMultiview.Region

open Runtime (NodeID Time)
open ProtocolDefinitions (View)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogMultiviewRestriction

theorem child_fair_unfold {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (task : AbstractLogView.Task)
    (h1 : Dafny.IMap.Mem st.extra view) :
    let vx := childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)
    let brtr :=
      ProofBuilder.restrictTransition LogMultiviewImplementation.context crypto
      codec vx.ctx0 qy tr.base
    let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
      { base := brtr, abs := tr.abs }
    let trk := viewTr pcall0 cparams crypto codec st tr qy view
    let codeck := JoinProgram.codecAt codec view
    ProofBuilder.Fair vx.Tickp (vx.Fair crypto codec pcall0)
      (.extraF (view, task)) st rtr
    ↔ AbstractLogView.FairHelper (pcall0 codeck) crypto codeck task
      (viewSt st view h1) trk := by
  intro vx brtr rtr trk codeck
  simp only [vx, rtr, trk, codeck, childVertex, ProofBuilder.treeOverNatVertex,
    ProofBuilder.Fair, ProofBuilder.TreeOverNatVertexFair, viewTr, viewSt,
    AbstractLogView.spec, AbstractLogView.Fair]
  exact ⟨fun h => h h1, fun h _ => h⟩

theorem first_honest {P : Type} (st : State P) (id : NodeID)
    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let first := SeqUtil.find (AbstractLogView.seqHonest st.nodes)
    first ≤ id ∧ first < st.nodes.length ∧ st.nodes[first]!.isSome = true := by
  intro first
  obtain ⟨hl, hs⟩ := h1
  have hlen : (AbstractLogView.seqHonest st.nodes).length =
      st.nodes.length := by
    simp [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes]
  have hat : ∀ i (hi : i < (AbstractLogView.seqHonest st.nodes).length),
      (AbstractLogView.seqHonest st.nodes)[i] = st.nodes[i]!.isSome := by
    intro i hi
    simp only [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes, List.getElem_map]
    rw [getElem!_pos st.nodes i (by rw [← hlen]; exact hi)]
  have hle : first ≤ id := by
    by_contra hc
    have := SeqUtil.find_at (AbstractLogView.seqHonest st.nodes) id (by omega)
    rw [hat, hs] at this
    cases this
  have hlt : first < st.nodes.length := by
    show SeqUtil.find _ < _
    have : SeqUtil.find (AbstractLogView.seqHonest st.nodes) ≤ id := hle
    have : @LT.lt Nat _ id st.nodes.length := hl
    omega
  refine ⟨hle, hlt, ?_⟩
  have := (SeqUtil.find_spec (AbstractLogView.seqHonest st.nodes)).2 (by omega)
  rw [hat] at this
  exact this

theorem leaderDistance_next (leader0 : NodeID) (n first : Nat)
    (view : View) (h1 : first < n) :
    let l := ProtocolDefinitions.leader leader0 n view
    let l' := ProtocolDefinitions.leader leader0 n (view + 1)
    leaderDistance l n first ≥ 1 ∧
    leaderDistance l' n first ≤ n ∧
    (leaderDistance l n first > 1 → leaderDistance l' n first = leaderDistance
        l n first - 1) ∧
    (leaderDistance l n first = 1 → l' = first) := by
  intro l l'
  have hl' :
      l' = if l + 1 ≥ n then 0 else l + 1 :=
                                     ProtocolDefinitions.leader_succ leader0 n
                                     view
  clear_value l l'
  subst hl'
  unfold leaderDistance
  dsimp only
  split_ifs <;> omega

theorem viewLeader_is_proto {P : Type} (st : State P) (view : View)
    (h1 : InvarAt st) (h2 : Dafny.IMap.Mem st.extra view)
    (h3 : Dafny.IMap.Mem st.extra 0) : viewLeader st view h2 =
      ProtocolDefinitions.leader (Dafny.IMap.get st.extra 0 h3).params.leader0
        st.nodes.length view ∧ honestLeaderMeasure st view =
      leaderDistance (viewLeader st view h2) st.nodes.length
        (SeqUtil.find (AbstractLogView.seqHonest st.nodes)) := by
  obtain ⟨_, _, hOk, hSh⟩ := h1
  have hv := hOk view h2
  have hl := (hSh h3 view h2).1
  constructor
  · simp only [viewLeader, AbstractLogView.leader, hv, hl]
  · simp only [honestLeaderMeasure, viewLeader, AbstractLogView.leader, hv, h2,
      not_true_eq_false, ↓reduceDIte]

theorem viewDuration_next {P : Type} (st : State P) (view : View)
    (h1 : InvarAt st) (h2 : Dafny.IMap.Mem st.extra view)
    (h3 : Dafny.IMap.Mem st.extra (view + 1)) :
    viewDuration st (view + 1) h3 = viewDuration st view h2 +
      viewDuration st view h2 + 1 := by
  obtain ⟨hS, _, hOk, hSh⟩ := h1
  have h0 : Dafny.IMap.Mem st.extra 0 := hS 0
  simp only [viewDuration, hOk view h2, hOk (view + 1) h3, (hSh h0 view h2).2,
    (hSh h0 (view + 1) h3).2, ProtocolDefinitions.duration_succ]

theorem delayOk_next {P : Type} (st : State P) (view : View)
    (h1 : InvarAt st) (h2 : Dafny.IMap.Mem st.extra view)
    (h3 : Dafny.IMap.Mem st.extra (view + 1)) :
    (AbstractLogView.DelayOk st.delay (viewDuration st view h2) →
      AbstractLogView.DelayOk st.delay (viewDuration st (view + 1) h3)) ∧
    (¬ AbstractLogView.DelayOk st.delay (viewDuration st view h2) →
      AbstractLogView.DelayOk st.delay (viewDuration st (view + 1) h3) ∨
      delayOkMeasure st (view + 1) < delayOkMeasure st view) := by
  have hd := viewDuration_next st view h1 h2 h3
  have hm : ∀ v (h : Dafny.IMap.Mem st.extra v), delayOkMeasure st v =
      if viewDuration st v h < AbstractLogView.delayLowerBound st.delay then
        AbstractLogView.delayLowerBound st.delay - viewDuration st
            v h else 0 := by
    intro v h
    simp only [delayOkMeasure, h, not_true_eq_false, ↓reduceDIte, viewDuration]
    rfl
  rw [hm view h2, hm (view + 1) h3]
  unfold AbstractLogView.DelayOk
  generalize viewDuration st view h2 = d at *
  generalize viewDuration st (view + 1) h3 = d' at *
  generalize AbstractLogView.delayLowerBound st.delay = b
  unfold Time at *
  constructor
  · intro h; omega
  · intro h
    split_ifs <;> omega

theorem step_keeps_shape {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧
    AbstractLogView.seqHonest st'.nodes = AbstractLogView.seqHonest st.nodes ∧
    SeqUtil.find (AbstractLogView.seqHonest st'.nodes) =
      SeqUtil.find (AbstractLogView.seqHonest st.nodes) ∧
    st'.delay = st.delay ∧
    (∀ view : View,
      ∃ (h : Dafny.IMap.Mem st.extra view) (h' : Dafny.IMap.Mem st'.extra view),
        (Dafny.IMap.get st'.extra view h').params =
          (Dafny.IMap.get st.extra view h).params) ∧
    (∀ (view : View) (h : Dafny.IMap.Mem st.extra view)
        (h' : Dafny.IMap.Mem st'.extra view),
      viewDuration st' view h' = viewDuration st view h) ∧
    (∀ (view : View) (h : Dafny.IMap.Mem st.extra view)
        (h' : Dafny.IMap.Mem st'.extra view),
      viewLeader st' view h' = viewLeader st view h) ∧
    (∀ (view : View) (h : Dafny.IMap.Mem st.extra view)
        (h' : Dafny.IMap.Mem st'.extra view),
      ViewLeaderOkAt st' view h' ↔ ViewLeaderOkAt st view h) ∧
    (∀ view : View, delayOkMeasure st' view = delayOkMeasure st view) ∧
    (∀ view : View,
      honestLeaderMeasure st' view = honestLeaderMeasure st view) := by
  intro st'
  obtain ⟨_, _, hlen, hsome, _, hpar, hdel⟩ :=
    stepState_facts pcall0 cparams crypto codec st tr qy h1
  have hmem : ∀ view, Dafny.IMap.Mem st'.extra view ↔
      Dafny.IMap.Mem st.extra view :=
    stepState_extra_mem pcall0 cparams crypto codec st tr qy
  have hst : stepState pcall0 cparams crypto codec st tr qy = st' := rfl
  clear_value st'
  subst hst
  generalize stepState pcall0 cparams crypto codec st tr qy = st' at *
  have hpar' : ∀ view (h : Dafny.IMap.Mem st.extra view)
      (h' : Dafny.IMap.Mem st'.extra view),
      (Dafny.IMap.get st'.extra view h').params =
        (Dafny.IMap.get st.extra view h).params := by
    intro view h h'
    obtain ⟨_, _, e⟩ := hpar view
    exact e
  have hsh : AbstractLogView.seqHonest st'.nodes =
      AbstractLogView.seqHonest st.nodes := by
    apply List.ext_getElem
    · simp [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes, hlen]
    · intro i h h'
      have hi : i < st.nodes.length := by
        simpa [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes] using h'
      have hi' : i < st'.nodes.length := by
        simpa [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes] using h
      simp only [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes,
          List.getElem_map]
      have := hsome i hi
      rw [getElem!_pos st'.nodes i hi', getElem!_pos st.nodes i hi] at this
      exact this
  have hlead : ∀ view (h : Dafny.IMap.Mem st.extra view)
      (h' : Dafny.IMap.Mem st'.extra view),
      viewLeader st' view h' = viewLeader st view h := by
    intro view h h'
    simp only [viewLeader, hpar' view h h', hlen]
  refine ⟨hlen, hsh, by rw [hsh], hdel, hpar, ?_, hlead, ?_, ?_, ?_⟩
  · intro view h h'
    simp only [viewDuration, hpar' view h h', hlen]
  · intro view h h'
    simp only [ViewLeaderOkAt, hpar' view h h', hlen]
    constructor
    · rintro ⟨hl, hs⟩
      exact ⟨hl, by rw [← hsome _ hl]; exact hs⟩
    · rintro ⟨hl, hs⟩
      exact ⟨hl, by rw [hsome _ hl]; exact hs⟩
  · intro view
    by_cases h : Dafny.IMap.Mem st.extra view
    · have h' := (hmem view).2 h
      simp only [delayOkMeasure, h, h', not_true_eq_false, ↓reduceDIte,
        hpar' view h h', hlen, hdel]
    · have h' : ¬ Dafny.IMap.Mem st'.extra view := fun e => h ((hmem view).1 e)
      simp only [delayOkMeasure, h, h', not_false_eq_true, ↓reduceDIte]
  · intro view
    by_cases h : Dafny.IMap.Mem st.extra view
    · have h' := (hmem view).2 h
      simp only [honestLeaderMeasure, h, h', not_true_eq_false, ↓reduceDIte,
        hpar' view h h', hlen, hsh]
    · have h' : ¬ Dafny.IMap.Mem st'.extra view := fun e => h ((hmem view).1 e)
      simp only [honestLeaderMeasure, h, h', not_false_eq_true, ↓reduceDIte]

theorem nodesOverNat_get_at (nodes : List (Option Node)) (id : Nat)
    (view : View) (hs : nodes[id]!.isSome = true)
    (hm : Dafny.IMap.Mem nodes[id]!.get! view) :
    (ProofBuilder.nodesOverNat nodes view)[id]! =
      some ((nodes[id]!.get! view).get!) := by
  rw [nodesOverNat_bang]
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  rw [hn] at hm ⊢
  simp only [Option.get!_some] at hm ⊢
  simp only [hm, ↓reduceDIte, Dafny.IMap.get_eq n view hm, Option.get!_some]

theorem tickp_nodeTickOk {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (view : View) (hv : Dafny.IMap.Mem st.extra view)
    (htp : (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Tickp
        st) :
    AbstractLogView.TickOk (viewSt st view hv) := by
  simp only [childVertex, ProofBuilder.treeOverNatVertex,
    ProofBuilder.TreeOverNatQueryTickOk, AbstractLogView.spec] at htp
  exact htp view hv

theorem syncOk_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : TimingInvar st) (h3 : st.stable = true) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    (SyncOk st → SyncOk st') ∧
    ((match tr.base with | .global .tick => True | _ => False) ∧
      (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Tickp st →
        SyncOk st') := by
  dsimp only
  obtain ⟨_, hdel, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  have hglob := (stepState_nodes_cases pcall0 cparams crypto codec st tr qy).1
  have htime : (stepState pcall0 cparams crypto codec st tr qy).time ≤
      st.time + 1 := by
    rcases stepState_time pcall0 cparams crypto codec st tr qy with e | ⟨_, _, e⟩ <;>
      (unfold Time at *; omega)
  have htick : (match tr.base with | .global .tick => True | _ => False) ∧
      (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Tickp st →
      SyncOk (stepState pcall0 cparams crypto codec st tr qy) := by
    rintro ⟨hb, htp⟩ _ view id ⟨hid, hs, hm⟩
    have hn :
        (stepState pcall0 cparams crypto codec st tr qy).nodes = st.nodes := by
      apply hglob
      revert hb
      rcases tr.base with g | _ <;> simp
    rw [hn] at hid hs hm ⊢
    rw [hdel]
    have hv : Dafny.IMap.Mem st.extra view := h1.1 view
    have ht :=
        (tickp_nodeTickOk pcall0 cparams crypto codec st view hv htp).2.2 h3 id
    dsimp only [viewSt] at ht
    rw [AbstractLogView.nodeTickOk_iff] at ht
    dsimp only at ht
    simp only [nodesOverNat_get_at st.nodes id view hs hm] at ht
    have := (ht ⟨by simpa [ProofBuilder.nodesOverNat] using hid, rfl⟩).1
    simp only [Option.get!_some] at this
    unfold Time at *
    omega
  refine ⟨fun hsy => ?_, htick⟩
  rcases stepState_time pcall0 cparams crypto codec st tr
      qy with e | ⟨hb, htp, _⟩
  · intro _ view id ⟨hid, hs', hm⟩
    have hid0 : id < st.nodes.length := hlen ▸ hid
    have hs0 : st.nodes[id]!.isSome = true := (hsome id hid0) ▸ hs'
    obtain ⟨_, _, hv, hm0, _, hf⟩ :=
      timing_node_step_facts pcall0 cparams crypto codec st tr qy id view
        h1 h2 ⟨hid0, hs0⟩
    have h0 := hsy h3 view id ⟨hid0, hs0, hm0⟩
    have h4 := hf.2.2.2.1
    rw [e, hdel]
    unfold Time at *
    omega
  · exact htick ⟨by rw [hb]; trivial, htp⟩

theorem nextExtra_vstable_keep {Pr Msg Nonce : Type}
    (pcall : Codec.Bytes Msg → AbstractLogView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Msg)
    (st : AbstractLogView.State Pr) (tr : AbstractLogView.Transition Pr Nonce)
    (hv : st.extra.vstable = true) (hs : st.stable = true) :
    (AbstractLogView.nextExtra (pcall codec) crypto codec st tr).vstable =
        true := by
  show decide _ = true
  rw [decide_eq_true_eq]
  exact Or.inl ⟨hv, Or.inl hs⟩

theorem view_vstable_monotone {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h1 : InvarAt st)

    (h9 : st.stable = true)
    (h10 : Dafny.IMap.Mem st.extra view) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    ∃ h' : Dafny.IMap.Mem st'.extra view,
      (Dafny.IMap.get st.extra view h10).vstable = true →
        (Dafny.IMap.get st'.extra view h').vstable = true := by
  intro st'
  obtain ⟨h, h', _, hcases, _⟩ :=
      view_extra_step pcall0 cparams crypto codec st tr qy view h1
  refine ⟨h', fun hv => ?_⟩
  rcases hcases with e | e
  · rw [e]; exact hv
  rw [e]
  have hshape := viewTr_shape pcall0 cparams crypto codec st tr qy view
  have hn := nodesOverNat_honest st h1.2.1 view
  have hv' : (viewSt st view h).extra.vstable = true := hv
  rw [AbstractLogView.nextBase_old]
  obtain ⟨hs1, hs2, _⟩ := hshape
  revert hs1 hs2
  rcases hb : tr.base with g | ⟨d, c, l⟩ <;>
    rcases hk : (viewTr pcall0 cparams crypto codec st tr qy
                                view).base with g' | ⟨d', c', l'⟩
  · intros
    simp only [↓reduceIte]
    exact nextExtra_vstable_keep _ _ _ _ _ hv' h9
  · intro hs1 _
    simp only at hs1
    cases hs1
  · intros
    simp only [↓reduceIte]
    exact nextExtra_vstable_keep _ _ _ _ _ hv' h9
  · intro _ hs2
    simp only at hs2
    subst hs2
    by_cases hd : d' < st.nodes.length ∧ st.nodes[d']!.isSome = true
    · have hd' : d' < (viewSt st view h).nodes.length ∧
          (viewSt st view h).nodes[d']!.isSome = true := by
        refine ⟨?_, ?_⟩
        · show d' < (ProofBuilder.nodesOverNat st.nodes view).length
          rw [(hn d').1]; exact hd.1
        · show (ProofBuilder.nodesOverNat st.nodes view)[d']!.isSome = true
          rw [(hn d').2 hd.1]; exact hd.2
      simp only [hd']
      exact nextExtra_vstable_keep _ _ _ _ _ hv' h9
    · have hd' : ¬ (d' < (viewSt st view h).nodes.length ∧
          (viewSt st view h).nodes[d']!.isSome = true) := by
        rintro ⟨a, b⟩
        have a' : d' < st.nodes.length := by
          have : d' < (ProofBuilder.nodesOverNat st.nodes view).length := a
          rwa [(hn d').1] at this
        apply hd ⟨a', ?_⟩
        have : (ProofBuilder.nodesOverNat st.nodes view)[d']!.isSome = true := b
        rwa [(hn d').2 a'] at this
      simp only [hd', not_false_eq_true, ↓reduceIte]
      exact hv'

theorem someNodeStarted_of_node (nodes : List (Option Node)) (view : View)
    (id : NodeID) (hid : id < nodes.length)
    (hs : nodes[id]!.isSome = true) (hm : Dafny.IMap.Mem nodes[id]!.get! view)
    (hv : (nodes[id]!.get! view).get!.vcproof.isSome = true) :
    AbstractLogView.SomeNodeStarted (ProofBuilder.nodesOverNat nodes view) := by
  refine (AbstractLogView.someNodeStarted_iff _).2
      ⟨id, by simpa [ProofBuilder.nodesOverNat] using hid, ?_⟩
  rw [nodesOverNat_get_at nodes id view hs hm]
  exact ⟨rfl, hv⟩

theorem cview_started {P : Type} (st : State P) (cview : View)
    (h1 : InvarAt st) (h2 : ExistsDormantView st.nodes)
    (h3 : firstDormantView st = cview + 1) : AbstractLogView.SomeNodeStarted
      (ProofBuilder.nodesOverNat st.nodes cview) := by
  obtain ⟨hd, hleast⟩ := firstDormantView_spec st h2
  rw [h3] at hd hleast
  have hnd := hleast cview (Nat.lt_succ_self _)
  simp only [DormantView, not_forall] at hnd
  obtain ⟨v', hv', hns⟩ := hnd
  have hv'' : v' = cview := by
    by_contra hne
    exact hns (hd v' (by unfold View at *; omega))
  subst hv''
  simp only [NoNodesStartedView, NodeDormantInView, not_forall] at hns
  obtain ⟨id, ⟨hid, hs, hm⟩, hvc⟩ := hns
  refine someNodeStarted_of_node st.nodes v' id hid hs hm ?_
  cases e : (st.nodes[id]!.get! v').get!.vcproof
  · rw [e] at hvc; exact absurd rfl hvc
  · rfl

theorem majority_started {P : Type} (st : State P)
    (view : View) (h1 : InvarAt st) (h2 : TimingInvar st)
    (h3 : AbstractLogView.MajorityViewChangeSent
        (ProofBuilder.nodesOverNat st.nodes view)) :
    AbstractLogView.SomeNodeStarted
      (ProofBuilder.nodesOverNat st.nodes view) := by
  obtain ⟨k, hk, hs, hm, hv⟩ :=
      exists_voteAt st view (majority_has_vote st view h3)
  exact someNodeStarted_of_node st.nodes view k hk hs hm
      (h2.2.1 k view ⟨hk, hs, hm, hv⟩)

theorem viewSynchronized_fresh {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (dview : View) (h1 : InvarAt st) (h2 : TimingInvar st)
    (h3 : DormantView st.nodes dview) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    ∃ h' : Dafny.IMap.Mem st'.extra dview,
      (∀ id : NodeID, id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true →
        Dafny.IMap.Mem st'.nodes[id]!.get! dview ∧
        ¬ (st'.nodes[id]!.get! dview).get!.vcsent = true) ∧
      ¬ AbstractLogView.MajorityViewChangeSent
        (ProofBuilder.nodesOverNat st'.nodes dview) ∧
      ViewSynchronized st' dview h' := by
  dsimp only
  obtain ⟨_, _, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  have h' := (stepState_extra_mem pcall0 cparams crypto codec st tr qy dview).2
      (h1.1 dview)
  obtain ⟨hnode, hnex⟩ := dormantView_no_votes st dview h1 h2 h3
  have hper : ∀ id : NodeID,
      id < (stepState pcall0 cparams crypto codec st tr qy).nodes.length ∧
      (stepState pcall0 cparams crypto codec st tr qy).nodes[id]!.isSome =
        true →
      Dafny.IMap.Mem
        (stepState pcall0 cparams crypto codec st tr qy).nodes[id]!.get! dview ∧
      ¬ ((stepState pcall0 cparams crypto codec st tr qy).nodes[id]!.get!
        dview).get!.vcsent = true := by
    rintro id ⟨hid, hs⟩
    have hid0 : id < st.nodes.length := hlen ▸ hid
    have hs0 : st.nodes[id]!.isSome = true := (hsome id hid0) ▸ hs
    obtain ⟨_, _, _, _, hm', hf⟩ :=
      timing_node_step_facts pcall0 cparams crypto codec st tr qy id dview
        h1 h2 ⟨hid0, hs0⟩
    obtain ⟨_, hnv, hnp, _⟩ := hnode id ⟨hid0, hs0⟩
    refine ⟨hm', fun hv' => ?_⟩
    rcases (hf.2.2.1 ⟨hv', hnv⟩).2 with ⟨hp, _⟩ | hex
    · rw [Option.isNone_iff_eq_none] at hnp; rw [hnp] at hp; cases hp
    · exact hnex hex
  have hnm : ¬ AbstractLogView.MajorityViewChangeSent
      (ProofBuilder.nodesOverNat
          (stepState pcall0 cparams crypto codec st tr qy).nodes dview) := by
    intro hmaj
    obtain ⟨k, hk, hks, _, hkv⟩ :=
        exists_voteAt _ dview (majority_has_vote _ dview hmaj)
    exact (hper k ⟨hk, hks⟩).2 hkv
  exact ⟨h', hper, hnm, fun _ => hnm⟩

theorem nextExtra_vdeadline_some {Pr Msg Nonce : Type}
    (pcall : Codec.Bytes Msg → AbstractLogView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Msg)
    (stk : AbstractLogView.State Pr) (trk : AbstractLogView.Transition Pr Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : trk.base = .local_ dest ctx l)
    (hd : dest < stk.nodes.length ∧ stk.nodes[dest]!.isSome = true)
    (hstab : stk.stable = true) (hv : stk.extra.vstable = true)
    (hsync : stk.extra.vdeadline.isNone = true →
      ¬ AbstractLogView.MajorityViewChangeSent stk.nodes)
    (hnv : ¬ AbstractLogView.AllNewViewDelivered (stk.nodes.set dest
      (some (AbstractLogView.nextNodeLocal (pcall codec) crypto codec stk trk
          dest stk.nodes[dest]!.get!))))
    (hmaj : AbstractLogView.MajorityViewChangeSent (stk.nodes.set dest (some
        (AbstractLogView.nextNodeLocal (pcall codec) crypto codec stk trk dest
        stk.nodes[dest]!.get!)))) :
    (AbstractLogView.nextExtra (pcall codec) crypto codec stk
        trk).vdeadline.isSome = true := by
  have hvs := nextExtra_vstable_keep pcall crypto codec stk trk hv hstab
  revert hvs
  unfold AbstractLogView.nextExtra
  simp only [hloc]
  unfold AbstractLogView.nextViewDeadline
  simp only [ifHonest_eq_ite_get!, hloc, hd, hstab,
    and_self, ↓reduceIte, hnv, hmaj]
  intro _
  simp only [hv, true_or, true_and, and_true, decide_true]
  by_cases hm : AbstractLogView.MajorityViewChangeSent stk.nodes
  · have hsome : stk.extra.vdeadline.isSome = true := by
      by_contra hn
      exact hsync (by simpa using hn) hm
    simp only [hm, hsome, and_self, ↓reduceIte, Option.isSome_some]
  · simp only [hm, false_and, ↓reduceIte, not_false_eq_true, Option.isSome_some]

theorem viewSt_honest_iff {P : Type} (st : State P) (h1 : InvarAt st)
    (view : View) (h : Dafny.IMap.Mem st.extra view)
    (d : Nat) : (d < (viewSt st view h).nodes.length ∧
        (viewSt st view h).nodes[d]!.isSome = true) ↔
    (d < st.nodes.length ∧ st.nodes[d]!.isSome = true) := by
  have hn := nodesOverNat_honest st h1.2.1 view d
  show (d < (ProofBuilder.nodesOverNat st.nodes view).length ∧
    (ProofBuilder.nodesOverNat st.nodes view)[d]!.isSome = true) ↔ _
  rw [hn.1]
  constructor
  · rintro ⟨a, b⟩; exact ⟨a, by rw [← hn.2 a]; exact b⟩
  · rintro ⟨a, b⟩; exact ⟨a, by rw [hn.2 a]; exact b⟩

theorem nodesOverNat_frozen {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h1 : InvarAt st) (hfr : ∀ id : NodeID, id < st.nodes.length ∧
      st.nodes[id]!.isSome = true →
      ¬ (match (viewTr pcall0 cparams crypto codec st tr qy view).base with
         | .local_ dest _ _ => dest = id | .global _ => False)) :
    ProofBuilder.nodesOverNat
      (stepState pcall0 cparams crypto codec st tr qy).nodes view =
      ProofBuilder.nodesOverNat st.nodes view := by
  obtain ⟨_, _, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  apply List.ext_getElem
  · simp [ProofBuilder.nodesOverNat, hlen]
  · intro i hi hi'
    have hil :
        i < st.nodes.length := by simpa [ProofBuilder.nodesOverNat] using hi'
    rw [← getElem!_pos _ i hi, ← getElem!_pos _ i hi']
    by_cases hs : st.nodes[i]!.isSome = true
    · obtain ⟨_, _, hs', hm, hm', hne, _⟩ :=
        view_node_step pcall0 cparams crypto codec st tr qy i view h1 ⟨hil, hs⟩
      rw [nodesOverNat_get_at _ i view hs' hm',
        nodesOverNat_get_at _ i view hs hm, hne (hfr i ⟨hil, hs⟩)]
    · have hs' :
          ¬ (stepState pcall0 cparams crypto codec st tr qy).nodes[i]!.isSome =
          true := by rw [hsome i hil]; exact hs
      rw [nodesOverNat_bang, nodesOverNat_bang]
      rcases e : st.nodes[i]! with _ | m
      · rcases e' : (stepState pcall0 cparams crypto codec st tr
            qy).nodes[i]! with _ | m'
        · rfl
        · rw [e'] at hs'; exact absurd rfl hs'
      · rw [e] at hs; exact absurd rfl hs

theorem view_vdeadline_frozen {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h1 : InvarAt st)
    (hg : match (viewTr pcall0 cparams crypto codec st tr qy view).base with
      | .local_ d _ _ => ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome = true)
      | .global _ => True)
    (h : Dafny.IMap.Mem st.extra view)
    (h' : Dafny.IMap.Mem (stepState pcall0 cparams crypto codec st tr qy).extra
        view) :
    (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra view
      h').vdeadline = (Dafny.IMap.get st.extra view h).vdeadline := by
  obtain ⟨_, _, _, hcases, _⟩ :=
      view_extra_step pcall0 cparams crypto codec st tr qy view h1
  rcases hcases with e | e
  · rw [e]
  · rw [e]
    revert hg
    rcases hk : (viewTr pcall0 cparams crypto codec st tr qy
        view).base with g | ⟨d, c, l⟩
    · intro _
      exact nextExtra_vdeadline _ _ _ _ _ g hk
    · intro hg
      have hg' := mt (viewSt_honest_iff st h1 view h d).1 hg
      rw [AbstractLogView.nextBase_old]
      simp only [hk, hg', not_false_eq_true, ↓reduceIte]
      rfl

theorem viewSynchronized_stable {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (cview : View) (h1 : InvarAt st) (h10 : st.stable = true)
    (h11 : ChangeInvar (stepState pcall0 cparams crypto codec st tr qy))
    (h12 : Dafny.IMap.Mem st.extra cview)
    (h13 : (Dafny.IMap.get st.extra cview h12).vstable = true)
    (h14 : ViewSynchronized st cview h12)
    (h15 : DormantView (stepState pcall0 cparams crypto codec st tr qy).nodes
        (cview + 1)) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    ∃ h' : Dafny.IMap.Mem st'.extra cview, ViewSynchronized st' cview h' := by
  dsimp only
  obtain ⟨h, h', _, _, hlocal⟩ :=
      view_extra_step pcall0 cparams crypto codec st tr qy cview h1
  refine ⟨h', ?_⟩
  have hsync : ViewSynchronized st cview h := h14
  obtain ⟨hs1, hs2, _⟩ :=
      viewTr_shape pcall0 cparams crypto codec st tr qy cview
  have hfrozen :
      (match (viewTr pcall0 cparams crypto codec st tr qy cview).base with
      | .local_ d _ _ => ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome = true)
      | .global _ => True) →
      ViewSynchronized (stepState pcall0 cparams crypto codec st tr qy) cview
          h' := by
    intro hg
    have hv := view_vdeadline_frozen pcall0 cparams crypto codec st tr qy
        cview h1 hg h h'
    have hn :=
        nodesOverNat_frozen pcall0 cparams crypto codec st tr qy cview h1 (by
      intro id hid
      revert hg
      rcases (viewTr pcall0 cparams crypto codec st tr qy
          cview).base with g | ⟨d, c, l⟩
      · intro _ hf; exact hf
      · intro hg he; simp only at he; subst he; exact hg hid)
    unfold ViewSynchronized
    rw [hv, hn]
    exact hsync
  rcases hk : (viewTr pcall0 cparams crypto codec st tr qy
      cview).base with g | ⟨d, c, l⟩
  · exact hfrozen (by rw [hk]; trivial)
  rcases hb : tr.base with g | ⟨dest, ctx, lab⟩
  · rw [hb] at hs1; simp only at hs1; rw [hk] at hs1; cases hs1
  rw [hb, hk] at hs2
  simp only at hs2
  subst hs2
  by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome = true
  swap
  · exact hfrozen (by rw [hk]; exact hd)
  have hne := hlocal ⟨by rw [hb]; trivial, by rw [hk]; simp⟩
  have hna := view_nodes_after pcall0 cparams crypto codec st tr qy cview h1
    (by rw [hb]; exact hd) (by simp only [hk])
  simp only [hb] at hna
  obtain ⟨_, _, _, hna⟩ := hna
  have hdk := (viewSt_honest_iff st h1 cview h d).2 hd
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hd.2
  have hmn : Dafny.IMap.Mem n cview := by
    have := h1.2.1 d cview hd; rwa [hn] at this
  have hget : (viewSt st cview h).nodes[d]!.get! =
      (st.nodes[d]!.get! cview).get! := by
    show (ProofBuilder.nodesOverNat st.nodes cview)[d]!.get! = _
    rw [nodesOverNat_get_at st.nodes d cview hd.2 (by rw [hn]; exact hmn)]
    rfl
  intro hvd hmaj
  rw [hna, ← hget] at hmaj
  have hnv :
      ¬ AbstractLogView.AllNewViewDelivered ((viewSt st cview h).nodes.set d
      (some (AbstractLogView.nextNodeLocal
        (pcall0 (JoinProgram.codecAt codec cview)) crypto
        (JoinProgram.codecAt codec cview)
        (viewSt st cview h) (viewTr pcall0 cparams crypto codec st tr qy cview)
          d
        (viewSt st cview h).nodes[d]!.get!))) := by
    rw [hget, ← hna]
    intro hall
    obtain ⟨hS', hN', _, _⟩ :=
        (stepState_facts pcall0 cparams crypto codec st tr qy h1).1
    obtain ⟨_, _, hlen, hsome⟩ :=
        stepState_nodes pcall0 cparams crypto codec st tr qy
    have hd' :
        d < (stepState pcall0 cparams crypto codec st tr qy).nodes.length ∧
        (stepState pcall0 cparams crypto codec st tr qy).nodes[d]!.isSome =
          true :=
      ⟨by rw [hlen]; exact hd.1, by rw [hsome d hd.1]; exact hd.2⟩
    have hm0 := hN' d cview hd'
    have hm1 := hN' d (cview + 1) hd'
    have hr := (AbstractLogView.allNewViewDelivered_iff _).1 hall d
      ⟨by simpa [ProofBuilder.nodesOverNat] using hd'.1,
      by rw [nodesOverNat_get_at _ d cview hd'.2 hm0]; rfl⟩
    rw [nodesOverNat_get_at _ d cview hd'.2 hm0] at hr
    have hst := h11.1 d cview ⟨hd'.1, hd'.2, hm0, hm1, hr⟩
    have hdor := h15 (cview + 1) (le_refl _) d ⟨hd'.1, hd'.2, hm1⟩
    rw [Option.isNone_iff_eq_none] at hdor
    rw [hdor] at hst
    cases hst
  have hsome :=
    nextExtra_vdeadline_some pcall0 crypto (JoinProgram.codecAt codec cview)
    (viewSt st cview h) (viewTr pcall0 cparams crypto codec st tr qy cview) d c
      l hk hdk h10 h13
    (fun hn hm => hsync hn hm) hnv hmaj
  rw [hne] at hvd
  rw [AbstractLogView.nextBase_old] at hvd
  simp only [hk, hdk, and_self, not_true_eq_false, ↓reduceIte] at hvd
  rw [Option.isNone_iff_eq_none] at hvd
  rw [hvd] at hsome
  cases hsome

theorem viewSt_node_get {P : Type} (st : State P) (h1 : InvarAt st)
    (view : View) (h : Dafny.IMap.Mem st.extra view)
    (id : Nat) (hid : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    (viewSt st view h).nodes[id]! = some ((st.nodes[id]!.get! view).get!) :=
  nodesOverNat_get_at st.nodes id view hid.2 (h1.2.1 id view hid)

theorem terminate_fair_at {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (cview : View) (id : NodeID) (h1 : InvarAt st)

    (h8 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base qy)
    (h9 : st.stable = true)
    (h10 : Dafny.IMap.Mem st.extra cview)
    (h11 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h12 : Dafny.IMap.Mem st.nodes[id]!.get! cview ∧
      ¬ (st.nodes[id]!.get! cview).get!.nvrecv = true)
    (h13 : AbstractLogView.SomeNodeStarted
        (ProofBuilder.nodesOverNat st.nodes cview))
    (h14 : let trk := viewTr pcall0 cparams crypto codec st tr qy cview
           let codeck := JoinProgram.codecAt codec cview
           AbstractLogView.FairHelper (pcall0 codeck) crypto codeck
             (.terminateF id) (viewSt st cview h10) trk) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    let trk := viewTr pcall0 cparams crypto codec st tr qy cview
    (match tr.base with | .local_ dest _ (.message _ _ _ _) => dest =
                         id | _ => False) ∧
    qy.isSome = true ∧
    (match trk.base with | .local_ dest _ (.message _ _ _ _) => dest =
                          id | _ => False) ∧
    id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
    Dafny.IMap.Mem st'.nodes[id]!.get! cview ∧
    (st'.nodes[id]!.get! cview).get!.nvrecv = true := by
  dsimp only at h14 ⊢
  have hget := viewSt_node_get st h1 cview h10 id h11
  have hidk := (viewSt_honest_iff st h1 cview h10 id).2 h11
  simp only [AbstractLogView.fairHelper_old] at h14
  have hc := h14 ⟨hidk.1, hidk.2, by rw [hget]; exact h12.2, h13, h9⟩
  obtain ⟨hs1, hs2, _⟩ :=
      viewTr_shape pcall0 cparams crypto codec st tr qy cview
  revert hc
  rcases hk : (viewTr pcall0 cparams crypto codec st tr qy
      cview).base with g | ⟨d, c, l⟩
  · intro hc; exact hc.elim
  rintro ⟨hl, hd, hnvr⟩
  subst hd
  rcases hb : tr.base with g | ⟨dest, ctx, lab⟩
  · rw [hb] at hs1; simp only at hs1; rw [hk] at hs1; cases hs1
  rw [hb, hk] at hs2
  simp only at hs2
  subst hs2
  have hq : qy.isSome = true := h8.1.1 (by rw [hb]; exact h11)
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
  obtain ⟨created, src, msg, presigs, ov, hlab, _, _, hk'⟩ :=
    viewTr_message pcall0 cparams crypto codec st tr q cview d ctx lab hb h11
      (by rw [hk]; revert hl; cases l <;> simp)
  subst hlab
  obtain ⟨_, hlen', hs', _, hm', _, hloc⟩ :=
    view_node_step pcall0 cparams crypto codec st tr (some q) d cview h1 h11
  have hn' := hloc (by rw [hk])
  have hf :=
    (view_node_local_facts pcall0 crypto (JoinProgram.codecAt codec cview)
    (viewSt st cview h10)
      (viewTr pcall0 cparams crypto codec st tr (some q) cview) d
    (st.nodes[d]!.get! cview).get! (by rw [hk])
      ⟨hidk.1, hget⟩).2.2.2.2.2.2.2.2.2.2
  rw [hk] at hf
  simp only at hf
  refine ⟨rfl, rfl, ?_, hlen', hs', hm', ?_⟩
  · rw [hk] at hk'
    injection hk' with _ _ hl'
    subst hl'
    rfl
  · rw [hn', hf]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inr hnvr

theorem terminate_fair_advances {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (cview : View) (id : NodeID) (h1 : InvarAt st)

    (h8 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base qy)
    (h9 : TimingInvar st)
    (h10 : ChangeInvar st)
    (h11 : st.stable = true)
    (h12 : ExistsDormantView st.nodes)
    (h13 : firstDormantView st = cview + 1)
    (h14 : ChangeInvar (stepState pcall0 cparams crypto codec st tr qy))
    (h15 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h16 : Dafny.IMap.Mem st.extra cview)
    (h17 : let trk := viewTr pcall0 cparams crypto codec st tr qy cview
           let codeck := JoinProgram.codecAt codec cview
           AbstractLogView.FairHelper (pcall0 codeck) crypto codeck
             (.terminateF id) (viewSt st cview h16) trk) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    ExistsDormantView st'.nodes ∧
    firstDormantView st' = cview + 2 ∧
    (match tr.base with | .local_ dest _ _ => dest = id | .global _ => False) :=
      by
  dsimp only
  obtain ⟨hdd, _⟩ := firstDormantView_spec st h12
  rw [h13] at hdd
  obtain ⟨hnode, _⟩ := dormantView_no_votes st (cview + 1) h1 h9 hdd
  have hm0 := h1.2.1 id cview h15
  have hm1 := h1.2.1 id (cview + 1) h15
  have hnv : ¬ (st.nodes[id]!.get! cview).get!.nvrecv = true := by
    intro hr
    have := h10.1 id cview ⟨h15.1, h15.2, hm0, hm1, hr⟩
    have hp := (hnode id h15).2.2.1
    rw [Option.isNone_iff_eq_none] at hp
    rw [hp] at this; cases this
  have hst := cview_started st cview h1 h12 h13
  obtain ⟨hb, _, _, hlen', hs', hm', hr'⟩ :=
    terminate_fair_at pcall0 cparams crypto codec st tr qy cview id h1 h8 h11
      h16 h15 ⟨hm0, hnv⟩ hst h17
  have hN' := (stepState_facts pcall0 cparams crypto codec st tr qy h1).1.2.1
  have hm1' := hN' id (cview + 1) ⟨hlen', hs'⟩
  have hp' := h14.1 id cview ⟨hlen', hs', hm', hm1', hr'⟩
  obtain ⟨hex, _, _, hiff⟩ :=
      next_firstDormantView pcall0 cparams crypto codec st tr qy h1 h9 h12 h14
  rw [h13] at hiff
  refine ⟨hex, hiff.2 ?_, ?_⟩
  · intro hd
    have := hd (cview + 1) (le_refl _) id ⟨hlen', hs', hm1'⟩
    rw [Option.isNone_iff_eq_none] at this
    rw [this] at hp'; cases hp'
  · revert hb
    rcases tr.base with g | ⟨d, c, l⟩
    · exact fun h => h
    · cases l <;> simp

theorem pending_fair_proposes {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (cview : View) (h1 : InvarAt st)

    (h8 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base qy)
    (h9 : TimingInvar st)
    (h10 : AllCertsPinned st)
    (h11 : st.stable = true)
    (h12 : Pending st cview)
    (h13 : match tr.base with
           | .local_ dest ctx _ =>
             dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true →
               (ctx.request ()).isSome = true
           | .global _ => True)
    (hc : Dafny.IMap.Mem st.extra cview)
    (hp : Dafny.IMap.Mem st.extra (cview - 1))
    (h14 : let pview : View := cview - 1
           let leader := viewLeader st cview hc
           let trp := viewTr pcall0 cparams crypto codec st tr qy pview
           let codecp := JoinProgram.codecAt codec pview
           AbstractLogView.FairHelper (pcall0 codecp) crypto codecp
             (.terminateF leader) (viewSt st pview hp) trp) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    ∃ h' : Dafny.IMap.Mem st'.extra cview,
        (Dafny.IMap.get st'.extra cview h').send.isSome = true := by
  dsimp only at h14 ⊢
  obtain ⟨hge, _, _, hl, hls, hm, hnv, hsend, _, _, hvd, _⟩ := h12
  have hmaj := (h9.2.2.2.2 (cview - 1) hp hvd).2.2
  have hst := majority_started st (cview - 1) h1 h9 hmaj
  obtain ⟨_, _, _, hlen', hs', hm', hr'⟩ :=
    terminate_fair_at pcall0 cparams crypto codec st tr qy (cview - 1)
      (viewLeader st cview hc) h1 h8 h11 hp ⟨hl, hls⟩ ⟨hm, hnv⟩ hst h14
  exact leader_receive_proposes pcall0 cparams crypto codec st tr qy
    cview h1 h10 hge hc ⟨hl, hls, hm, hsend, hnv⟩ ⟨hlen', hs', hm', hr'⟩ h13 h8

theorem nextSend_honest {Pr Nonce : Type}
    (stk : AbstractLogView.State Pr) (trk : AbstractLogView.Transition Pr Nonce)
    (hsend : stk.extra.send.isNone = true)
    (hlead : AbstractLogView.LeaderOk stk)
    (hs : (AbstractLogView.nextSend stk trk).isSome = true) :
    AbstractLogView.HonestSendTransitionOk stk trk ∧
    (AbstractLogView.nextSend stk trk).get!.2.isSome = true := by
  have hns : ¬ stk.extra.send.isSome = true := by
    rw [Option.isNone_iff_eq_none] at hsend; simp [hsend]
  have hmal : ¬ AbstractLogView.MaliciousSendTransitionOk stk trk := by
    rw [AbstractLogView.maliciousSendTransitionOk_old]
    rcases trk.base with _ | ⟨_, _, _⟩
    · exact id
    · exact fun h => h.2.1 hlead
  revert hs
  unfold AbstractLogView.nextSend
  simp only [hns, Bool.false_eq_true, ↓reduceIte, hmal]
  by_cases hh : AbstractLogView.HonestSendTransitionOk stk trk
  · simp only [hh, ↓reduceIte, true_and]
    intro _
    have hh' := hh
    rw [AbstractLogView.honestSendTransitionOk_old] at hh'
    revert hh'
    rcases trk.base with _ | ⟨_, ctx, _⟩
    · exact False.elim
    · intro hh'
      obtain ⟨_, _, _, _, _, _, hS, _⟩ := hh'
      revert hS
      rcases hr : ctx.interrupt () with _ | _ | _
      all_goals first | exact False.elim | (intro _; simp only [hr]; rfl)
  · simp only [hh, ↓reduceIte]
    intro hs
    rw [Option.isNone_iff_eq_none] at hsend
    rw [hsend] at hs; cases hs

theorem nextExtra_proposal_flags {Pr Msg Nonce : Type}
    (pcall : Codec.Bytes Msg → AbstractLogView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Msg)
    (stk : AbstractLogView.State Pr) (trk : AbstractLogView.Transition Pr Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : trk.base = .local_ dest ctx l)
    (hstab : stk.stable = true) (hcs : stk.extra.cstable = true)
    (hnv : dest < stk.nodes.length ∧ stk.nodes[dest]!.isSome = true →
      ¬ stk.nodes[dest]!.get!.vcsent = true)
    (hsend : stk.extra.send.isNone = true)
    (hsend' : (AbstractLogView.nextSend stk trk).isSome = true ∧
      (AbstractLogView.nextSend stk trk).get!.2.isSome = true)
    (hdel : AbstractLogView.DelayOk stk.delay (ProtocolDefinitions.duration
      stk.extra.params.duration0 stk.nodes.length stk.extra.params.view))
    (hsync : AbstractLogView.NodesSynchronized stk.time stk.delay stk.nodes) :
    (AbstractLogView.nextExtra (pcall codec) crypto codec stk trk).committing =
      true ∧
    (AbstractLogView.nextExtra (pcall codec) crypto codec stk trk).cstable =
      true ∧ (AbstractLogView.nextExtra (pcall codec) crypto codec stk
        trk).sentry.isSome = true := by
  have hcst :
      (AbstractLogView.nextExtra (pcall codec) crypto codec stk trk).cstable =
      true := by
    unfold AbstractLogView.nextExtra
    simp only [forall_honestNode_iff_get!, hloc, hcs, hstab,
      true_and, true_or, decide_true]
    rw [iteT hnv]
  refine ⟨?_, hcst, ?_⟩
  · unfold AbstractLogView.nextExtra
    simp only [hloc]
    simp only [forall_honestNode_iff_get!, hstab, hcs, hsend,
      hsend', hdel, hsync, and_self, true_and, true_or, decide_true, iteT hnv]
  · rw [(nextExtra_send _ _ _ _ _).2.2, iteT hsend'.1]
    rfl

theorem proposal_enters_region {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (cview : View) (h1 : InvarAt st)

    (h9 : TimingInvar st)
    (h10 : st.stable = true)
    (h11 : Dafny.IMap.Mem st.extra cview)
    (h12 : ViewLeaderOkAt st cview h11)
    (h13 : (Dafny.IMap.get st.extra cview h11).send.isNone = true)
    (h14 : (Dafny.IMap.get st.extra cview h11).cstable = true)
    (h15 : AbstractLogView.DelayOk st.delay (viewDuration st cview h11))
    (h16 : TimersSafe st cview h11)
    (h17 : AbstractLogView.NodesSynchronized st.time st.delay
      (ProofBuilder.nodesOverNat st.nodes cview))
    (h18 : let st' := stepState pcall0 cparams crypto codec st tr qy
           ∃ h' : Dafny.IMap.Mem st'.extra cview,
             (Dafny.IMap.get st'.extra cview h').send.isSome = true) :
    RegionAt (stepState pcall0 cparams crypto codec st tr qy) cview := by
  dsimp only at h18
  obtain ⟨h, h', _, hcases, _⟩ :=
      view_extra_step pcall0 cparams crypto codec st tr qy cview h1
  obtain ⟨_, hs'⟩ := h18
  have hsend' :
      (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
      cview h').send.isSome = true := hs'
  have hsend : (viewSt st cview h).extra.send.isNone = true := h13
  have hns : ¬ (viewSt st cview h).extra.send.isSome = true := by
    rw [Option.isNone_iff_eq_none] at hsend; simp [hsend]
  have hlead : AbstractLogView.LeaderOk (viewSt st cview h) :=
    (leaderOk_projection st h1.2.1 cview h (viewSt st cview h) rfl rfl).2 h12
  have hlen : (viewSt st cview h).nodes.length = st.nodes.length :=
      (nodesOverNat_honest st h1.2.1 cview 0).1
  rcases hcases with e | e
  · rw [e] at hsend'; exact absurd hsend' hns
  obtain ⟨hs1, _⟩ := viewTr_shape pcall0 cparams crypto codec st tr qy cview
  revert e hs1
  rw [AbstractLogView.nextBase_old]
  rcases hk : (viewTr pcall0 cparams crypto codec st tr qy
      cview).base with g | ⟨d, c, l⟩
  ·
    intro e _
    simp only [↓reduceIte] at e
    rw [e, (nextExtra_send _ _ _ _ _).1] at hsend'
    have := (nextSend_honest _ _ hsend hlead hsend').1
    rw [AbstractLogView.honestSendTransitionOk_old] at this
    rw [hk] at this
    exact this.elim
  intro e hs1
  by_cases hdk : d < (viewSt st cview h).nodes.length ∧
      (viewSt st cview h).nodes[d]!.isSome = true
  swap
  · simp only [hdk, not_false_eq_true, ↓reduceIte] at e
    rw [e] at hsend'; exact absurd hsend' hns
  simp only [hdk, and_self, not_true_eq_false, ↓reduceIte] at e
  have hsend'' := hsend'
  rw [e, (nextExtra_send _ _ _ _ _).1] at hsend''
  have hhon := nextSend_honest _ _ hsend hlead hsend''
  have hd := (viewSt_honest_iff st h1 cview h d).1 hdk
  have hnv : ¬ (viewSt st cview h).nodes[d]!.get!.vcsent = true := by
    rw [viewSt_node_get st h1 cview h d hd]
    exact (timersSafe_no_votes st cview h1 h9 h11 h16 d hd).2
  have hdel : AbstractLogView.DelayOk (viewSt st cview h).delay
      (ProtocolDefinitions.duration
      (viewSt st cview h).extra.params.duration0
        (viewSt st cview h).nodes.length
      (viewSt st cview h).extra.params.view) := by
    rw [hlen]; exact h15
  obtain ⟨hcm, hcs, hse⟩ :=
    nextExtra_proposal_flags pcall0 crypto (JoinProgram.codecAt codec cview)
    (viewSt st cview h) (viewTr pcall0 cparams crypto codec st tr qy cview) d c
      l hk h10 h14 (fun _ => hnv) hsend
    ⟨hsend'', hhon.2⟩ hdel h17
  have hlocal :
      match tr.base with | .local_ _ _ _ => True | .global _ => False := by
    revert hs1
    rcases tr.base with g | _
    · intro hs1; simp only at hs1; cases hs1
    · intro _; trivial
  obtain ⟨_, hts⟩ := timersSafe_local_step pcall0 cparams crypto codec st tr qy
    cview h1 h9 hlocal h11 h16
  obtain ⟨_, hdelay, _, _⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  refine ⟨h', ⟨h', hsend', ?_, ?_, ?_⟩, ?_, ?_, hts⟩
  · rw [e, (nextExtra_send _ _ _ _ _).1]; exact hhon.2
  · rw [e]; exact hse
  · rw [e]; exact hcm
  · rw [e]; exact hcs
  · rw [viewDuration_step pcall0 cparams crypto codec st tr qy cview
        h11 h', hdelay]
    exact h15

theorem dormant_sync_timersSafe {P : Type} (st : State P) (view : View)
    (h1 : InvarAt st) (h2 : TimingInvar st) (h3 : st.stable = true)
    (h4 : SyncOk st) (h5 : Dafny.IMap.Mem st.extra view)
    (h6 : DormantView st.nodes view)
    (h7 : AbstractLogView.DelayOk st.delay (viewDuration st view h5)) :
    TimersSafe st view h5 ∧ AbstractLogView.NodesSynchronized st.time st.delay
      (ProofBuilder.nodesOverNat st.nodes view) := by
  obtain ⟨hnode, _⟩ := dormantView_no_votes st view h1 h2 h6
  have hd := h7
  unfold AbstractLogView.DelayOk AbstractLogView.delayLowerBound
    AbstractLogView.synchronizationTolerance at hd
  refine ⟨fun id ⟨hid, hs, hm⟩ => ?_,
    fun id => (AbstractLogView.nodeSynchronizedAt_iff _ _ _ _).2
      fun ⟨hid, hs⟩ => ?_⟩
  · have hsy := h4 h3 view id ⟨hid, hs, hm⟩
    have hp := (hnode id ⟨hid, hs⟩).2.2.1
    have hp' : ¬ (st.nodes[id]!.get! view).get!.vcproof.isSome = true := by
      rw [Option.isNone_iff_eq_none] at hp; rw [hp]; simp
    rw [iteF hp']
    unfold Time at *
    omega
  · have hid' :
        id < st.nodes.length := by simpa [ProofBuilder.nodesOverNat] using hid
    have hs0 : st.nodes[id]!.isSome = true := by
      rw [← (nodesOverNat_honest st h1.2.1 view id).2 hid']; exact hs
    have hm := h1.2.1 id view ⟨hid', hs0⟩
    have hsy := h4 h3 view id ⟨hid', hs0, hm⟩
    have hp := (hnode id ⟨hid', hs0⟩).2.2.1
    have hp' : ¬ (st.nodes[id]!.get! view).get!.vcproof.isSome = true := by
      rw [Option.isNone_iff_eq_none] at hp; rw [hp]; simp
    rw [nodesOverNat_get_at st.nodes id view hs0 hm, Option.get!_some, iteF hp']
    unfold AbstractLogView.synchronizationTolerance
    unfold Time at *
    omega

theorem nextExtra_vdeadline_keep {Pr Msg Nonce : Type}
    (pcall : Codec.Bytes Msg → AbstractLogView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Msg)
    (stk : AbstractLogView.State Pr) (trk : AbstractLogView.Transition Pr Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : trk.base = .local_ dest ctx l)
    (hd : dest < stk.nodes.length ∧ stk.nodes[dest]!.isSome = true)
    (hstab : stk.stable = true) (hv : stk.extra.vstable = true)
    (hm : AbstractLogView.MajorityViewChangeSent stk.nodes)
    (hvd : stk.extra.vdeadline.isSome = true)
    (hnv : ¬ AbstractLogView.AllNewViewDelivered (stk.nodes.set dest (some
        (AbstractLogView.nextNodeLocal (pcall codec) crypto codec stk trk dest
        stk.nodes[dest]!.get!)))) :
    (AbstractLogView.nextExtra (pcall codec) crypto codec stk
        trk).vdeadline.isSome = true := by
  unfold AbstractLogView.nextExtra
  simp only [hloc]
  unfold AbstractLogView.nextViewDeadline
  simp only [ifHonest_eq_ite_get!, hloc, hd, hstab, and_self, ↓reduceIte, hnv]
  simp only [hv, true_or, true_and, decide_true, hm, hvd, ↓reduceIte,
      Option.isSome_some]

theorem nextExtra_cstable_keep {Pr Msg Nonce : Type}
    (pcall : Codec.Bytes Msg → AbstractLogView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Msg)
    (stk : AbstractLogView.State Pr) (trk : AbstractLogView.Transition Pr Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : trk.base = .local_ dest ctx l)
    (hstab : stk.stable = true) (hcs : stk.extra.cstable = true)
    (hnv : dest < stk.nodes.length ∧ stk.nodes[dest]!.isSome = true →
      ¬ stk.nodes[dest]!.get!.vcsent = true) :
    (AbstractLogView.nextExtra (pcall codec) crypto codec stk trk).cstable =
      true := by
  unfold AbstractLogView.nextExtra
  simp only [forall_honestNode_iff_get!, hloc, hcs, hstab,
    true_and, true_or, decide_true]
  rw [iteT hnv]

theorem view_cstable_keep {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h1 : InvarAt st)

    (h9 : st.stable = true)
    (h : Dafny.IMap.Mem st.extra view)
    (hcs : (Dafny.IMap.get st.extra view h).cstable = true)
    (hnv : ∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
      ¬ (st.nodes[id]!.get! view).get!.vcsent = true)
    (h' : Dafny.IMap.Mem (stepState pcall0 cparams crypto codec st tr qy).extra
        view) :
    (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
      view h').cstable = true := by
  obtain ⟨_, _, _, hcases, _⟩ :=
      view_extra_step pcall0 cparams crypto codec st tr qy view h1
  rcases hcases with e | e
  · rw [e]; exact hcs
  rw [e]
  have hcs' : (viewSt st view h).extra.cstable = true := hcs
  rw [AbstractLogView.nextBase_old]
  rcases hk :
      (viewTr pcall0 cparams crypto codec st tr qy view).base with g | ⟨d, c, l⟩
  · simp only [↓reduceIte]
    unfold AbstractLogView.nextExtra
    simp only [hk]
    exact hcs'
  by_cases hdk : d < (viewSt st view h).nodes.length ∧
      (viewSt st view h).nodes[d]!.isSome = true
  · simp only [hdk, and_self, not_true_eq_false, ↓reduceIte]
    have hd := (viewSt_honest_iff st h1 view h d).1 hdk
    refine nextExtra_cstable_keep _ _ _ _ _ d c l hk h9 hcs' (fun _ => ?_)
    rw [viewSt_node_get st h1 view h d hd]
    exact hnv d hd
  · simp only [hdk, not_false_eq_true, ↓reduceIte]
    exact hcs'

theorem startedWitness (nodes : List (Option Node)) (v : View)
    (h1 : ¬ DormantView nodes v) (h2 : DormantView nodes (v + 1)) :
    ∃ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true ∧
      Dafny.IMap.Mem nodes[id]!.get! v ∧
        (nodes[id]!.get! v).get!.vcproof.isSome = true := by
  simp only [DormantView, not_forall] at h1
  obtain ⟨v', hv', hns⟩ := h1
  have hv'' : v' = v := by
    by_contra hne
    exact hns (h2 v' (by unfold View at *; omega))
  subst hv''
  simp only [NoNodesStartedView, NodeDormantInView, not_forall] at hns
  obtain ⟨id, ⟨hid, hs, hm⟩, hvc⟩ := hns
  refine ⟨id, hid, hs, hm, ?_⟩
  cases e : (nodes[id]!.get! v').get!.vcproof
  · rw [e] at hvc; exact absurd rfl hvc
  · rfl

theorem viewTr_local_at {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (id : NodeID)
    (hk : match (viewTr pcall0 cparams crypto codec st tr qy view).base with
      | .local_ dest _ _ => dest = id | .global _ => False) :
    match tr.base with | .local_ dest _ _ => id =
                        dest | .global _ => False := by
  obtain ⟨hs1, hs2, _⟩ := viewTr_shape pcall0 cparams crypto codec st tr qy view
  revert hk hs1 hs2
  rcases (viewTr pcall0 cparams crypto codec st tr qy view).base with g | ⟨d, c, l⟩ <;>
    rcases tr.base with g' | ⟨dest, ctx, lab⟩
  · intro hk _ _; exact hk
  · intro hk _ _; exact hk.elim
  · intro _ hs1 _; simp only at hs1; cases hs1
  · intro hk _ hs2; simp only at hs2 hk; rw [← hk, hs2]

theorem fresh_view_pending {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (cview : View) (h1 : InvarAt st) (h2 : ViewCertsConsistent pcall0 codec st)
    (h8 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base qy)
    (h9 : TimingInvar st)
    (h10 : ChangeInvar st)
    (h11 : AllCertsPinned st)
    (h12 : DormantViewsPristine st)
    (h13 : st.stable = true)
    (h14 : SyncOk st)
    (h15 : ExistsDormantView st.nodes)
    (h16 : firstDormantView st = cview + 1)
    (h17 : Dafny.IMap.Mem st.extra (cview + 1))
    (h18 : ViewLeaderOkAt st (cview + 1) h17)
    (h19 : Dafny.IMap.Mem st.extra cview)
    (h20 : (Dafny.IMap.get st.extra cview h19).vstable = true)
    (h21 : ViewSynchronized st cview h19)
    (h22 : AbstractLogView.DelayOk st.delay (viewDuration st cview h19))
    (h23 : match tr.base with
           | .local_ dest ctx _ =>
             dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true →
               (ctx.request ()).isSome = true
           | .global _ => True)
    (h24 : let st' := stepState pcall0 cparams crypto codec st tr qy
           TimingInvar st' ∧ ChangeInvar st' ∧
           ¬ DormantView st'.nodes (cview + 1) ∧
           ∃ h' : Dafny.IMap.Mem st'.extra (cview + 1),
             (Dafny.IMap.get st'.extra (cview + 1) h').send.isNone = true) :
    Pending (stepState pcall0 cparams crypto codec st tr qy) (cview + 1) := by
  dsimp only at h24
  obtain ⟨hT', hC', hnd', hc', hsn'⟩ := h24
  have e1 : cview + 1 - 1 = cview := Nat.add_sub_cancel cview 1
  obtain ⟨hdd, _⟩ := firstDormantView_spec st h15
  rw [h16] at hdd
  obtain ⟨_, hdd2, _, _⟩ :=
      next_firstDormantView pcall0 cparams crypto codec st tr qy h1 h9 h15 hC'
  rw [h16] at hdd2
  obtain ⟨hnode, _⟩ := dormantView_no_votes st (cview + 1) h1 h9 hdd
  obtain ⟨_, _, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  obtain ⟨hI', _, _, _, _, _, hdelay⟩ :=
      stepState_facts pcall0 cparams crypto codec st tr qy h1
  obtain ⟨_, _, _, _, _, hdurEq, hleadEq, _, _, _⟩ :=
    step_keeps_shape pcall0 cparams crypto codec st tr qy h1
  have hp' :
      Dafny.IMap.Mem (stepState pcall0 cparams crypto codec st tr qy).extra
      cview :=
    (stepState_extra_mem pcall0 cparams crypto codec st tr qy cview).2 h19
  obtain ⟨hL, hLs⟩ := h18
  have hLH : viewLeader st (cview + 1) h17 < st.nodes.length ∧
      st.nodes[viewLeader st (cview + 1) h17]!.isSome = true := ⟨hL, hLs⟩
  obtain ⟨hcs1, hsend1⟩ := (h12 (cview + 1) h17 hdd).2 ⟨hL, hLs⟩
  clear hL hLs
  have hmL0 := h1.2.1 (viewLeader st (cview + 1) h17) cview hLH
  have hmL1 := h1.2.1 (viewLeader st (cview + 1) h17) (cview + 1) hLH
  have hnv0 :
      ¬ (st.nodes[viewLeader st (cview + 1) h17]!.get! cview).get!.nvrecv =
      true := by
    intro hr
    have := h10.1 (viewLeader st (cview + 1) h17) cview
        ⟨hLH.1, hLH.2, hmL0, hmL1, hr⟩
    have hp := (hnode (viewLeader st (cview + 1) h17) hLH).2.2.1
    rw [Option.isNone_iff_eq_none] at hp
    rw [hp] at this; cases this
  have hLH' : viewLeader st (cview + 1) h17 <
      (stepState pcall0 cparams crypto codec st tr qy).nodes.length ∧
      (stepState pcall0 cparams crypto codec st tr qy).nodes[viewLeader st
          (cview + 1) h17]!.isSome = true :=
    ⟨by rw [hlen]; exact hLH.1, by rw [hsome _ hLH.1]; exact hLH.2⟩
  have hmL' := hI'.2.1 _ cview hLH'
  have hnv' :
      ¬ ((stepState pcall0 cparams crypto codec st tr qy).nodes[viewLeader st
      (cview + 1) h17]!.get! cview).get!.nvrecv = true := by
    intro hr
    obtain ⟨h0, hs⟩ :=
      leader_receive_proposes pcall0 cparams crypto codec st tr qy
      (cview + 1) h1 h11 (Nat.le_add_left 1 cview) h17
        (by simp only [e1]; exact ⟨hLH.1, hLH.2, hmL0, hsend1, hnv0⟩)
      (by simp only [e1]; exact ⟨hLH'.1, hLH'.2, hmL', hr⟩) h23 h8
    have :
        (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
        (cview + 1) hc').send.isNone = true := hsn'
    rw [Option.isNone_iff_eq_none] at this
    rw [this] at hs; cases hs
  obtain ⟨id, hid', hs', hm1', hvp'⟩ := startedWitness _ (cview + 1) hnd' hdd2
  have hid0 : id < st.nodes.length := hlen ▸ hid'
  have hs0 : st.nodes[id]!.isSome = true := (hsome id hid0) ▸ hs'
  have hvp0 := (hnode id ⟨hid0, hs0⟩).2.2.1
  obtain ⟨_, _, _, hm1, _, hne, _⟩ :=
    view_node_step pcall0 cparams crypto codec st tr qy id
      (cview + 1) h1 ⟨hid0, hs0⟩
  have hlocid :
      match (viewTr pcall0 cparams crypto codec st tr qy (cview + 1)).base with
      | .local_ dest _ _ => dest = id | .global _ => False := by
    by_contra hn
    have e := hne hn
    rw [e] at hvp'
    rw [Option.isNone_iff_eq_none] at hvp0
    rw [hvp0] at hvp'; cases hvp'
  have hTr :=
      viewTr_local_at pcall0 cparams crypto codec st tr qy (cview + 1) id hlocid
  have hq : qy.isSome = true := by
    apply h8.1.1
    revert hTr
    rcases tr.base with g | ⟨dest, c, l⟩
    · exact False.elim
    · intro e; simp only at e; subst e; exact ⟨hid0, hs0⟩
  have hmaj := start_witnesses_majority pcall0 cparams crypto codec st tr qy id
    cview h1 h2 hTr ⟨hid0, hs0⟩ hq h8 hlocid ⟨hid', hs', hm1, hm1', hvp0, hvp'⟩
  have hvd : (Dafny.IMap.get st.extra cview h19).vdeadline.isSome = true := by
    by_contra hn
    exact h21 (by simpa using hn) hmaj
  have htime :
      (stepState pcall0 cparams crypto codec st tr qy).time = st.time := by
    rcases stepState_time pcall0 cparams crypto codec st tr
        qy with e | ⟨e, _, _⟩
    · exact e
    · rw [e] at hTr; exact hTr.elim
  have hvd' :
      (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
      cview hp').vdeadline.isSome = true := by
    obtain ⟨h, _, _, hcases, _⟩ :=
        view_extra_step pcall0 cparams crypto codec st tr qy cview h1
    rcases hcases with e | e
    · rw [e]; exact hvd
    rw [e]
    have hvd0 : (viewSt st cview h).extra.vdeadline.isSome = true := hvd
    rw [AbstractLogView.nextBase_old]
    rcases hk : (viewTr pcall0 cparams crypto codec st tr qy
        cview).base with g | ⟨d, c, l⟩
    · simp only [↓reduceIte]
      unfold AbstractLogView.nextExtra
      simp only [hk]
      exact hvd0
    by_cases hdk : d < (viewSt st cview h).nodes.length ∧
        (viewSt st cview h).nodes[d]!.isSome = true
    swap
    · simp only [hdk, not_false_eq_true, ↓reduceIte]
      exact hvd0
    simp only [hdk, and_self, not_true_eq_false, ↓reduceIte]
    have hd := (viewSt_honest_iff st h1 cview h d).1 hdk
    have hdTr : match tr.base with
        | .local_ dest _ _ => dest < st.nodes.length ∧
                               st.nodes[dest]!.isSome = true
        | .global _ => False := by
      obtain ⟨_, hs2, _⟩ :=
          viewTr_shape pcall0 cparams crypto codec st tr qy cview
      revert hs2
      rcases hb : tr.base with g | ⟨dest, c', l'⟩
      · rw [hb] at hTr; exact hTr.elim
      · rw [hk]; intro hs2; simp only at hs2; rw [← hs2]; exact hd
    have hna :=
        view_nodes_after pcall0 cparams crypto codec st tr qy cview h1 hdTr
        (by simp only [hk])
    obtain ⟨_, hs2, _⟩ :=
        viewTr_shape pcall0 cparams crypto codec st tr qy cview
    revert hna hs2
    rcases tr.base with g | ⟨dest, c', l'⟩
    · exact fun hna => hna.elim
    intro hna hs2
    rw [hk] at hs2
    simp only at hs2 hna
    subst hs2
    obtain ⟨_, _, _, hna⟩ := hna
    have hget : (viewSt st cview h).nodes[d]!.get! =
        (st.nodes[d]!.get! cview).get! := by
      rw [viewSt_node_get st h1 cview h d hd]; rfl
    refine nextExtra_vdeadline_keep _ _ _ _ _ d c l hk hdk h13 h20 hmaj hvd0 ?_
    rw [hget, ← hna]
    intro hall
    have hr := (AbstractLogView.allNewViewDelivered_iff _).1 hall _
      ⟨by simpa [ProofBuilder.nodesOverNat] using hLH'.1,
      by rw [nodesOverNat_get_at _ _ cview hLH'.2 hmL']; rfl⟩
    rw [nodesOverNat_get_at _ _ cview hLH'.2 hmL'] at hr
    exact hnv' hr
  have hdl := (hT'.2.2.2.2 cview hp' hvd').2.1
  have hstart : NodeStartBound (stepState pcall0 cparams crypto codec st tr qy)
      (cview + 1)
      (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
          cview hp').vdeadline.get! := by
    intro id2 ⟨hl2', hs2', hm2'⟩
    have hl2 : id2 < st.nodes.length := hlen ▸ hl2'
    have hs2 : st.nodes[id2]!.isSome = true := (hsome id2 hl2) ▸ hs2'
    obtain ⟨_, _, _, hm2, _, hf⟩ :=
      timing_node_step_facts pcall0 cparams crypto codec st tr qy id2
        (cview + 1) h1 h9 ⟨hl2, hs2⟩
    have hsy := h14 h13 (cview + 1) id2 ⟨hl2, hs2, hm2⟩
    have hvp2 := (hnode id2 ⟨hl2, hs2⟩).2.2.1
    obtain ⟨_, _, _, hT, hF⟩ := hf
    rw [htime, hdelay] at hdl
    rw [hdelay]
    unfold startSlack
    by_cases hp2 :
        (((stepState pcall0 cparams crypto codec st tr qy).nodes[id2]!.get!
        (cview + 1)).get!).vcproof.isSome = true
    · rw [iteT hp2, hF ⟨hvp2, hp2⟩]
      unfold Time at *
      omega
    · rw [iteF hp2]
      unfold Time at *
      omega
  have hdel' := (delayOk_next st cview h1 h19 h17).1 h22
  have hcs' :=
    view_cstable_keep pcall0 cparams crypto codec st tr qy (cview + 1)
    h1 h13 h17 hcs1 (fun id hid => (hnode id hid).2.1) hc'
  have hvs' := view_vstable_monotone pcall0 cparams crypto codec st tr qy cview
    h1 h13 h19
  obtain ⟨_, hvs'⟩ := hvs'
  have hLeq := hleadEq (cview + 1) h17 hc'
  refine ⟨Nat.le_add_left 1 cview, hc', ?_⟩
  simp only [e1]
  refine ⟨hp', ?_⟩
  rw [hLeq]
  refine ⟨hLH'.1, hLH'.2, hmL', hnv', hsn', hcs', hvs' h20, hvd', ?_, hstart⟩
  rw [hdurEq (cview + 1) h17 hc', hdelay]
  exact hdel'

end LogMultiviewRestriction
