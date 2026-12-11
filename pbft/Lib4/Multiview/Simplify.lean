import Lib4.Multiview.Next

open Runtime (NodeID Event Signature)
open ProtocolDefinitions (View)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace MultiviewRestriction

theorem mv_nodesOverNat_bang (nodes : List (Option Node))
    (view : View) (h : ViewsInNodes nodes view) (i : Nat) :
    (ProofBuilder.nodesOverNat nodes view)[i]! =
      nodes[i]!.map (fun m => (m view).get!) := by
  by_cases hi : i < nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.nodesOverNat] using hi),
        getElem!_pos nodes i hi]
    simp only [ProofBuilder.nodesOverNat, Dafny.Seq.getElem_gen,
        Fin.getElem_fin]
    have hk := h i
    rw [getElem!_pos nodes i hi] at hk
    rcases hn : nodes[i] with _ | m
    · rfl
    · rw [hn] at hk
      have hm : Dafny.IMap.Mem m view := hk ⟨hi, rfl⟩
      simp only [hm, dite_true, Option.map_some]
      rw [Dafny.IMap.get_eq m view hm]; rfl
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.nodesOverNat] using hi),
        getElem!_neg nodes i hi]
    rfl

theorem mv_nodesOverNat_length (nodes : List (Option Node)) (view : View) :
    (ProofBuilder.nodesOverNat nodes view).length = nodes.length := by
  simp [ProofBuilder.nodesOverNat]

theorem mv_viewsInNodes_mem (nodes : List (Option Node)) (view : View)
    (h : ViewsInNodes nodes view) (i : Nat) (hs : nodes[i]!.isSome = true) :
    i < nodes.length ∧ Dafny.IMap.Mem nodes[i]!.get! view := by
  have hi : i < nodes.length := by
    by_contra hc; rw [getElem!_neg nodes i hc]
        at hs; exact absurd hs (by decide)
  exact ⟨hi, h i ⟨hi, hs⟩⟩

theorem mv_seqHonest_over_nat (nodes : List (Option Node))
    (view : View) (h : ViewsInNodes nodes view) :
    AbstractView.seqHonest (ProofBuilder.nodesOverNat nodes view) =
      AbstractMultiview.seqHonest nodes := by
  apply List.ext_getElem
  · simp [AbstractView.seqHonest, EnumeratedNetwork.honestNodes,
        AbstractMultiview.seqHonest, mv_nodesOverNat_length]
  · intro i h1 h2
    simp only [AbstractView.seqHonest, EnumeratedNetwork.honestNodes,
      AbstractMultiview.seqHonest, List.getElem_map]
    have hi : i < nodes.length := by
      simpa [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes] using h2
    have e := mv_nodesOverNat_bang nodes view h i
    rw [getElem!_pos _ i (by simpa [mv_nodesOverNat_length] using hi),
        getElem!_pos nodes i hi] at e
    rw [e]; simp

theorem mv_node_cond_iff (nodes : List (Option Node)) (view : View)
    (h : ViewsInNodes nodes view) (id : Nat) (Q : AbstractView.Node → Prop) :
    (id < nodes.length ∧ nodes[id]!.isSome = true ∧
      Dafny.IMap.Mem nodes[id]!.get! view → Q (nodes[id]!.get! view).get!) ↔
    (id < (ProofBuilder.nodesOverNat nodes view).length ∧
      (ProofBuilder.nodesOverNat nodes view)[id]!.isSome = true →
      Q (ProofBuilder.nodesOverNat nodes view)[id]!.get!) := by
  rw [mv_nodesOverNat_bang nodes view h, mv_nodesOverNat_length]
  rcases hn : nodes[id]! with _ | m
  · simp
  · have := mv_viewsInNodes_mem nodes view h id (by rw [hn]; rfl)
    simp only [hn, Option.get!_some] at this
    simp [this.1, this.2]

theorem mv_node_cond_and (nodes : List (Option Node)) (view : View)
    (h : ViewsInNodes nodes view) (id : Nat) (Q : AbstractView.Node → Prop) :
    (id < nodes.length ∧ nodes[id]!.isSome = true ∧
      Dafny.IMap.Mem nodes[id]!.get! view ∧ Q (nodes[id]!.get! view).get!) ↔
    (id < (ProofBuilder.nodesOverNat nodes view).length ∧
      (ProofBuilder.nodesOverNat nodes view)[id]!.isSome = true ∧
      Q (ProofBuilder.nodesOverNat nodes view)[id]!.get!) := by
  rw [mv_nodesOverNat_bang nodes view h, mv_nodesOverNat_length]
  rcases hn : nodes[id]! with _ | m
  · simp
  · have := mv_viewsInNodes_mem nodes view h id (by rw [hn]; rfl)
    simp only [hn, Option.get!_some] at this
    simp [this.1, this.2]

theorem mv_nodesSent_over_nat (nodes : List (Option Node))
    (view : View) (h : ViewsInNodes nodes view) :
    AbstractView.nodesSent (ProofBuilder.nodesOverNat nodes view) =
      nodesSent view nodes := by
  apply List.ext_getElem
  · simp [AbstractView.nodesSent, nodesSent, mv_nodesOverNat_length]
  · intro i h1 h2
    simp only [AbstractView.nodesSent, nodesSent, Dafny.Seq.getElem_gen,
        Fin.getElem_fin]
    have hi : i < nodes.length := by simpa [nodesSent] using h2
    have e := mv_nodesOverNat_bang nodes view h i
    rw [getElem!_pos _ i (by simpa [mv_nodesOverNat_length] using hi),
        getElem!_pos nodes i hi] at e
    rw [e]
    rcases hn : nodes[i] with _ | m
    · simp
    · have := mv_viewsInNodes_mem nodes view h i
          (by rw [getElem!_pos nodes i hi, hn]; rfl)
      simp only [getElem!_pos nodes i hi, hn, Option.get!_some] at this
      simp [this.2]

theorem mv_nodesCommitSends_over_nat (nodes : List (Option Node))
    (view : View) (h : ViewsInNodes nodes view) :
    AbstractView.nodesCommitSends (ProofBuilder.nodesOverNat nodes view) =
      nodesCommitSends view nodes := by
  apply List.ext_getElem
  · simp [AbstractView.nodesCommitSends, nodesCommitSends,
        mv_nodesOverNat_length]
  · intro i h1 h2
    simp only [AbstractView.nodesCommitSends, nodesCommitSends,
      Dafny.Seq.getElem_gen, Fin.getElem_fin]
    have hi : i < nodes.length := by simpa [nodesCommitSends] using h2
    have e := mv_nodesOverNat_bang nodes view h i
    rw [getElem!_pos _ i (by simpa [mv_nodesOverNat_length] using hi),
        getElem!_pos nodes i hi] at e
    rw [e]
    rcases hn : nodes[i] with _ | m
    · simp
    · have := mv_viewsInNodes_mem nodes view h i
          (by rw [getElem!_pos nodes i hi, hn]; rfl)
      simp only [getElem!_pos nodes i hi, hn, Option.get!_some] at this
      simp [this.2]

theorem simplify_next_summarize {P : Type} (st : State P)
    (extra : AbstractView.ExtraState P)
    (nodes : List (Option Node)) (view : View) (h1 : ViewsInNodes nodes view) :
    summarize st.time st.delay extra nodes view =
      AbstractView.summarize st.time st.delay extra.params
        (ProofBuilder.nodesOverNat nodes view) := by
  simp only [summarize, AbstractView.summarize, AbstractView.Summary.mk.injEq,
      decide_eq_decide]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [NodesSynchronized, AbstractView.NodesSynchronized,
      NodeSynchronizedAt, AbstractView.nodeSynchronizedAt_iff]
    exact forall_congr' fun id => mv_node_cond_iff nodes view h1 id (fun n =>
      if n.vproof.isSome = true then
        st.time ≤ n.start + AbstractView.synchronizationTolerance st.delay
      else st.time ≤ n.time + AbstractView.synchronizationTolerance st.delay)
  · simp only [NoNodesTimedOut, AbstractView.NoNodesTimedOut, NodeTimedOut,
      AbstractView.nodeTimedOut_iff, mv_nodesOverNat_length]
    exact forall_congr' fun id => not_congr (by
      have := mv_node_cond_and nodes view h1 id
        (fun n => n.vproof.isSome = true ∧
          n.start + ProtocolDefinitions.duration
          extra.params.duration0 nodes.length extra.params.view < st.time)
      simpa only [mv_nodesOverNat_length, and_assoc] using this)
  · simp only [ExistsSent, AbstractView.ExistsSent,
        mv_nodesSent_over_nat nodes view h1]
  · simp only [MajoritySent, AbstractView.MajoritySent,
      mv_nodesSent_over_nat nodes view h1, mv_seqHonest_over_nat nodes view h1]
  · simp only [CommittableView, AbstractView.computeCommittable_iff,
      mv_nodesCommitSends_over_nat nodes view h1,
        mv_seqHonest_over_nat nodes view h1]
    have := mv_node_cond_and nodes view h1
      (SeqUtil.find (SpecLibrary.honestMajorities
        (Partition.count (AbstractMultiview.seqHonest nodes))
          (nodesCommitSends view nodes)))
      (fun n => n.pcert.isSome = true ∧ n.pcommit = true)
    simpa only [mv_nodesOverNat_length] using this
  · simp only [AllNodesCommitted, AbstractView.allNodesCommitted_iff,
      NodeCommitted, mv_nodesOverNat_length]
    refine forall_congr' fun id => ?_
    rw [mv_nodesOverNat_bang nodes view h1]
    rcases hn : nodes[id]! with _ | m
    · simp
    · have := mv_viewsInNodes_mem nodes view h1 id (by rw [hn]; rfl)
      simp only [hn, Option.get!_some] at this
      simp [this.1, this.2]
  · simp only [AllNewViewDelivered, AbstractView.allNewViewDelivered_iff]
    exact forall_congr' fun id => mv_node_cond_iff nodes view h1 id
        (fun n => n.nvrecv = true)

theorem mv_proxy_eq {P : Type} (pcall : AbstractView.PrivateCall P)
    {Nonce : Type} (crypto : Cryptosystem Nonce) (st : State P) (view : View)
    (node : Node) (h4 : Dafny.IMap.Mem st.extra view)
    (h5 : Dafny.IMap.Mem node view) (h8 : ViewsInNodes st.nodes view)
    (h9 : (Dafny.IMap.get st.extra view h4).params.view = view) :
    proxy pcall st (Dafny.IMap.get st.extra view h4) st.nodes node view =
      AbstractView.proxy pcall crypto
        (⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra view h4,
          ProofBuilder.nodesOverNat st.nodes view⟩ : AbstractView.State P)
        (node view).get! := by
  have hsum := simplify_next_summarize st (Dafny.IMap.get st.extra view h4)
      st.nodes view h8
  simp only [proxy, AbstractView.proxy_old, h5, ite_true,
    AbstractView.leader, h9,
    mv_nodesOverNat_length, hsum, mv_nodesOverNat_bang st.nodes view h8,
      Option.isSome_map]

theorem proxies_match {M P Nonce : Type} (args : NextArgs M P Nonce)
    (view : View) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (h2 : dest < args.st.nodes.length) (h3 : args.st.nodes[dest]!.isSome = true)
    (h4 : Dafny.IMap.Mem args.st.extra view)
    (h5 : Dafny.IMap.Mem args.st.nodes[dest]!.get! view)
    (h6 : match baseV args.crypto args.codec args.tr.base args.ctx0
        args.qy view with
      | .local_ .. => True
      | .global _ => False)
    (h7 : QueryValidity args)
    (h8 : ViewsInNodes args.st.nodes view)
    (h9 : (Dafny.IMap.get args.st.extra view h4).params.view = view) :
    let vcodec := JoinProgram.codecAt args.codec view
    let st := args.st
    let stk : AbstractView.State P :=
      ⟨st.stable, st.delay, st.time, Dafny.IMap.get args.st.extra view h4,
        ProofBuilder.nodesOverNat st.nodes view⟩
    let lhs :=
      proxy (args.pcall0 vcodec) args.st (Dafny.IMap.get args.st.extra view h4)
      args.st.nodes args.st.nodes[dest]!.get! view
    let rhs := AbstractView.proxy (args.pcall0 vcodec) args.crypto stk
      (args.st.nodes[dest]!.get! view).get!
    lhs = rhs :=
  mv_proxy_eq (args.pcall0 (JoinProgram.codecAt args.codec view))
    args.crypto args.st view args.st.nodes[dest]!.get! h4 h5 h8 h9

theorem mv_nodeTickOk_iff {P : Type} (st : State P) (view : View)
    (h : Dafny.IMap.Mem st.extra view) (hn : ViewsInNodes st.nodes view)
    (hv : (Dafny.IMap.get st.extra view h).params.view = view)
    (id : NodeID) : NodeViewTickOk st id view ↔ AbstractView.NodeTickOk
        (⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra view h,
        ProofBuilder.nodesOverNat st.nodes view⟩ :
          AbstractView.State P) id := by
  simp only [NodeViewTickOk, AbstractView.nodeTickOk_iff, hv,
      mv_nodesOverNat_length]
  have := mv_node_cond_iff st.nodes view hn id (fun n =>
    st.time ≤ n.time + st.delay ∧
      ((Dafny.IMap.get st.extra view h).committing = true ∧
        n.vproof.isSome = true ∧ n.start + ProtocolDefinitions.duration
          (Dafny.IMap.get st.extra view h).params.duration0
          st.nodes.length view = st.time →
        AbstractView.AllNodesCommitted
          (ProofBuilder.nodesOverNat st.nodes view)))
  simp only [mv_nodesOverNat_length] at this
  rw [← this]
  exact imp_congr_right fun _ => ⟨fun k => k h, fun k _ => k⟩

theorem simplify_next_tickOk {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st) (h2 : QueryValidity args) :
    let spec := @AbstractView.spec P M Nonce
    let tickp := ProofBuilder.TreeOverNatQueryTickOk spec
    (tickp args.st ↔ TickOk args.st) := by
  intro spec tickp
  simp only [tickp, ProofBuilder.TreeOverNatQueryTickOk, spec,
    AbstractView.spec, AbstractView.TickOk,
    TickOk, DeadlinesTickOk, NodesTickOk, AbstractView.NodesTickOk]
  constructor
  · intro k
    refine ⟨fun view h => (k view h).1, fun hs id view => ?_⟩
    obtain ⟨h, hn, hv⟩ := h1 view
    exact (mv_nodeTickOk_iff args.st view h hn hv id).2 ((k view h).2 hs id)
  · rintro ⟨kd, kn⟩ view h
    obtain ⟨_, hn, hv⟩ := h1 view
    exact ⟨kd view h, fun hs id => (mv_nodeTickOk_iff args.st view h hn hv id).1
        (kn hs id view)⟩

theorem mv_base_at_dest {M C NN : Type} (codec : Codec.Bytes (View × M))
    (t : EnumeratedNetwork.Transition (JoinProgram.MapContext View C)
        NN) (k : View) (d : Nat) (c : C) (l : EnumeratedNetwork.LocalTransition NN)
    (h : JoinNetwork.baseTransitionAt codec t k = .local_ d c l) :
    ∃ c' l', t = .local_ d c' l' := by
  rcases t with g | ⟨d', c', l'⟩
  · simp [JoinNetwork.baseTransitionAt] at h
  · refine ⟨c', l', ?_⟩
    cases l' with
    | timeout t => simp [JoinNetwork.baseTransitionAt] at h; rw [h.1]
    | interrupt =>
      simp only [JoinNetwork.baseTransitionAt] at h
      split_ifs at h <;> (injection h with e; subst e; rfl)
    | message cr src msg ps =>
      simp only [JoinNetwork.baseTransitionAt] at h
      split at h
      · split_ifs at h <;> (injection h with e; subst e; rfl)
      · split_ifs at h <;> (injection h with e; subst e; rfl)

theorem mv_wrap_restrict_dest {M Nonce : Type} {P : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (ctx0 c0 : Context) (st : State P)
    (qy : Option Query) (tr : EnumeratedNetwork.Transition MultiviewAPI.Context Nonce)
    (d : Nat) (c : Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : ProofBuilder.wrapTransition crypto codec ctx0 st
      (ProofBuilder.restrictTransition MultiviewImplementation.context crypto
        codec c0 qy tr) = .local_ d c l) : ∃ c' l', tr = .local_ d c' l' := by
  rcases tr with g | ⟨d', c', l'⟩
  · simp [ProofBuilder.restrictTransition, ProofBuilder.wrapTransition] at h
  · refine ⟨c', l', ?_⟩
    simp only [ProofBuilder.restrictTransition] at h
    unfold ProofBuilder.wrapTransition at h
    cases l' <;> simp only at h <;> split_ifs at h <;>
      (injection h with e; subst e; rfl)

theorem mv_node_key_other {M P Nonce : Type} (args : NextArgs M P Nonce)
    (id : NodeID)
    (extra : AbstractView.ExtraState P) (node : AbstractView.Node) (key : Nat)
    (hid : match args.tr.base with | .local_ dest _ _ => id ≠
                                    dest | .global _ => True) :
    let spec := @AbstractView.spec P M Nonce
    let brtr := ProofBuilder.restrictTransition MultiviewImplementation.context
      args.crypto args.codec args.ctx0 args.qy args.tr.base
    let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
      { base := brtr, abs := args.tr.abs }
    ProofBuilder.treeOverNatVertexNodeKey spec args.crypto args.codec
      args.pcall0 args.st rtr id extra node key = node := by
  intro spec brtr rtr
  unfold ProofBuilder.treeOverNatVertexNodeKey
  simp only [JoinNetwork.transitionAt, rtr]
  generalize hw :
      ProofBuilder.wrapTransition args.crypto args.codec _ args.st brtr = w
  generalize hb : JoinNetwork.baseTransitionAt args.codec w key = b
  rcases b with g | ⟨d, c, l⟩
  · cases g <;> simp [spec, AbstractView.spec, AbstractView.nextNode]
  · obtain ⟨c1, l1, hw1⟩ := mv_base_at_dest args.codec w key d c l hb
    rw [hw1] at hw
    obtain ⟨c2, l2, ht⟩ :=
      mv_wrap_restrict_dest args.crypto args.codec _ _ args.st args.qy
      args.tr.base d c1 l1 hw
    rw [ht] at hid
    simp only [spec, AbstractView.spec, AbstractView.nextNode]
    simp [hid]

theorem mv_node_other {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st) (id : NodeID) (n : Node)
    (hid : match args.tr.base with | .local_ dest _ _ => id ≠
                                    dest | .global _ => True) :
    let spec := @AbstractView.spec P M Nonce
    let node' := ProofBuilder.treeOverNatVertexNode spec args.crypto
      args.codec args.pcall0
    let brtr := ProofBuilder.restrictTransition MultiviewImplementation.context
      args.crypto args.codec args.ctx0 args.qy args.tr.base
    let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
      { base := brtr, abs := args.tr.abs }
    node' args.st rtr id n = n := by
  intro spec node' brtr rtr
  funext key
  simp only [node', ProofBuilder.treeOverNatVertexNode]
  obtain ⟨hx, _, _⟩ := h1 key
  by_cases hm : Dafny.IMap.Mem n key
  · simp only [hx, hm, and_self, dite_true]
    refine (congrArg some (mv_node_key_other args id _ _ key hid)).trans ?_
    exact (Dafny.IMap.get_eq n key hm).symm
  · simp only [hm, and_false, dite_false]
    simp only [Dafny.IMap.Mem, Option.isSome_iff_ne_none, not_not] at hm
    exact hm.symm

theorem simplify_nextNodes {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st) (h2 : QueryValidity args) (h3 :
      let spec := @AbstractView.spec P M Nonce
      let node' := ProofBuilder.treeOverNatVertexNode spec args.crypto
        args.codec args.pcall0

      let brtr :=
        ProofBuilder.restrictTransition MultiviewImplementation.context
        args.crypto args.codec args.ctx0 args.qy args.tr.base
      let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
        { base := brtr, abs := args.tr.abs }

      match args.tr.base with
      | .local_ dest _ _ =>
        dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true →
          node' args.st rtr dest args.st.nodes[dest]!.get! =
            (nextNodes args)[dest]!.get!
      | .global _ => True) :
    let spec := @AbstractView.spec P M Nonce
    let tickp := ProofBuilder.TreeOverNatQueryTickOk spec

    let extra' := ProofBuilder.treeOverNatVertexExtra spec args.crypto
        args.codec args.pcall0
    let node' :=
      ProofBuilder.treeOverNatVertexNode spec args.crypto args.codec args.pcall0

    let brtr := ProofBuilder.restrictTransition MultiviewImplementation.context
      args.crypto args.codec args.ctx0 args.qy args.tr.base
    let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
      { base := brtr, abs := args.tr.abs }

    let lhs := ProofBuilder.next tickp extra' node' args.st rtr
    let rhs := next args

    lhs.nodes = rhs.nodes := by
  intro spec tickp extra' node' brtr rtr lhs rhs
  rcases hb : args.tr.base with g | ⟨dest, c, l⟩
  · have hl : lhs.nodes = args.st.nodes := by
      simp only [lhs, ProofBuilder.next, rtr, brtr, hb,
          ProofBuilder.restrictTransition]
      split_ifs <;> cases g <;> rfl
    have hr : rhs.nodes = args.st.nodes := by
      simp only [rhs, next, hb]
      split_ifs <;> cases g <;> rfl
    rw [hl, hr]
  · have hl : lhs.nodes = ProofBuilder.nextNodes node' args.st rtr := by
      simp only [lhs, ProofBuilder.next, rtr, brtr, hb,
          ProofBuilder.restrictTransition]
      simp
    have hr : rhs.nodes = nextNodes args := by
      simp only [rhs, next, hb]
      simp
    rw [hl, hr]
    have h3 : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true →
        node' args.st rtr dest args.st.nodes[dest]!.get! =
          (nextNodes args)[dest]!.get! := by
      revert h3
      simp only
      split
      · rename_i d c' l' heq; rw
            [hb] at heq; injection heq with e1; subst e1; exact id
      · rename_i g heq; rw [hb] at heq; cases heq
    apply List.ext_getElem
    · simp only [ProofBuilder.nextNodes, Dafny.Seq.length_gen, nextNodes, hb]
      split <;> (try split) <;> simp
    · intro i hi1 hi2
      have hi : i < args.st.nodes.length := by
        simpa [ProofBuilder.nextNodes] using hi1
      simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
      by_cases hv : i = dest ∧ args.st.nodes[i]!.isSome = true
      · obtain ⟨rfl, hs⟩ := hv
        have h3' := h3 ⟨hi, hs⟩
        obtain ⟨q, hq⟩ :=
            Option.isSome_iff_exists.mp (h2.1.1 (by rw [hb]; exact ⟨hi, hs⟩))
        have hn : (nextNodes args)[i]! =
            some (nextNode args c q args.st.nodes[i]!.get!) := by
          simp only [nextNodes, hb, hq, hi, hs, and_self, ite_true]
          rw [getElem!_pos _ i (by simpa using hi), List.getElem_set_self]
        rw [hn, Option.get!_some] at h3'
        have hn2 := hn
        rw [getElem!_pos _ i hi2] at hn2
        rw [hn2]
        rw [getElem!_pos args.st.nodes i hi] at hs h3'
        rcases hni : args.st.nodes[i] with _ | m
        · rw [hni] at hs; cases hs
        · rw [hni] at h3'; simp only [Option.get!_some] at h3'
          simp only [h3', getElem!_pos args.st.nodes i hi, hni,
              Option.get!_some]
      · have hr : (nextNodes args)[i] = args.st.nodes[i] := by
          rcases hq : args.qy with _ | q
          · simp only [nextNodes, hb, hq]
          · simp only [nextNodes, hb, hq]
            split_ifs with hd
            · rw [List.getElem_set_ne]
              intro e; subst e; exact hv ⟨rfl, hd.2⟩
            · rfl
        rw [hr]
        rcases hni : args.st.nodes[i] with _ | m
        · rfl
        · simp only
          congr 1
          apply mv_node_other args h1 i m
          rw [hb]
          intro e; subst e; apply hv; refine ⟨rfl, ?_⟩
          rw [getElem!_pos args.st.nodes i hi, hni]; rfl

theorem mv_wrap_base {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h2 : QueryValidity args) :
    let spec := @AbstractView.spec P M Nonce
    let kctx := ProofBuilder.overNatContext0 spec
    let ctx0 : Context := { iter := [], kctx := kctx }
    let brtr := ProofBuilder.restrictTransition MultiviewImplementation.context
      args.crypto args.codec args.ctx0 args.qy args.tr.base
    ∀ view, JoinNetwork.baseTransitionAt args.codec
        (ProofBuilder.wrapTransition args.crypto args.codec ctx0 args.st brtr)
          view =
      baseV args.crypto args.codec args.tr.base args.ctx0 args.qy view := by
  intro spec kctx ctx0 brtr view
  obtain ⟨hq, _, hc⟩ := h2
  have hc' : args.ctx0 = ctx0 := hc
  simp only [brtr]
  rcases hb : args.tr.base with g | ⟨dest, c, l⟩
  · simp only [ProofBuilder.restrictTransition,
      ProofBuilder.wrapTransition, baseV, JoinNetwork.baseTransitionAt]
  · rw [hb] at hq
    simp only [ProofBuilder.restrictTransition, baseV]
    by_cases hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    · obtain ⟨q, hq'⟩ := Option.isSome_iff_exists.mp (hq.1 hv)
      rw [hq']
      unfold ProofBuilder.wrapTransition
      dsimp only
      have hs := hv.2
      rw [getElem!_pos args.st.nodes dest hv.1] at hs
      simp only [hv.1, dite_true, hs, ite_true]
      cases l <;> rfl
    · have hqn : args.qy = none := by
        cases h : args.qy with
        | none => rfl
        | some q => exact absurd (hq.2 (by rw [h]; rfl)) hv
      rw [hqn]
      unfold ProofBuilder.wrapTransition
      dsimp only
      rw [hc']
      by_cases hd : dest < args.st.nodes.length
      · have hs : ¬ (args.st.nodes[dest]'hd).isSome = true := by
          intro hs; apply hv; refine ⟨hd, ?_⟩; rw
              [getElem!_pos args.st.nodes dest hd]; exact hs
        simp only [hd, dite_true, hs, ite_false, Bool.false_eq_true]
        cases l <;> rfl
      · simp only [hd, dite_false]
        cases l <;> rfl

theorem mv_base_at_message_dec {M C NN : Type} (codec : Codec.Bytes (View × M))
    (t : EnumeratedNetwork.Transition (JoinProgram.MapContext View C)
        NN) (k : View) (crypto : Cryptosystem NN)
    (msg : Runtime.Message) (sigs : List Signature)
    (h : EnumeratedNetwork.transitionEvent crypto
      (JoinNetwork.baseTransitionAt codec t k) = .message msg sigs) :
    (codec.dec msg).isSome =
      ((JoinProgram.codecAt codec k).dec msg).isSome := by
  rcases t with g | ⟨d', c', l'⟩
  · simp [JoinNetwork.baseTransitionAt, EnumeratedNetwork.transitionEvent] at h
  · cases l' with
    | timeout t =>
       simp [JoinNetwork.baseTransitionAt, EnumeratedNetwork.transitionEvent] at h
    | interrupt =>
      simp only [JoinNetwork.baseTransitionAt] at h
      split_ifs at h <;> simp [EnumeratedNetwork.transitionEvent] at h
    | message cr src m ps =>
      simp only [JoinNetwork.baseTransitionAt] at h
      split at h
      next kmsg hd =>
        split_ifs at h with hk
        · simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq] at h
          rw [← h.1]
          simp [JoinProgram.codecAt, JoinProgram.decoderAt, hd, hk]
        all_goals simp [EnumeratedNetwork.transitionEvent] at h
      · split_ifs at h <;> simp [EnumeratedNetwork.transitionEvent] at h

theorem mv_commit_receive_codec {Private M1 M2 : Type} (c1 : Codec.Bytes M1)
    (c2 : Codec.Bytes M2) (pcall : AbstractView.PrivateCall Private)
    (st : AbstractView.StateProxy Private)
    (id : NodeID) (evt : Event) (u : PreprepareAPI.UnsealQ)
    (h : ∀ msg sigs, evt = .message msg sigs → (c1.dec msg).isSome =
        (c2.dec msg).isSome) :
    AbstractView.CommitReceiveTransitionOk c1 pcall st id evt u =
      AbstractView.CommitReceiveTransitionOk c2 pcall st id evt u := by
  cases evt with
  | message msg sigs =>
     simp only [AbstractView.CommitReceiveTransitionOk, h msg sigs rfl]
  | _ => rfl

theorem mv_new_view_receive_codec {Private M1 M2 : Type} (c1 : Codec.Bytes M1)
    (c2 : Codec.Bytes M2) (pcall : AbstractView.PrivateCall Private)
    (st : AbstractView.StateProxy Private)
    (id : NodeID) (evt : Event) (u : PreprepareAPI.UnsealQ)
    (e : ViewAPI.CheckPrepareCertificateQ)
    (h : ∀ msg sigs, evt = .message msg sigs → (c1.dec msg).isSome =
        (c2.dec msg).isSome) :
    AbstractView.NewViewReceiveTransitionOk c1 pcall st id evt u e =
      AbstractView.NewViewReceiveTransitionOk c2 pcall st id evt u e := by
  cases evt with
  | message msg sigs =>
    simp only [AbstractView.NewViewReceiveTransitionOk, h msg sigs rfl,
      mv_commit_receive_codec c1 c2 pcall st id _ u h]
  | _ => rfl

theorem mv_nextNodeLocal_codec {Private M1 M2 Nonce : Type}
    (pcall : AbstractView.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (c1 : Codec.Bytes M1)
    (c2 : Codec.Bytes M2) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (h : ∀ msg sigs, EnumeratedNetwork.transitionEvent crypto tr.base =
      .message msg sigs → (c1.dec msg).isSome = (c2.dec msg).isSome) :
    AbstractView.nextNodeLocal pcall crypto c1 st tr =
      AbstractView.nextNodeLocal pcall crypto c2 st tr := by
  unfold AbstractView.nextNodeLocal AbstractView.nextNodeViewProof
  simp only [mv_commit_receive_codec c1 c2 pcall st _ _ _ h,
    mv_new_view_receive_codec c1 c2 pcall st _ _ _ _ h]

theorem mv_nextNodes_codec {Private M1 M2 Nonce : Type}
    (pcall : AbstractView.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (c1 : Codec.Bytes M1)
    (c2 : Codec.Bytes M2) (st : AbstractView.StateProxy Private)
    (nodes : List (Option AbstractView.Node))
    (tr : AbstractView.Transition Private Nonce)
    (h : ∀ msg sigs, EnumeratedNetwork.transitionEvent crypto tr.base =
      .message msg sigs → (c1.dec msg).isSome = (c2.dec msg).isSome) :
    AbstractView.nextNodes pcall crypto c1 st nodes tr =
      AbstractView.nextNodes pcall crypto c2 st nodes tr := by
  unfold AbstractView.nextNodes
  simp only [mv_nextNodeLocal_codec pcall crypto c1 c2 st tr h]

theorem mv_base_at_global {M C NN : Type} (codec : Codec.Bytes (View × M))
    (d : Nat) (c : JoinProgram.MapContext View C)
    (l : EnumeratedNetwork.LocalTransition NN) (k : View) (g : EnumeratedNetwork.GlobalTransition)
    (h : JoinNetwork.baseTransitionAt codec (.local_ d c l) k = .global g) :
    g = .noop := by
  cases l with
  | timeout t => simp [JoinNetwork.baseTransitionAt] at h
  | interrupt =>
    simp only [JoinNetwork.baseTransitionAt] at h
    split_ifs at h <;> (injection h with e; exact e.symm)
  | message cr src m ps =>
    simp only [JoinNetwork.baseTransitionAt] at h
    split at h
    · split_ifs at h <;> (injection h with e; exact e.symm)
    · split_ifs at h <;> (injection h with e; exact e.symm)

theorem mv_extra_key_local {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st) (h2 : QueryValidity args)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (hd : dest < args.st.nodes.length) (hs : args.st.nodes[dest]!.isSome = true)
    (qy : Query) (view : View) (hx : Dafny.IMap.Mem args.st.extra view) :
    let spec := @AbstractView.spec P M Nonce
    let brtr := ProofBuilder.restrictTransition MultiviewImplementation.context
      args.crypto args.codec args.ctx0 args.qy args.tr.base
    let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
      { base := brtr, abs := args.tr.abs }
    ProofBuilder.treeOverNatVertexExtraKey spec args.crypto args.codec
      args.pcall0 args.st rtr (Dafny.IMap.get args.st.extra view hx) view =
    nextExtraView args ctx qy args.st.nodes args.st.nodes[dest]!.get!
      (Dafny.IMap.get args.st.extra view hx) view := by
  intro spec brtr rtr
  have hw := mv_wrap_base args h2 view
  obtain ⟨_, hn, hv⟩ := h1 view
  have hm : Dafny.IMap.Mem args.st.nodes[dest]!.get! view := hn dest ⟨hd, hs⟩
  unfold ProofBuilder.treeOverNatVertexExtraKey nextExtraView
  simp only [JoinNetwork.transitionAt, rtr]
  rw [hw]
  simp only [transitionV]
  have hshape :
      baseV args.crypto args.codec args.tr.base args.ctx0 args.qy view =
      .global .noop ∨
      ∃ c l', baseV args.crypto args.codec args.tr.base args.ctx0 args.qy view =
        .local_ dest c l' := by
    generalize hb :
        baseV args.crypto args.codec args.tr.base args.ctx0 args.qy view = b
    rw [hloc] at hb
    simp only [baseV] at hb
    rcases b with g | ⟨d, c, l'⟩
    · exact .inl (by rw [mv_base_at_global args.codec _ _ _ _ _ hb])
    · obtain ⟨_, _, e⟩ := mv_base_at_dest args.codec _ view d c l' hb
      injection e with e1
      exact .inr ⟨c, l', by rw [e1]⟩
  rcases hshape with hb | ⟨c, l', hb⟩
  · simp only [hb, AbstractView.nextExtra, proxy]
  · have hp := proxies_match args view dest ctx l hloc hd hs hx hm
        (by rw [hb]; trivial) h2 hn hv
    simp only at hp
    have hvn : (ProofBuilder.nodesOverNat args.st.nodes view)[dest]! =
        some (args.st.nodes[dest]!.get! view).get! := by
      rw [mv_nodesOverNat_bang args.st.nodes view hn]
      rcases hnd : args.st.nodes[dest]! with _ | m
      · rw [hnd] at hs; cases hs
      · rfl
    have hdec := fun msg sigs (he : EnumeratedNetwork.transitionEvent args.crypto
        (EnumeratedNetwork.Transition.local_ dest c l') = .message msg sigs) =>
      mv_base_at_message_dec args.codec _ view args.crypto msg sigs (by
        rw [← he, ← hb, hloc]; rfl)
    simp only [hb, spec, AbstractView.spec, AbstractView.nextBase_old,
      mv_nodesOverNat_length, hd, hvn,
      Option.isSome_some, and_self, not_true_eq_false, ite_false,
        Option.get!_some]
    rw [← hp]
    rw [mv_nextNodes_codec _ args.crypto args.codec
        (JoinProgram.codecAt args.codec view) _ _ _ hdec]
    simp only [proxy]

theorem mv_extra_key_invalid {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (hv : ¬ (dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true))
    (view : View) (extra : AbstractView.ExtraState P) :
    let spec := @AbstractView.spec P M Nonce
    let brtr := ProofBuilder.restrictTransition MultiviewImplementation.context
      args.crypto args.codec args.ctx0 args.qy args.tr.base
    let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
      { base := brtr, abs := args.tr.abs }
    ProofBuilder.treeOverNatVertexExtraKey spec args.crypto args.codec
      args.pcall0 args.st rtr extra view = extra := by
  intro spec brtr rtr
  obtain ⟨_, hn, _⟩ := h1 view
  unfold ProofBuilder.treeOverNatVertexExtraKey
  simp only [JoinNetwork.transitionAt, rtr]
  generalize hw :
      ProofBuilder.wrapTransition args.crypto args.codec _ args.st brtr = w
  have hshape : (∃ c' l', w = .local_ dest c' l') := by
    rw [← hw]
    simp only [brtr, hloc, ProofBuilder.restrictTransition]
    unfold ProofBuilder.wrapTransition
    cases l <;> dsimp only <;> split_ifs <;> exact ⟨_, _, rfl⟩
  obtain ⟨c', l', rfl⟩ := hshape
  have hvn : ¬ (dest < (ProofBuilder.nodesOverNat args.st.nodes view).length ∧
      (ProofBuilder.nodesOverNat args.st.nodes view)[dest]!.isSome = true) := by
    rw [mv_nodesOverNat_length, mv_nodesOverNat_bang args.st.nodes view hn,
        Option.isSome_map]
    exact hv
  generalize hb :
      JoinNetwork.baseTransitionAt args.codec (.local_ dest c' l') view = b
  rcases b with g | ⟨d, c, l''⟩
  · rw [mv_base_at_global args.codec _ _ _ _ _ hb]
  · obtain ⟨_, _, e⟩ := mv_base_at_dest args.codec _ view d c l'' hb
    injection e with e1; subst e1
    simp only [spec, AbstractView.spec, AbstractView.nextBase_old, hvn,
        not_false_eq_true, ite_true]

theorem mv_abs_next_local_extra {ES ET Nd Ctx Nonce : Type}
    (tickOk : ProofBuilder.AbstractState ES Nd → Prop)
    (nextExtra : ProofBuilder.AbstractState ES Nd →
      AbstractNetwork.Transition Ctx Nonce ET → ES)
    (nextNode : ProofBuilder.AbstractState ES Nd →
      AbstractNetwork.Transition Ctx Nonce ET → NodeID → Nd → Nd)
    (st : ProofBuilder.AbstractState ES Nd)
    (tr : AbstractNetwork.Transition Ctx Nonce ET)
    (d : Nat) (c : Ctx) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ d c l) :
    (ProofBuilder.next tickOk nextExtra nextNode st tr).extra =
      nextExtra st tr := by
  simp only [ProofBuilder.next, h]
  simp

theorem simplify_nextExtra {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st) (h2 : QueryValidity args) :
    let spec := @AbstractView.spec P M Nonce
    let tickp := ProofBuilder.TreeOverNatQueryTickOk spec

    let extra' := ProofBuilder.treeOverNatVertexExtra spec args.crypto
        args.codec args.pcall0
    let node' :=
      ProofBuilder.treeOverNatVertexNode spec args.crypto args.codec args.pcall0

    let brtr := ProofBuilder.restrictTransition MultiviewImplementation.context
      args.crypto args.codec args.ctx0 args.qy args.tr.base
    let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
      { base := brtr, abs := args.tr.abs }

    let lhs := ProofBuilder.next tickp extra' node' args.st rtr
    let rhs := next args

    lhs.extra = rhs.extra := by
  intro spec tickp extra' node' brtr rtr lhs rhs
  have htick := simplify_next_tickOk args h1 h2
  rcases hb : args.tr.base with g | ⟨dest, c, l⟩
  · have hg : ∀ (key : Nat) (extra : AbstractView.ExtraState P), g ≠ .noop →
        ProofBuilder.treeOverNatVertexExtraKey spec args.crypto args.codec
          args.pcall0 args.st rtr extra key = extra := by
      intro key extra hne
      unfold ProofBuilder.treeOverNatVertexExtraKey
      simp only [JoinNetwork.transitionAt, rtr, brtr, hb,
        ProofBuilder.restrictTransition,
        ProofBuilder.wrapTransition, JoinNetwork.baseTransitionAt]
      cases g
      · simp [spec, AbstractView.spec, AbstractView.nextBase_old]
      · simp [spec, AbstractView.spec, AbstractView.nextBase_old]
      · exact absurd rfl hne
    have hrtr : rtr = ⟨.global g, args.tr.abs⟩ := by
      simp only [rtr, brtr, hb, ProofBuilder.restrictTransition]
    have hE : g ≠ .noop →
        extra' args.st ⟨.global g, args.tr.abs⟩ = nextExtraGlobal args := by
      intro hne; rw [← hrtr]; funext key
      simp only [extra', ProofBuilder.treeOverNatVertexExtra, nextExtraGlobal]
      by_cases hx : Dafny.IMap.Mem args.st.extra key
      · simp only [hx, dite_true]; exact congrArg some (hg key _ hne)
      · simp only [hx, dite_false]
    have hR : g ≠ .noop → nextExtra args = nextExtraGlobal args := by
      intro _; simp only [nextExtra, hb]
    simp only [lhs, rhs, ProofBuilder.next, next, rtr, brtr, hb,
      ProofBuilder.restrictTransition]
    cases g with
    | noop => simp
    | stabilize =>
      simp only [Bool.false_eq_true, false_and, ite_false]
      exact (hE (by simp)).trans (hR (by simp)).symm
    | tick =>
      by_cases ht : TickOk args.st
      · have ht' : tickp args.st := htick.2 ht
        simp only [ht, ht', not_true_eq_false, and_false, ite_false]
        exact (hE (by simp)).trans (hR (by simp)).symm
      · have ht' : ¬ tickp args.st := fun h => ht (htick.1 h)
        simp [ht, ht']
  · have hrb : ∃ c' l', rtr.base = .local_ dest c' l' := by
      simp only [rtr, brtr, hb, ProofBuilder.restrictTransition];
          exact ⟨_, _, rfl⟩
    obtain ⟨c', l', hrb⟩ := hrb
    have hl : lhs.extra = extra' args.st rtr :=
      mv_abs_next_local_extra _ _ _ _ _ dest c' l' hrb
    have hr : rhs.extra = nextExtra args := by
      simp only [rhs, next, hb]
      simp
    rw [hl, hr]
    by_cases hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    · obtain ⟨q, hq⟩ :=
          Option.isSome_iff_exists.mp (h2.1.1 (by rw [hb]; exact hv))
      have hN : nextExtra args = nextExtraHelper args c q args.st.nodes
            args.st.nodes[dest]!.get! := by
        simp only [nextExtra, hb, hq, hv, and_self, ite_true]
      rw [hN]
      funext key
      simp only [extra', ProofBuilder.treeOverNatVertexExtra, nextExtraHelper]
      by_cases hx : Dafny.IMap.Mem args.st.extra key
      · simp only [hx, dite_true]
        exact congrArg some
            (mv_extra_key_local args h1 h2 dest c l hb hv.1 hv.2 q key hx)
      · simp only [hx, dite_false]
    · have hN : nextExtra args = args.st.extra := by
        rcases hq : args.qy with _ | q
        · simp only [nextExtra, hb, hq]
        · simp only [nextExtra, hb, hq, hv, ite_false]
      rw [hN]
      funext key
      simp only [extra', ProofBuilder.treeOverNatVertexExtra]
      by_cases hx : Dafny.IMap.Mem args.st.extra key
      · simp only [hx, dite_true]
        rw [mv_extra_key_invalid args h1 dest c l hb hv key]
        exact (Dafny.IMap.get_eq _ key hx).symm
      · simp only [hx, dite_false]
        simp only [Dafny.IMap.Mem, Option.isSome_iff_ne_none, not_not] at hx
        exact hx.symm

theorem mv_node_key_dest {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st) (h2 : QueryValidity args)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (hd : dest < args.st.nodes.length) (hs : args.st.nodes[dest]!.isSome = true)
    (qy : Query) (view : View) (hx : Dafny.IMap.Mem args.st.extra view)
    (hm : Dafny.IMap.Mem args.st.nodes[dest]!.get! view) :
    let spec := @AbstractView.spec P M Nonce
    let brtr := ProofBuilder.restrictTransition MultiviewImplementation.context
      args.crypto args.codec args.ctx0 args.qy args.tr.base
    let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
      { base := brtr, abs := args.tr.abs }
    ProofBuilder.treeOverNatVertexNodeKey spec args.crypto args.codec
      args.pcall0 args.st rtr dest (Dafny.IMap.get args.st.extra view hx)
      (Dafny.IMap.get args.st.nodes[dest]!.get! view hm) view =
    nextNodeView args (Dafny.IMap.get args.st.extra view hx) ctx qy
      args.st.nodes[dest]!.get! view := by
  intro spec brtr rtr
  have hw := mv_wrap_base args h2 view
  have hentry : Dafny.IMap.get args.st.nodes[dest]!.get! view hm =
      (args.st.nodes[dest]!.get! view).get! := by
    rw [Dafny.IMap.get_eq _ view hm]; rfl
  obtain ⟨_, hn, hv⟩ := h1 view
  unfold ProofBuilder.treeOverNatVertexNodeKey nextNodeView
  simp only [JoinNetwork.transitionAt, rtr]
  rw [hw]
  simp only [transitionV]
  generalize hb :
      baseV args.crypto args.codec args.tr.base args.ctx0 args.qy view = b
  rcases b with g | ⟨d, c, l'⟩
  · cases g <;> simp only [spec, AbstractView.spec, AbstractView.nextNode,
      proxy, hm, ite_true, hentry]
  · have hdd : d = dest := by
      rw [hloc] at hb
      simp only [baseV] at hb
      obtain ⟨_, _, e⟩ := mv_base_at_dest args.codec _ view d c l' hb
      injection e with e1; exact e1.symm
    subst hdd
    have hp := proxies_match args view d ctx l hloc hd hs hx hm
        (by rw [hb]; trivial) h2 hn hv
    simp only at hp
    simp only [spec, AbstractView.spec, AbstractView.nextNode,
      mv_nodesOverNat_length, hd, and_self, ite_true, hentry]
    rw [← hp]

theorem mv_state_eq {ES Nd : Type} (a b : ProofBuilder.AbstractState ES Nd)
    (h1 : a.stable = b.stable) (h2 : a.delay = b.delay) (h3 : a.time = b.time)
    (h4 : a.extra = b.extra) (h5 : a.nodes = b.nodes) : a = b := by
  cases a; cases b; simp_all

theorem simplify_next {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st) (h2 : QueryValidity args) :
    let spec := @AbstractView.spec P M Nonce
    let tickp := ProofBuilder.TreeOverNatQueryTickOk spec

    let extra' := ProofBuilder.treeOverNatVertexExtra spec args.crypto
        args.codec args.pcall0
    let node' :=
      ProofBuilder.treeOverNatVertexNode spec args.crypto args.codec args.pcall0

    let brtr := ProofBuilder.restrictTransition MultiviewImplementation.context
      args.crypto args.codec args.ctx0 args.qy args.tr.base
    let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
      { base := brtr, abs := args.tr.abs }

    (match args.tr.base with
     | .local_ dest _ _ =>
       dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true →
         node' args.st rtr dest args.st.nodes[dest]!.get! =
           (nextNodes args)[dest]!.get!
     | .global _ => True) ∧
    ProofBuilder.next tickp extra' node' args.st rtr =
        MultiviewRestriction.next args := by
  intro spec tickp extra' node' brtr rtr
  have hnode : (match args.tr.base with
     | .local_ dest _ _ =>
       dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true →
         node' args.st rtr dest args.st.nodes[dest]!.get! =
           (nextNodes args)[dest]!.get!
     | .global _ => True) := by
    split
    next dest c l hb =>
      intro hv
      obtain ⟨q, hq⟩ :=
          Option.isSome_iff_exists.mp (h2.1.1 (by rw [hb]; exact hv))
      have hn : (nextNodes args)[dest]! =
          some (nextNode args c q args.st.nodes[dest]!.get!) := by
        simp only [nextNodes, hb, hq, hv, and_self, ite_true]
        rw [getElem!_pos _ dest (by simpa using hv.1), List.getElem_set_self]
      rw [hn, Option.get!_some]
      funext key
      simp only [node', ProofBuilder.treeOverNatVertexNode, nextNode]
      by_cases hk : Dafny.IMap.Mem args.st.extra key ∧
          Dafny.IMap.Mem args.st.nodes[dest]!.get! key
      · simp only [hk, and_self, dite_true]
        exact congrArg some
            (mv_node_key_dest args h1 h2 dest c l hb hv.1 hv.2 q key hk.1 hk.2)
      · simp only [hk, dite_false]
    · trivial
  refine ⟨hnode, ?_⟩
  have htick := simplify_next_tickOk args h1 h2
  apply mv_state_eq
  rotate_left 3
  · exact simplify_nextExtra args h1 h2
  · exact simplify_nextNodes args h1 h2 hnode
  all_goals
    rcases hb : args.tr.base with g | ⟨dest, c, l⟩
    · simp only [ProofBuilder.next, MultiviewRestriction.next, rtr, brtr, hb,
                 ProofBuilder.restrictTransition]
      cases g with
      | tick =>
        by_cases ht : TickOk args.st
        · have ht' : tickp args.st := htick.2 ht
          simp [ht, ht']
        · have ht' : ¬ tickp args.st := fun h => ht (htick.1 h)
          simp [ht, ht']
      | _ => simp
    · simp only [ProofBuilder.next, MultiviewRestriction.next, rtr, brtr, hb,
                 ProofBuilder.restrictTransition]
      simp

end MultiviewRestriction
