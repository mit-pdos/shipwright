import Lib4H.HSViewChangeVote.ReachableState

open Runtime (NodeID Time Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace HSViewChangeRemoveNetwork

theorem voterIDs_union
    (xs : List (NodeID × HSViewChangeVoteImplementation.Record))
    (ys : List (NodeID × HSViewChangeVoteImplementation.Record)) :
    HSViewChangeVoteImplementation.voterIDs (xs ++ ys) =
      HSViewChangeVoteImplementation.voterIDs xs ∪
        HSViewChangeVoteImplementation.voterIDs ys := by
  ext x
  simp only [HSViewChangeVoteImplementation.voterIDs, Finset.mem_union,
    Dafny.Set.mem_ofFn, List.length_append]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i < xs.length
    · left; exact ⟨i, h, by simp [List.getElem?_append_left h]⟩
    · right; refine ⟨i - xs.length, by omega, ?_⟩
      simp [List.getElem?_append_right (Nat.le_of_not_lt h)]
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, by omega, by simp [List.getElem?_append_left hi]⟩
    · refine ⟨xs.length + i, by omega, ?_⟩
      simp [List.getElem?_append_right]

theorem NodeStep.voterPartition_count_filter (size : Nat)
    (voters : List (NodeID × HSViewChangeVoteImplementation.Record)) :
    Partition.count (voterPartition size voters) = ((Finset.range size).filter
        (fun i => i ∈ HSViewChangeVoteImplementation.voterIDs voters)).card := by
  rw [count_eq_card]
  congr 1
  ext x
  simp only [voterPartition, Dafny.Seq.length_gen, Finset.mem_filter,
      Finset.mem_range]
  constructor
  · rintro ⟨hx, hv⟩
    rw [Dafny.Seq.getElem!_gen _ _ x hx] at hv
    exact ⟨hx, by simpa using hv⟩
  · rintro ⟨hx, hv⟩
    rw [Dafny.Seq.getElem!_gen _ _ x hx]
    exact ⟨hx, by simpa using hv⟩

theorem increment_voterPartition (size : NodeID)
    (voters : List (NodeID × HSViewChangeVoteImplementation.Record))
    (voter : NodeID) (rec : HSViewChangeVoteImplementation.Record)
    (h1 : voter ∉ HSViewChangeVoteImplementation.voterIDs voters)
    (h2 : voter < size) :
    Partition.count (voterPartition size (voters ++ [(voter, rec)])) =
      Partition.count (voterPartition size voters) + 1 := by
  rw [NodeStep.voterPartition_count_filter,
      NodeStep.voterPartition_count_filter]
  have hs : HSViewChangeVoteImplementation.voterIDs [(voter, rec)] = {voter} := by
    ext x; simp [HSViewChangeVoteImplementation.voterIDs, eq_comm]
  have : (Finset.range size).filter
        (fun i => i ∈ HSViewChangeVoteImplementation.voterIDs
            (voters ++ [(voter, rec)])) =
      insert voter ((Finset.range size).filter
        (fun i => i ∈ HSViewChangeVoteImplementation.voterIDs voters)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    rw [voterIDs_union, hs, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hv | rfl⟩
      · exact Or.inr ⟨hx, hv⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hx, hv⟩)
      · exact ⟨h2, Or.inr rfl⟩
      · exact ⟨hx, Or.inl hv⟩
  rw [this, Finset.card_insert_of_notMem]
  simp [h1]

theorem convert_seqHonest (nodes : List
        (Option (HSViewChangeVoteImplementation.Node LazySignature)))
    (id : NodeID) (h : id < nodes.length) :
    (AbstractHSViewChangeVote.seqHonest nodes)[id]! =
      (EnumeratedNetwork.honestNodes nodes)[id]! := by
  have _h :=
      h
  rfl

theorem NodeStep.interpretNodes_length_n
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) :
    (ProofBuilder.interpretNodes interpretNode codec cparams st).length =
      st.nodes.length := by
  simp [ProofBuilder.interpretNodes]

theorem NodeStep.interpretNodes_get_n
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (i : Nat) (hi : i < st.nodes.length) :
    (ProofBuilder.interpretNodes interpretNode codec cparams st)[i]! =
      match st.nodes[i]! with
      | none => none
      | some n => some (interpretNode codec cparams st i n) := by
  rw [getElem!_pos _ i (by simpa [ProofBuilder.interpretNodes] using hi),
    getElem!_pos _ i hi]
  simp only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen,
      Fin.getElem_fin]
  rcases st.nodes[i]'hi with _ | n <;> simp

theorem NodeStep.seqHonest_get_n {T : Type} (nodes : List (Option T)) (i : Nat)
    (hi : i < nodes.length) :
    (AbstractHSViewChangeVote.seqHonest nodes)[i]! = nodes[i]!.isSome := by
  rw [getElem!_pos _ i
    (by simpa [AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes] using hi),
    getElem!_pos _ i hi]
  simp [AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes]

theorem NodeStep.nodesSent_get_n
    (nodes : List (Option AbstractHSViewChangeVote.Node)) (i : Nat)
    (hi : i < nodes.length) : (AbstractHSViewChangeVote.nodesSent nodes)[i]! =
      (nodes[i]!.isSome && nodes[i]!.get!.send.isSome) := by
  rw [getElem!_pos _ i (by simpa [AbstractHSViewChangeVote.nodesSent] using hi),
    getElem!_pos _ i hi]
  simp [AbstractHSViewChangeVote.nodesSent]

theorem honest_view_partition_contains_sent {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (votes : Dafny.Map NodeID
      (HSViewChangeVoteImplementation.Record × ViewValue))
    (voters : List (NodeID × HSViewChangeVoteImplementation.Record))
    (h1 : Invar crypto codec cparams st)
    (h2 : NodeVotersInvar crypto codec st votes voters) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let hpart := AbstractHSViewChangeVote.seqHonest ast.nodes
    let vpart := voterPartition st.nodes.length voters
    Partition.sub_ (Partition.and_ hpart vpart)
      (AbstractHSViewChangeVote.nodesSent ast.nodes) := by
  intro ast hpart vpart
  have hlen := NodeStep.interpretNodes_length_n codec cparams st
  have hsig : SignedEnvelopesInvar codec st := h1.2.1
  apply Partition.sub_and_of_pointwise _ _ _ st.nodes.length
  · simp [hpart, ast, EnumeratedNetwork.honestNodes, ProofBuilder.interpretStateExtra,
        hlen]
  · simp [vpart, voterPartition]
  · simp [ast, AbstractHSViewChangeVote.nodesSent,
        ProofBuilder.interpretStateExtra, hlen]
  intro i hi hh hv
  have hlen' : i < ast.nodes.length := by
    simp [ast, ProofBuilder.interpretStateExtra, hlen, hi]
  simp only [hpart] at hh
  rw [NodeStep.seqHonest_get_n _ i hlen'] at hh
  have hsome : st.nodes[i]!.isSome := by
    simp only [ast, ProofBuilder.interpretStateExtra] at hh
    rw [NodeStep.interpretNodes_get_n codec cparams st i hi] at hh
    rcases h : st.nodes[i]! with _ | n <;> simp_all
  simp only [vpart, voterPartition] at hv
  rw [Dafny.Seq.getElem!_gen _ _ i hi] at hv
  have hv' :
      i ∈ HSViewChangeVoteImplementation.voterIDs voters := by simpa using hv
  simp only [HSViewChangeVoteImplementation.voterIDs, Dafny.Set.mem_ofFn] at hv'
  obtain ⟨idx, hidx, hsrc⟩ := hv'
  have hver := (h2 idx hidx).1
  simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hver
  have henv : ({ src := i, msg := voters[idx]!.2.raw } : EnumeratedNetwork.Envelope) ∈
      st.sched.signed := by
    have := hver.2
    rw [hsrc] at this
    apply this
    refine ⟨by simp [EnumeratedNetwork.honestNodes]; exact hi, ?_⟩
    rw [getElem!_pos _ i (by simp [EnumeratedNetwork.honestNodes]; exact hi)]
    simp only [EnumeratedNetwork.honestNodes, List.getElem_map]
    rw [getElem!_pos _ i hi] at hsome
    exact hsome
  have hs := hsig { src := i, msg := voters[idx]!.2.raw } ⟨henv, hi, hsome⟩
  rw [NodeStep.nodesSent_get_n _ i hlen']
  simp only [ast, ProofBuilder.interpretStateExtra]
  rw [NodeStep.interpretNodes_get_n codec cparams st i hi]
  rcases h : st.nodes[i]! with _ | n
  · simp [h] at hsome
  · simp only [h, Option.get!_some] at hs
    simp [interpretNode, hs.1]

theorem NodeStep.gci_valid_n (size : NodeID)
    (voters : List (NodeID × HSViewChangeVoteImplementation.Record))
    (idx : Nat) (h1 : idx < voters.length) (h2 : voters[idx]!.1 < size) :
    HSViewChangeVoteImplementation.greatestCertificateIndex size voters <
      voters.length := by
  induction voters generalizing idx with
  | nil => simp at h1
  | cons a t ih =>
    rw [HSViewChangeVoteImplementation.greatestCertificateIndex]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.drop_succ_cons,
      List.drop_zero, List.getElem_cons_zero, decide_eq_true_eq]
    split_ifs with hm ha <;> try simp
    · cases idx with
      | zero => simp at h2; exact absurd h2 ha
      | succ k =>
        have := ih k (by simp at h1; omega) (by simpa using h2)
        omega
    all_goals omega

theorem NodeStep.abs_nextNodes_n {ES ET N C NN : Type}
    (tickOk : ProofBuilder.AbstractState ES N → Prop)
    (ne : ProofBuilder.AbstractState ES N →
      AbstractNetwork.Transition C NN ET → ES)
    (nn : ProofBuilder.AbstractState ES N →
      AbstractNetwork.Transition C NN ET → NodeID → N → N)
    (ast : ProofBuilder.AbstractState ES N)
    (atr : AbstractNetwork.Transition C NN ET) :
    (ProofBuilder.next tickOk ne nn ast atr).nodes =
      match atr.base with
      | .local_ .. => ProofBuilder.nextNodes nn ast atr
      | _ => ast.nodes := by
  unfold ProofBuilder.next
  rcases h : atr.base with g | ⟨dest, ctx, l⟩
  · split_ifs
    · rfl
    · rcases g <;> rfl
  · simp

theorem NodeStep.abs_nextNodes_get_n {ES ET N C NN : Type}
    (nn : ProofBuilder.AbstractState ES N →
      AbstractNetwork.Transition C NN ET → NodeID → N → N)
    (ast : ProofBuilder.AbstractState ES N)
    (atr : AbstractNetwork.Transition C NN ET)
    (i : Nat) (hi : i < ast.nodes.length) :
    (ProofBuilder.nextNodes nn ast atr)[i]! =
      match ast.nodes[i]! with
      | some n => some (nn ast atr i n)
      | none => none := by
  rw [getElem!_pos _ i (by simpa [ProofBuilder.nextNodes] using hi),
      getElem!_pos _ i hi]
  simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
  rcases ast.nodes[i] with _ | n <;> rfl

theorem NodeStep.ns_length_n {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce) :
    (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st
      tr).nodes.length = st.nodes.length :=
  (NetworkSimplification.nextState_facts crypto _ _ st tr).2.2.1

theorem NodeStep.ns_is_some_n {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State)
    (tr : HSViewChangeNetwork.Transition Nonce) (i : Nat) :
    (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st
      tr).nodes[i]!.isSome = st.nodes[i]!.isSome := by
  have hm := ProofBuilder.nextState_map_isSome crypto
    addr (HSViewChangeVoteImplementation.program.handle codec) st tr
  have hl := NodeStep.ns_length_n (addr := addr) crypto codec st tr
  by_cases hi : i < st.nodes.length
  · rw [getElem!_pos _ i (by omega), getElem!_pos _ i hi]
    have := congrArg (fun l => l[i]?) hm
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi]
        at this
    simpa using this
  · rw [getElem!_neg _ i (by omega), getElem!_neg _ i hi]

theorem NodeStep.interpretNode_donet_n
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st st' : HSViewChangeNetwork.State) (i : Nat)
    (node : HSViewChangeVoteImplementation.Node LazySignature)
    (h : (if i ∈ st'.sched.donet then st'.sched.donet.get! i else 0) =
      (if i ∈ st.sched.donet then st.sched.donet.get! i else 0)) :
    interpretNode codec cparams st' i node =
      interpretNode codec cparams st i node := by
  simp only [interpretNode, h]

theorem NodeStep.schedHandle_donet_other_n {Nonce : Type}
    (sched : EnumeratedNetwork.Schedule)
    (tr : HSViewChangeNetwork.Transition Nonce) (i : Nat)
    (h : match tr with | .local_ dest _ _ => i ≠ dest | _ => True) :
    (if i ∈ (EnumeratedNetwork.schedHandle sched tr).donet then (EnumeratedNetwork.schedHandle sched
                                                       tr).donet.get! i
      else 0) = (if i ∈ sched.donet then sched.donet.get! i else 0) := by
  have hg : (EnumeratedNetwork.schedHandle sched tr).donet.get? i =
      sched.donet.get? i := by
    rcases tr with g | ⟨dest, ctx, l⟩
    · rfl
    · rcases l with _ | time | _
      · rfl
      · simp only at h
        simp only [EnumeratedNetwork.schedHandle]
        split_ifs
        · exact Dafny.Map.get?_insert_of_ne _ _ _ _ h
        · rfl
        · rfl
      · rfl
  simp only [Dafny.Map.mem_iff_get?_isSome, Dafny.Map.get!, hg]

theorem NodeStep.filter_local_n {N C NN : Type} (st : EnumeratedNetwork.State N)
    (dest : Nat) (ctx : C) (l : EnumeratedNetwork.LocalTransition NN) :
    NetworkAbstraction.filterTransition st (.local_ dest ctx l) =
      .local_ dest ctx l := by
  simp [NetworkAbstraction.filterTransition]

theorem NodeStep.filter_global_n {N C NN : Type} (st : EnumeratedNetwork.State N)
    (g : EnumeratedNetwork.GlobalTransition) :
    ∃ g', NetworkAbstraction.filterTransition (Ctx := C) (Nonce := NN) st
      (.global g) = .global g' := by
  unfold NetworkAbstraction.filterTransition
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem NodeStep.local_step_handle_n {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State)
    (dest : Nat) (ctx : HSViewChangeVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (n : HSViewChangeVoteImplementation.Node LazySignature)
    (hd : dest < st.nodes.length) (hn : st.nodes[dest]! = some n)
    (hok : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l)) :
    (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st
      (.local_ dest ctx l)).nodes[dest]! =
      some (HSViewChangeVoteImplementation.handle codec n
        { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
            st.sched.signed
            (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
          env := ∅, ctx := ctx,
          evt := EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) }).1 := by
  unfold EnumeratedNetwork.nextState
  simp only [hok, not_true_eq_false, dite_false]
  rw [getElem!_pos _ dest (by simpa using hd)]
  simp only [List.getElem_set_self, Option.some.injEq]
  have : st.nodes[dest]!.get hok.2.1 = n := by simp [hn]
  rw [this]
  rfl

theorem NodeStep.local_step_n {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State)
    (dest : Nat) (ctx : HSViewChangeVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (n : HSViewChangeVoteImplementation.Node LazySignature)
    (hd : dest < st.nodes.length) (hn : st.nodes[dest]! = some n)
    (hok : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l))
    (hD : NodesAtDir crypto addr st) : (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st
      (.local_ dest ctx l)).nodes[dest]! =
      some (HSViewChangeVoteImplementation.handleHelper codec n
        { sys := idProcedures crypto addr (EnumeratedNetwork.honestNodes st.nodes)
            st.sched.signed
            (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
          env := ∅, ctx := ctx,
          evt := EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) }).1 := by
  rw [NodeStep.local_step_handle_n crypto (addr := addr) codec st dest ctx l n hd hn hok,
    handle_procedures_at crypto (addr := addr) codec st hD dest n hn]

theorem NodeStep.interruptWakeOk_n {Private Nonce : Type}
    (node : AbstractHSViewChangeVote.Node)
    (dest : Nat) (ctx : HSViewChangeVoteAPI.Context)
    (x : AbstractHSViewChangeVote.ExtraTransition Private) :
    AbstractHSViewChangeVote.InterruptWakeOk (Nonce := Nonce) node
      { base := .local_ dest ctx .interrupt, abs := x } ↔
      node.vproof.isNone ∧
        (match ctx.interrupt () with | .wake _ _ _ => True | _ => False) := by
  simp only [AbstractHSViewChangeVote.InterruptWakeOk, true_and]
  exact Iff.rfl

theorem NodeStep.handle_timeout_n {Env LazySig : Type}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (n : HSViewChangeVoteImplementation.Node LazySig)
    (rt : NodeRuntime.Input Env HSViewChangeVoteAPI.Context LazySig)
    (etime : Time) (he : rt.evt = .timeout etime) : (n.vproof.isNone →
        (HSViewChangeVoteImplementation.handleHelper codec n rt).1 = n) ∧
    (n.vproof.isSome →
      (HSViewChangeVoteImplementation.handleHelper codec n rt).1.vproof =
        n.vproof ∧
      (HSViewChangeVoteImplementation.handleHelper codec n rt).1.cert = n.cert ∧
      (HSViewChangeVoteImplementation.handleHelper codec n rt).1.start = n.start ∧
      (HSViewChangeVoteImplementation.handleHelper codec n rt).1.time =
        (if etime > n.time then etime else n.time) ∧
      (HSViewChangeVoteImplementation.handleHelper codec n rt).1.send =
        (if rt.ctx.left () = false ∧ n.send.isNone ∧
            n.start + ProtocolDefinitions.duration
            n.params.duration0 n.params.size (rt.ctx.failures ()) <
              (if etime > n.time then etime else n.time) then
          some (if (rt.ctx.getPrepareCertificate ()).isSome then rt.ctx.getPrepareCertificate ()
            else if n.vproof.get!.2.2.isSome then some
                                                                  (n.vproof.get!.2.2.get!, n.vproof.get!.2.1)
            else none)
        else n.send)) := by
  simp only [HSViewChangeVoteImplementation.handleHelper, he]
  constructor
  · intro hv
    have : n.vproof.isSome = false := by simpa using hv
    simp [this]
  · intro hv
    have hv' : n.vproof.isNone = false := by simpa using hv
    simp only [hv, hv', ↓reduceIte, ProtocolDefinitions.expired, Bool.and_true,
        Bool.false_eq_true]
    by_cases hA :
        (!rt.ctx.left () && n.send.isNone &&
          decide (n.start + ProtocolDefinitions.duration
        n.params.duration0 n.params.size (rt.ctx.failures ()) <
          if etime > n.time then etime else n.time)) = true
    · have hA' := hA
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        and_assoc] at hA'
      simp only [hA', and_self, ↓reduceIte]
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      rcases rt.ctx.getPrepareCertificate () <;> rfl
    · have hA' := hA
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        and_assoc] at hA'
      simp only [hA, hA', Bool.false_eq_true, ↓reduceIte]
      by_cases hB :
          (!rt.ctx.left () && n.send.isSome &&
            decide (n.sent + ProtocolDefinitions.duration
          n.params.duration0 n.params.size (rt.ctx.failures ()) <
            if etime > n.time then etime else n.time)) = true
      · simp only [hB, ↓reduceIte, and_self]
      · simp only [hB, Bool.false_eq_true, ↓reduceIte, and_self]

theorem NodeStep.nextNodeLocal_timeout_n {Private Message Nonce : Type}
    (vv : AbstractHSViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (stp : AbstractHSViewChangeVote.StateProxy Private)
    (dest : Nat) (ctx : HSViewChangeVoteAPI.Context) (etime : Time)
    (x : AbstractHSViewChangeVote.ExtraTransition Private) :
    AbstractHSViewChangeVote.nextNodeLocal vv crypto codec stp
        { base := .local_ dest ctx (.timeout etime), abs := x } =
      if etime ≤ stp.time then
        if ctx.left () = false ∧ stp.node.send.isNone ∧
            stp.node.vproof.isSome ∧
            stp.node.start + ProtocolDefinitions.duration
              stp.extra.params.duration0 stp.size
              (ctx.failures ()) <
              (if etime > stp.node.time then etime else stp.node.time) then
          { stp.node with
            time := if etime > stp.node.time then etime else stp.node.time
            send := some (if (ctx.getPrepareCertificate ()).isSome then ctx.getPrepareCertificate ()
              else if stp.node.vproof.get!.2.2.isSome then
                some (stp.node.vproof.get!.2.2.get!,
                    stp.node.vproof.get!.2.1) else none) }
        else { stp.node with
          time := if etime > stp.node.time then etime else stp.node.time }
      else stp.node := by
  simp only [AbstractHSViewChangeVote.nextNodeLocal,
    AbstractHSViewChangeVote.InterruptWakeOk,
    AbstractHSViewChangeVote.TimeoutOk, AbstractHSViewChangeVote.NodeFirstSendOk,
    AbstractHSViewChangeVote.stepFailures, false_and,
    ↓reduceIte]
  by_cases h : etime ≤ stp.time
  · simp only [h, ↓reduceIte, true_and]
    by_cases hv : stp.node.vproof.isSome
    · have hv' : stp.node.vproof.isNone = false := by simpa using hv
      simp only [hv, hv', Bool.false_eq_true, ↓reduceIte, and_true, true_and,
        Bool.not_eq_true]
    · simp [hv]
  · simp [h]

theorem NodeStep.schedHandle_timeout_lookup_n {Nonce : Type}
    (sched : EnumeratedNetwork.Schedule) (dest : Nat)
    (ctx : HSViewChangeVoteAPI.Context) (etime : Time)
    (hle : etime ≤ sched.time) :
    let sched' := EnumeratedNetwork.schedHandle sched
      (EnumeratedNetwork.Transition.local_ (Nonce := Nonce) dest ctx (.timeout etime))
    (if dest ∈ sched'.donet then sched'.donet.get! dest else 0) =
      (if (if dest ∈ sched.donet then sched.donet.get! dest else 0) < etime then etime
        else (if dest ∈ sched.donet then sched.donet.get! dest else 0)) := by
  intro sched'
  simp only [sched', EnumeratedNetwork.schedHandle, hle, ↓reduceIte]
  by_cases hm : dest ∈ sched.donet
  · by_cases hg : etime > sched.donet.get! dest
    · simp only [hm, not_true_eq_false, false_or, hg, ↓reduceIte,
          Dafny.Map.mem_insert, true_or]
      simp [Dafny.Map.get!]
    · simp only [hm, not_true_eq_false, hg, or_self, ↓reduceIte]
  · simp only [hm, not_false_eq_true, true_or, ↓reduceIte, Dafny.Map.mem_insert,
      Dafny.Map.get!, Dafny.Map.get?_insert, Option.get!_some]
    rcases Nat.eq_zero_or_pos etime with h0 | h0
    · simp [h0]
    · simp [h0]

theorem NodeStep.handle_message_ignore_n {Env LazySig : Type}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (n : HSViewChangeVoteImplementation.Node LazySig)
    (rt : NodeRuntime.Input Env HSViewChangeVoteAPI.Context LazySig)
    (emsg : Runtime.Message)
    (esigs : List Signature) (he : rt.evt = .message emsg esigs)
    (h : match codec.dec emsg with
      | some (.vote src raw _) =>
        src ∈ n.votes ∨ src ≥ n.params.size ∨ esigs.length ≠ 1 ∨
        (match codec.dec raw with | some (.rawVote _) => False | _ => True)
      | some (.entry proof) =>
        n.vproof.isSome ∨ rt.ctx.checkViewProof proof () ≠ true
      | _ => True) :
    (HSViewChangeVoteImplementation.handleHelper codec n rt).1 = n := by
  simp only [HSViewChangeVoteImplementation.handleHelper, he]
  rcases hd : codec.dec emsg with _ | ⟨pcert | ⟨src, raw, proof⟩ | proof⟩
  · rfl
  · rfl
  · rw [hd] at h
    simp only at h ⊢
    by_cases c1 : src ∈ n.votes
    · simp [c1]
    by_cases c2 : src ≥ n.params.size
    · simp [c1, c2]
    by_cases c3 : esigs.length ≠ 1
    · simp [c1, c2, c3]
    rcases hr : codec.dec raw with _ | ⟨pcert | _ | _⟩
    · simp [c1, c2, c3]
    · exfalso; rw [hr] at h; simp only [or_false] at h; tauto
    · simp [c1, c2, c3]
    · simp [c1, c2, c3]
  · rw [hd] at h
    simp only at h ⊢
    cases hv : n.vproof <;> simp_all

theorem NodeStep.handle_message_vote_n {Env LazySig : Type}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (n : HSViewChangeVoteImplementation.Node LazySig)
    (rt : NodeRuntime.Input Env HSViewChangeVoteAPI.Context LazySig)
    (emsg : Runtime.Message) (esigs : List Signature) (src : NodeID)
    (raw : Runtime.Message) (proof : ViewProof)
    (pcert : Option ValueCertificate) (he : rt.evt = .message emsg esigs)
    (hd : codec.dec emsg = some (.vote src raw proof))
    (c1 : src ∉ n.votes) (c2 : src < n.params.size) (c3 : esigs.length = 1)
    (hr : codec.dec raw = some (.rawVote pcert)) :
    let r := (HSViewChangeVoteImplementation.handleHelper codec n rt).1
    let ok := rt.sys.verify src raw esigs[0]! () = true ∧
      (n.vproof.isSome = true ∨ rt.ctx.checkViewProof proof () = true)
    let vproof' := if n.vproof.isSome then n.vproof else
      some (proof, (match rt.ctx.interrupt () with
        | .wake _ val ocert => (val, ocert)
        | .noop => (none, none)).1, (match rt.ctx.interrupt () with
        | .wake _ val ocert => (val, ocert)
        | .noop => (none, none)).2)
    let start' := if n.vproof.isNone then
      (if rt.sys.clock () > n.time then rt.sys.clock () else n.time) else
        n.start
    let counted :=
        pcert.isNone ∨ (rt.ctx.checkPrepareCertificate pcert.get! ()).isSome
    let g := rt.ctx.getPrepareCertificate ()
    let pcert0 := if g.isSome then g else
      (if vproof'.get!.2.2.isSome then
          some (vproof'.get!.2.2.get!, vproof'.get!.2.1) else none)
    (¬ ok → r = n) ∧
    (ok → r.vproof = vproof' ∧ r.start = start' ∧
      (¬ counted → r.cert = n.cert ∧ r.send = n.send ∧ r.voters = n.voters ∧
        r.votes = n.votes) ∧
      (counted →
        r.cert.isSome = (n.cert.isSome || Quorum.supermajority n.params.size
          (n.voters.length + 1)) ∧
        r.send = (if Quorum.superminority n.params.size (n.voters.length + 1) ∧
          n.send.isNone
          then some pcert0 else n.send) ∧
        r.votes =
          n.votes.insert src ({ raw := raw, pcert := pcert, sig := esigs[0]! },
          if pcert.isSome then
            (rt.ctx.checkPrepareCertificate pcert.get! ()).get! else
             none))) := by
  intro r ok vproof' start' counted g pcert0
  have c2' : ¬ src ≥ n.params.size := Nat.not_le.mpr c2
  simp only [r, ok, vproof', start', counted, pcert0, g,
    HSViewChangeVoteImplementation.handleHelper,
    HSViewChangeVoteImplementation.enterBy,
    he, hd, c1, c2', c3, hr, ne_eq, not_true_eq_false, ↓reduceIte,
      List.length_append,
    List.length_singleton, apply_ite Prod.fst]
  generalize rt.ctx.getPrepareCertificate () = gp
  generalize rt.sys.clock () = clk
  generalize rt.sys.verify src raw esigs[0]! () = bv
  generalize rt.ctx.checkViewProof proof = cvp
  generalize rt.ctx.checkPrepareCertificate = cpc
  generalize rt.ctx.interrupt () = ir
  have hok3 :
      (if n.vproof.isSome = true then RuntimeLibrary.futureTrue else cvp) () =
      (n.vproof.isSome || cvp ()) := by
    cases n.vproof.isSome <;> rfl
  have hok2 : (!(!pcert.isSome || ((if pcert.isSome = true then cpc pcert.get!
      else RuntimeLibrary.futureNone) ()).isSome)) =
      !(pcert.isNone || (cpc pcert.get! ()).isSome) := by
    cases pcert <;> rfl
  simp only [hok3, hok2]
  by_cases hok : bv = true ∧ (n.vproof.isSome = true ∨ cvp () = true)
  · have hb' : (bv && (n.vproof.isSome || cvp ())) = true := by
      simpa only [Bool.and_eq_true, Bool.or_eq_true] using hok
    simp only [hb', ↓reduceIte]
    refine ⟨fun h => absurd hok h, fun _ => ?_⟩
    by_cases hc : pcert.isNone = true ∨ (cpc pcert.get! ()).isSome = true
    · have hc' : (!(pcert.isNone || (cpc pcert.get! ()).isSome)) = false := by
        simpa only [Bool.not_eq_false', Bool.or_eq_true] using hc
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      by_cases hnv :
          (Quorum.superminority n.params.size (n.voters.length + 1) &&
          n.send.isNone) = true
      · have hnv' : Quorum.superminority n.params.size (n.voters.length + 1) =
            true ∧
            n.send.isNone = true := by simpa only [Bool.and_eq_true] using hnv
        simp only [hnv', and_self, ↓reduceIte]
        refine ⟨?_, ?_, fun h => absurd hc h, fun _ => ⟨?_, ?_, ?_⟩⟩
        · cases ir <;> rfl
        · cases n.vproof.isNone <;> simp only [Bool.true_and, Bool.false_and,
            decide_eq_true_eq, ↓reduceIte, Bool.false_eq_true]
        · cases Quorum.supermajority n.params.size (n.voters.length + 1) <;>
            rcases n.cert <;> rfl
        · cases ir <;> rcases gp <;> rfl
        · cases pcert <;> rfl
      · have hnv' :
            ¬ (Quorum.superminority n.params.size (n.voters.length + 1) = true ∧
            n.send.isNone = true) := by simpa only [Bool.and_eq_true] using hnv
        simp only [hnv, hnv', Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_, fun h => absurd hc h, fun _ => ⟨?_, trivial, ?_⟩⟩
        · cases ir <;> rfl
        · cases n.vproof.isNone <;> simp only [Bool.true_and,
            decide_eq_true_eq, ↓reduceIte, Bool.false_eq_true]
        · cases Quorum.supermajority n.params.size (n.voters.length + 1) <;>
            rcases n.cert <;> rfl
        · cases pcert <;> rfl
    · have hc' : (!(pcert.isNone || (cpc pcert.get! ()).isSome)) = true := by
        simpa only [Bool.not_eq_true', Bool.or_eq_false_iff, not_or,
            Bool.not_eq_true] using hc
      simp only [hc', ↓reduceIte]
      refine ⟨?_, ?_, fun _ => ⟨trivial, trivial, trivial, trivial⟩,
          fun h => absurd h hc⟩
      · cases ir <;> rfl
      · cases n.vproof.isNone <;> simp only [Bool.true_and,
          decide_eq_true_eq, ↓reduceIte, Bool.false_eq_true]
  · have hb' : (bv && (n.vproof.isSome || cvp ())) = false := by
      simpa only [Bool.and_eq_true, Bool.or_eq_true, Bool.eq_false_iff, ne_eq]
          using hok
    simp only [hb', Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun _ => trivial, fun h => absurd h hok⟩

theorem NodeStep.dec_enc_n
    {codec : Codec.Bytes HSViewChangeVoteImplementation.Message}
    (h : Codec.Invertible codec) (x : HSViewChangeVoteImplementation.Message) :
    codec.dec (codec.enc x) = some x := by
  simpa [Codec.invertibleFor] using h x

theorem NodeStep.verify_send_iff_n {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (src : Nat) (raw : Runtime.Message)
    (pcert : Option ValueCertificate)
    (sn : HSViewChangeVoteImplementation.Node LazySignature)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hsrc : src < st.nodes.length) (hsn : st.nodes[src]! = some sn)
    (hr : codec.dec raw = some (.rawVote pcert)) :
    ({ src := src, msg := raw } : EnumeratedNetwork.Envelope) ∈ st.sched.signed ↔
      (sn.send.isSome = true ∧ CheckAuthentic codec raw pcert ∧
        pcert.isSome = sn.send.get!.isSome ∧
        (pcert.isSome = true → pcert.get! = sn.send.get!.get!.1)) := by
  have hni : NodeInvar crypto codec st src sn := by
    have := h2.1 src ⟨hsrc, by simp [hsn]⟩; simpa [hsn] using this
  obtain ⟨-, -, -, -, -, -, -, i8, -⟩ := hni
  constructor
  · intro henv
    have hs := h2.2.1 { src := src, msg := raw } ⟨henv, hsrc, by simp [hsn]⟩
    simp only [hsn, Option.get!_some] at hs
    obtain ⟨hss, hm⟩ := hs
    rw [hm, NodeStep.dec_enc_n h1] at hr
    simp only [rawVote, Option.some.injEq,
      HSViewChangeVoteImplementation.Message.rawVote.injEq] at hr
    subst hr
    refine ⟨hss, by simp [CheckAuthentic, hm, rawVote], ?_, ?_⟩
    · rcases sn.send.get! with _ | ⟨c, v⟩ <;> simp [unwrapCert]
    · rcases sn.send.get! with _ | ⟨c, v⟩ <;> simp [unwrapCert]
  · rintro ⟨hss, hauth, hiso, hget⟩
    have henv := i8 hss
    have : codec.enc (rawVote sn.send.get!) = raw := by
      simp only [CheckAuthentic] at hauth
      rw [hauth, rawVote]
      congr 2
      rcases hp : pcert with _ | c
      · rw [hp] at hiso; simp at hiso
        rcases hs : sn.send.get! with _ | x
        · rfl
        · rw [hs] at hiso; simp at hiso
      · rw [hp] at hiso hget; simp at hiso hget
        rcases hs : sn.send.get! with _ | ⟨c', v⟩
        · rw [hs] at hiso; simp at hiso
        · rw [hs] at hget; simp at hget; simp [unwrapCert, hget]
    rw [this] at henv
    exact henv

theorem NodeStep.nodeVotersInvar_extend_n {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (votes : Dafny.Map NodeID
      (HSViewChangeVoteImplementation.Record × ViewValue))
    (voters : List (NodeID × HSViewChangeVoteImplementation.Record))
    (src : Nat) (raw : Runtime.Message) (sig : Signature)
    (pcert : Option ValueCertificate) (vval : ViewValue)
    (h1 : NodeVotersInvar crypto codec st votes voters)
    (h2 : src ∉ votes) (h3 : src < st.nodes.length)
    (h4 : EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
        src raw sig ()) (h5 : codec.dec raw = some (.rawVote pcert))
    (h6 : pcert.isNone → vval.isNone) : NodeVotersInvar crypto codec st
      (votes.insert src ({ raw := raw, pcert := pcert, sig := sig }, vval))
      (voters ++ [(src, { raw := raw, pcert := pcert, sig := sig })]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < voters.length
  · have hold := h1 i hlt
    have hget :
        (voters ++ [(src, { raw := raw, pcert := pcert, sig := sig })])[i]! =
        voters[i]! := by
      rw [getElem!_pos _ i (by simp; omega), getElem!_pos _ i hlt,
          List.getElem_append_left hlt]
    simp only [hget]
    obtain ⟨hv, hs, hd, hm⟩ := hold
    refine ⟨hv, hs, hd, ?_⟩
    revert hm
    rcases codec.dec voters[i]!.2.raw with _ | ⟨pc | _⟩ <;> simp only [imp_self]
    rintro ⟨e1, e2, e3, e4⟩
    have hne : voters[i]!.1 ≠ src := fun h => h2 (h ▸ e2)
    refine ⟨e1, (Dafny.Map.mem_insert _ _ _ _).2 (Or.inr e2), ?_, ?_⟩
    · simp only [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ hne]; exact
          e3
    · simp only [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ hne]; exact
          e4
  · have hieq : i = voters.length := by omega
    subst hieq
    have hget : (voters ++
        [(src, { raw := raw, pcert := pcert, sig := sig })])[voters.length]! =
        (src, { raw := raw, pcert := pcert, sig := sig }) := by
      rw [getElem!_pos _ _ (by simp)]; simp
    simp only [hget, h5, Option.isSome_some]
    refine ⟨h4, h3, trivial, ?_⟩
    simpa [Dafny.Map.get!] using h6

theorem NodeStep.count_and_lower_n (a b : Partition.T) (n : Nat)
    (ha : a.length = n) (hb : b.length = n) :
    Partition.count a + Partition.count b ≤
      Partition.count (Partition.and_ a b) + n := by
  have hs1 := Partition.sub_allN a
  have hs2 := Partition.sub_allN b
  rw [ha] at hs1; rw [hb] at hs2
  have hm := Partition.multiply a b (Partition.allN n) hs1 hs2
  have hall : Partition.count (Partition.allN n) = n := by
    have :=
        (Partition.count_all (Partition.allN n)).1 (by rw [Partition.allN_spec])
    rw [this, Partition.allN_spec]
  omega

theorem NodeStep.honest_voters_sent_n {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (votes : Dafny.Map NodeID
      (HSViewChangeVoteImplementation.Record × ViewValue))
    (voters : List (NodeID × HSViewChangeVoteImplementation.Record))
    (h1 : Invar crypto codec cparams st)
    (h2 : NodeVotersInvar crypto codec st votes voters) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    Partition.count (voterPartition st.nodes.length voters) +
      Partition.count (AbstractHSViewChangeVote.seqHonest ast.nodes) ≤
      Partition.count (AbstractHSViewChangeVote.nodesSent ast.nodes) +
        st.nodes.length := by
  intro ast
  have hsub := honest_view_partition_contains_sent crypto codec cparams st
      votes voters h1 h2
  have hle : Partition.count
      (Partition.and_ (AbstractHSViewChangeVote.seqHonest ast.nodes)
      (voterPartition st.nodes.length voters)) ≤
      Partition.count (AbstractHSViewChangeVote.nodesSent ast.nodes) :=
        Partition.less_eq _ _ hsub
  have hlen : ast.nodes.length = st.nodes.length := by
    simp [ast, ProofBuilder.interpretStateExtra, ProofBuilder.interpretNodes]
  have hc :=
    NodeStep.count_and_lower_n (AbstractHSViewChangeVote.seqHonest ast.nodes)
    (voterPartition st.nodes.length voters) st.nodes.length
    (by rw [← AbstractHSViewChangeVote.seqHonest_spec, hlen])
      (by simp [voterPartition])
  omega

theorem NodeStep.seqHonest_interp_n
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) : AbstractHSViewChangeVote.seqHonest
      (ProofBuilder.interpretNodes interpretNode codec cparams st) =
      AbstractHSViewChangeVote.seqHonest st.nodes := by
  apply List.ext_getElem
  · simp [AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes,
        ProofBuilder.interpretNodes]
  · intro i h1 h2
    simp only [AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes,
      ProofBuilder.interpretNodes,
      Dafny.Seq.getElem_gen, Fin.getElem_fin, List.getElem_map]
    have hi : i < st.nodes.length := by
      simpa [AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes] using h2
    rcases st.nodes[i]'hi with _ | n <;> simp

theorem NodeStep.new_voter_count_n {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (dest : Nat)
    (n : HSViewChangeVoteImplementation.Node LazySignature)
    (src : Nat) (raw : Runtime.Message) (sig : Signature)
    (pcert : Option ValueCertificate) (h2 : Invar crypto codec cparams st)
    (hni : NodeInvar crypto codec st dest n)
    (c1 : src ∉ n.votes) (hsrc : src < st.nodes.length)
    (hver : EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
        src raw sig ()) (hr : codec.dec raw = some (.rawVote pcert)) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    n.voters.length + 1 +
      Partition.count (AbstractHSViewChangeVote.seqHonest ast.nodes) ≤
      Partition.count (AbstractHSViewChangeVote.nodesSent ast.nodes) +
        st.nodes.length ∧
    Quorum.supermajority st.nodes.length
      (Partition.count (AbstractHSViewChangeVote.seqHonest ast.nodes)) := by
  intro ast
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hk, hc, hv⟩ := hni
  have hinv :=
    NodeStep.nodeVotersInvar_extend_n crypto codec st n.votes n.voters
    src raw sig pcert
    (if pcert.isSome then none else none) hv c1 hsrc hver hr (by simp)
  have hcount :=
      NodeStep.honest_voters_sent_n crypto codec cparams st _ _ h2 hinv
  have hnotin : src ∉ HSViewChangeVoteImplementation.voterIDs n.voters := by
    rw [hk]; simpa using c1
  rw [increment_voterPartition _ _ _ _ hnotin hsrc, hc] at hcount
  refine ⟨hcount, ?_⟩
  have := h2.2.2.2
  simpa [ast, ProofBuilder.interpretStateExtra, NodeStep.seqHonest_interp_n]
      using this

theorem NodeStep.voteNewCertificate_is_some_n {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (dest : Nat)
    (n : HSViewChangeVoteImplementation.Node LazySignature)
    (ccheck : ValueCertificate → RuntimeLibrary.FutureOption ViewValue)
    (src : Nat) (raw : Runtime.Message) (sigs : List Signature)
    (pcert : Option ValueCertificate)
    (hd : dest < st.nodes.length) (hn : st.nodes[dest]! = some n)
    (hni : NodeInvar crypto codec st dest n)
    (c1 : src ∉ n.votes) (hsrc : src < st.nodes.length) (c3 : sigs.length = 1)
    (hr : codec.dec raw = some (.rawVote pcert)) :
    (voteNewCertificateHelper codec ccheck
      (interpretPrivate st.nodes st.sched.signed) dest src raw
      sigs).isSome = Quorum.supermajority st.nodes.length
        (n.voters.length + 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hk, -, -⟩ := hni
  unfold voteNewCertificateHelper
  simp only [interpretPrivate, hd, hn, Option.isSome_some, hsrc,
    c3, hr, and_self, ↓reduceIte, Option.get!_some]
  set nv :=
    n.voters ++ [(src, ({ raw := raw, pcert := pcert, sig := sigs[0]! } :
    HSViewChangeVoteImplementation.Record))] with hnv
  have hidx :
      HSViewChangeVoteImplementation.greatestCertificateIndex st.nodes.length nv <
      nv.length := by
    apply NodeStep.gci_valid_n _ _ n.voters.length (by simp [hnv])
    rw [getElem!_pos _ _ (by simp [hnv])]; simpa [hnv] using hsrc
  have hmem : nv[HSViewChangeVoteImplementation.greatestCertificateIndex
      st.nodes.length nv]!.1 ∈ HSViewChangeVoteImplementation.voterIDs nv := by
    simp only [HSViewChangeVoteImplementation.voterIDs, Dafny.Set.mem_ofFn]
    exact ⟨_, hidx, rfl⟩
  have hmem' : ∀ v,
      (nv[HSViewChangeVoteImplementation.greatestCertificateIndex st.nodes.length
      nv]!.1 ∈ n.votes.insert src v) := by
    intro v
    rw [Dafny.Map.mem_insert]
    have hm2 := hmem
    rw [hnv, voterIDs_union, hk] at hm2
    rcases Finset.mem_union.1 hm2 with h | h
    · exact Or.inr (by simpa [hnv] using h)
    · left; simpa [HSViewChangeVoteImplementation.voterIDs, eq_comm, hnv] using h
  by_cases hq : Quorum.supermajority st.nodes.length (n.voters.length + 1) =
      true
  · simp only [c1, not_false_eq_true, hidx, hmem', hq, and_self, ↓reduceIte,
      Option.isSome_some]
  · simp [hq]

theorem NodeStep.enter_ok_iff_n {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (src : Nat) (raw : Runtime.Message)
    (sig : Signature) (pcert : Option ValueCertificate)
    (proof : ViewProof) (node : AbstractHSViewChangeVote.Node)
    (cvp : HSViewChangeVoteAPI.CheckViewProofQ)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hsrc : src < st.nodes.length) (hr : codec.dec raw = some (.rawVote pcert))
    (hvs : EnumeratedNetwork.ValidSig crypto src raw sig) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    AbstractHSViewChangeVote.MessageEnterOk (validator crypto codec) node
        (if src < ast.nodes.length then ast.nodes[src]! else none)
        { src := src, pcert := pcert, raw := raw, proof := proof } cvp ↔
      (EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed src
        raw sig () = true ∧
        (node.vproof.isNone = true → cvp proof () = true)) := by
  intro ast
  have hsl : src < ast.nodes.length := by
    simp [ast, ProofBuilder.interpretStateExtra,
        ProofBuilder.interpretNodes, hsrc]
  have hget : ast.nodes[src]! = match st.nodes[src]! with
      | none => none
      | some n => some (interpretNode codec cparams st src n) :=
    NodeStep.interpretNodes_get_n codec cparams st src hsrc
  have hhon : (EnumeratedNetwork.honestNodes st.nodes)[src]! = st.nodes[src]!.isSome := by
    rw [getElem!_pos _ src (by simp [EnumeratedNetwork.honestNodes]; exact hsrc),
        getElem!_pos _ src hsrc]
    simp [EnumeratedNetwork.honestNodes]
  simp only [hsl, ↓reduceIte, hget, AbstractHSViewChangeVote.MessageEnterOk,
    EnumeratedNetwork.verify, decide_eq_true_eq, hvs, true_and, hhon]
  rcases hsn : st.nodes[src]! with _ | sn
  · simp
  · have := NodeStep.verify_send_iff_n crypto codec cparams st src raw pcert sn
        h1 h2 hsrc hsn hr
    simp only [Option.isSome_some, forall_const,
        Option.get!_some, interpretNode]
    simp only [validator]
    have hl : src < (EnumeratedNetwork.honestNodes st.nodes).length := by
      simp [EnumeratedNetwork.honestNodes]; exact hsrc
    simp only [hl, true_and, this]
    exact ⟨fun ⟨a, b⟩ => ⟨fun _ => b, a⟩, fun ⟨b, a⟩ => ⟨a, b trivial⟩⟩

private theorem dest_step_interrupt_n {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State)
    (dest : Nat) (ctx : HSViewChangeVoteAPI.Context)
    (n : HSViewChangeVoteImplementation.Node LazySignature)
    (h2 : Invar crypto codec cparams st) (hD : NodesAtDir crypto addr st)
    (hd : dest < st.nodes.length) (hn : st.nodes[dest]! = some n) :
    let tr : HSViewChangeNetwork.Transition Nonce := .local_ dest ctx
      (.interrupt : EnumeratedNetwork.LocalTransition Nonce)
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let atr : AbstractNetwork.Transition HSViewChangeVoteAPI.Context Nonce
        (AbstractHSViewChangeVote.ExtraTransition Private) :=
      { base := tr, abs := interpretTransition crypto addr codec cparams st tr }
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    ∃ n', st'.nodes[dest]! = some n' ∧ interpretNode codec cparams st' dest n' =
        AbstractHSViewChangeVote.nextNode ((validator crypto) codec) crypto
          codec ast atr dest (interpretNode codec cparams st dest n) := by
  intro tr ast atr st'
  have hni : NodeInvar crypto codec st dest n := by
    have := h2.1 dest ⟨hd, by simp [hn]⟩; simpa [hn] using this
  have hdonet : st'.sched.donet = (EnumeratedNetwork.schedHandle st.sched tr).donet :=
    NetworkSimplification.next_donet crypto _ _ st tr
  have hok : EnumeratedNetwork.TransitionOk st tr := ⟨hd, by simp [hn], trivial⟩
  refine
    ⟨_, NodeStep.local_step_n crypto (addr := addr) codec st dest ctx _ n hd hn hok hD, ?_⟩
  have hdn : st'.sched.donet = st.sched.donet := by rw [hdonet]; rfl
  simp only [interpretNode, hdn, AbstractHSViewChangeVote.nextNode,
             AbstractHSViewChangeVote.nextNodeLocal,
    atr, tr, ↓reduceIte, HSViewChangeVoteImplementation.handleHelper,
      EnumeratedNetwork.transitionEvent]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, i13, -, -, -, i17, -⟩ := hni
  simp only [idProcedures, EnumeratedNetwork.clock, NodeStep.interruptWakeOk_n,
             AbstractHSViewChangeVote.proxy]
  rcases hint : ctx.interrupt () with ⟨proof, val, ocert⟩ | _
  · rcases hv : n.vproof with _ | vp
    · have ht0 := i17 (by simp [hv])
      simp only [ht0]
      split_ifs <;> simp_all
    · simp [hv]
  · simp

private theorem dest_step_timeout_n {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State)
    (dest : Nat) (ctx : HSViewChangeVoteAPI.Context) (etime : Time)
    (n : HSViewChangeVoteImplementation.Node LazySignature)
    (h2 : Invar crypto codec cparams st) (hD : NodesAtDir crypto addr st)
    (hd : dest < st.nodes.length) (hn : st.nodes[dest]! = some n) :
    let tr : HSViewChangeNetwork.Transition Nonce := .local_ dest ctx
      (.timeout etime : EnumeratedNetwork.LocalTransition Nonce)
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let atr : AbstractNetwork.Transition HSViewChangeVoteAPI.Context Nonce
        (AbstractHSViewChangeVote.ExtraTransition Private) :=
      { base := tr, abs := interpretTransition crypto addr codec cparams st tr }
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    ∃ n', st'.nodes[dest]! = some n' ∧ interpretNode codec cparams st' dest n' =
        AbstractHSViewChangeVote.nextNode ((validator crypto) codec) crypto
          codec ast atr dest (interpretNode codec cparams st dest n) := by
  intro tr ast atr st'
  have hni : NodeInvar crypto codec st dest n := by
    have := h2.1 dest ⟨hd, by simp [hn]⟩; simpa [hn] using this
  have hdonet : st'.sched.donet = (EnumeratedNetwork.schedHandle st.sched tr).donet :=
    NetworkSimplification.next_donet crypto _ _ st tr
  by_cases hle : etime ≤ st.sched.time
  · have hok : EnumeratedNetwork.TransitionOk st tr := ⟨hd, by simp [hn], hle⟩
    refine
      ⟨_, NodeStep.local_step_n crypto (addr := addr) codec st dest ctx _ n hd hn hok hD, ?_⟩
    obtain ⟨i1, i2, i3, -, -, -, -, -, -, i10, -, -, i13, i14, -, -, i17, -⟩ :=
        hni
    obtain ⟨ht1, ht2⟩ := NodeStep.handle_timeout_n codec n
      ({ sys := idProcedures crypto addr (EnumeratedNetwork.honestNodes st.nodes)
            st.sched.signed
            (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
         env := ∅, ctx := ctx, evt := EnumeratedNetwork.transitionEvent crypto tr } :
        NodeRuntime.Input Buffer HSViewChangeVoteAPI.Context LazySignature)
      etime rfl
    have hlk := NodeStep.schedHandle_timeout_lookup_n (Nonce := Nonce) st.sched
        dest ctx etime hle
    simp only [tr] at ht1 ht2 hlk hdonet
    simp only [interpretNode, hdonet, AbstractHSViewChangeVote.nextNode, atr,
      tr, ↓reduceIte,
      NodeStep.nextNodeLocal_timeout_n, AbstractHSViewChangeVote.proxy, hlk]
    generalize (HSViewChangeVoteImplementation.handleHelper codec n _).1 =
        r at ht1 ht2 ⊢
    generalize hdd :
      (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0) = dd
      at ht1 ht2 ⊢
    have hD :
        ProtocolDefinitions.duration ast.extra.params.duration0 ast.nodes.length
        (ctx.failures ()) =
        ProtocolDefinitions.duration n.params.duration0 n.params.size
          (ctx.failures ()) := by
      rw [i1, i3]
      simp [ast, ProofBuilder.interpretStateExtra,
            NodeStep.interpretNodes_length_n, interpretExtra]
    have hT : ast.time = st.sched.time := rfl
    simp only [hD, hT]
    by_cases hvp : n.vproof.isSome
    · obtain ⟨r1, r2, r3, r4, r5⟩ := ht2 hvp
      have hnt : n.time = dd := by
        rw [← hdd]
        by_cases hm : dest ∈ st.sched.donet
        · simp only [hm, ↓reduceIte]; exact i14 ⟨hvp, hm⟩
        · simp only [hm, ↓reduceIte]; exact i13 hm
      rw [hnt] at r4 r5 i10
      by_cases hlt : dd < etime
      · have hgt : etime > dd := hlt
        simp only [hgt, ↓reduceIte] at r4 r5
        simp only [hlt, hle, ↓reduceIte, hvp, true_and,
            r1, r3, r2, r5]
        split_ifs <;> simp_all
      ·
        have hgt : ¬ etime > dd := hlt
        simp only [hgt, ↓reduceIte] at r4 r5
        simp only [hgt, hle, ↓reduceIte, hvp, true_and, r1, r3, r2, r5]
        split_ifs <;> simp_all
    · have hvn : n.vproof.isNone = true := by simpa using hvp
      rw [ht1 hvn]
      have hvp' : n.vproof.isSome = false := by simpa using hvp
      simp only [hvp', Bool.false_eq_true, false_and, and_false, ↓reduceIte]
      by_cases hlt : dd < etime
      · simp [hlt, hle]
      · simp [hlt]
  ·
    have hnok : ¬ EnumeratedNetwork.TransitionOk st tr := fun h => hle h.2.2
    have hst : st' = st := by
      show EnumeratedNetwork.nextState crypto _ _ st (.local_ dest ctx (.timeout etime)) =
          st
      unfold EnumeratedNetwork.nextState
      rw [dite_eq_left_of_eq_true (eq_true hnok)]
      simp [EnumeratedNetwork.schedHandle, hle]
    refine ⟨n, by rw [hst]; exact hn, ?_⟩
    rw [hst]
    simp only [AbstractHSViewChangeVote.nextNode, atr, tr, ↓reduceIte,
               NodeStep.nextNodeLocal_timeout_n,
      AbstractHSViewChangeVote.proxy]
    have hT : ast.time = st.sched.time := rfl
    simp [hT, hle]

private theorem dest_step_message_n {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State)
    (dest : Nat) (ctx : HSViewChangeVoteAPI.Context) (created src0 : Nat)
    (msg : Runtime.Message) (presigs : List (EnumeratedNetwork.Message × Nonce))
    (n : HSViewChangeVoteImplementation.Node LazySignature)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st)
    (hd : dest < st.nodes.length) (hn : st.nodes[dest]! = some n) :
    let tr : HSViewChangeNetwork.Transition Nonce := .local_ dest ctx
      (.message created src0 msg presigs : EnumeratedNetwork.LocalTransition Nonce)
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let atr : AbstractNetwork.Transition HSViewChangeVoteAPI.Context Nonce
        (AbstractHSViewChangeVote.ExtraTransition Private) :=
      { base := tr, abs := interpretTransition crypto addr codec cparams st tr }
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    ∃ n', st'.nodes[dest]! = some n' ∧ interpretNode codec cparams st' dest n' =
        AbstractHSViewChangeVote.nextNode ((validator crypto) codec) crypto
          codec ast atr dest (interpretNode codec cparams st dest n) := by
  intro tr ast atr st'
  have hni : NodeInvar crypto codec st dest n := by
    have := h2.1 dest ⟨hd, by simp [hn]⟩; simpa [hn] using this
  have hdonet : st'.sched.donet = (EnumeratedNetwork.schedHandle st.sched tr).donet :=
    NetworkSimplification.next_donet crypto _ _ st tr
  have hok : EnumeratedNetwork.TransitionOk st tr := ⟨hd, by simp [hn], trivial⟩
  refine
    ⟨_, NodeStep.local_step_n crypto (addr := addr) codec st dest ctx _ n hd hn hok hD, ?_⟩
  have hdn : st'.sched.donet = st.sched.donet := by rw [hdonet]; rfl
  simp only [interpretNode, hdn, AbstractHSViewChangeVote.nextNode, atr,
    tr, ↓reduceIte, AbstractHSViewChangeVote.nextNodeLocal,
      AbstractHSViewChangeVote.InterruptWakeOk,
    AbstractHSViewChangeVote.TimeoutOk, false_and, EnumeratedNetwork.transitionEvent,
    AbstractHSViewChangeVote.proxy]
  set sigs := EnumeratedNetwork.signMessages crypto presigs src0 with hsigs
  set dd :=
      (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0) with hdd
  have hvote : ∀ src raw proof, codec.dec msg = some (.vote src raw proof) →
      (validator crypto codec).vote msg sigs =
        if sigs.length = 1 ∧ EnumeratedNetwork.ValidSig crypto src raw sigs[0]! then
          (match codec.dec raw with
            | some (.rawVote pcert) =>
               some { src := src, raw := raw, pcert := pcert, proof := proof }
            | _ => none)
        else none := by
    intro src raw proof hdec
    simp only [validator, decodeVoteAnyway, hdec]
    by_cases c3 : sigs.length = 1
    · simp only [c3, ↓reduceIte, true_and]
      by_cases hvs : EnumeratedNetwork.ValidSig crypto src raw sigs[0]!
      · rcases codec.dec raw with _ | ⟨pc | _⟩ <;> simp
      · simp only [hvs, false_and, ↓reduceIte]
    · simp [c3]
  try simp only [← hsigs]
  have hent0 : (validator crypto codec).entry msg =
      (match codec.dec msg with
        | some (HSViewChangeVoteImplementation.Message.entry p) => some p
        | _ => none) := rfl
  rcases hdec : codec.dec msg with _ | ⟨pc0 | ⟨src, raw, proof⟩ | eproof⟩
  all_goals try (
    have hAEv : ∀ nd, ¬ AbstractHSViewChangeVote.AcceptEntry
        ctx.checkViewProof (validator crypto codec) codec nd msg sigs := by
      intro nd; simp [AbstractHSViewChangeVote.AcceptEntry, hent0, hdec])
  all_goals try simp only [AbstractHSViewChangeVote.AcceptEntry, hent0, hdec,
      Option.isSome_none, Option.isSome_some, Bool.false_eq_true, Option.get!_some, false_and,
      false_implies, implies_true, ↓reduceIte]
  · rw [NodeStep.handle_message_ignore_n codec n _ msg sigs rfl
        (by rw [hdec]; trivial)]
    simp [validator, decodeVoteAnyway, AbstractHSViewChangeVote.AcceptEntry, hdec]
  · rw [NodeStep.handle_message_ignore_n codec n _ msg sigs rfl
        (by rw [hdec]; trivial)]
    simp [validator, decodeVoteAnyway, AbstractHSViewChangeVote.AcceptEntry, hdec]
  · rw [hvote src raw proof hdec]
    have hlenA : ast.nodes.length = st.nodes.length :=
        NodeStep.interpretNodes_length_n codec cparams st
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14,
      i15, i16, i17, i18, i19, i20, hk, hc, hv⟩ := id hni
    by_cases c3 : sigs.length = 1
    swap
    · rw [NodeStep.handle_message_ignore_n codec n _ msg sigs rfl
        (by rw [hdec]; exact Or.inr (Or.inr (Or.inl c3)))]
      simp [c3, hAEv]
    rcases hraw : codec.dec raw with _ | ⟨pcert | _ | _⟩
    · rw [NodeStep.handle_message_ignore_n codec n _ msg sigs rfl
        (by rw [hdec]; simp only [hraw]; exact Or.inr
             (Or.inr (Or.inr trivial)))]
      simp [hAEv]
    swap
    · rw [NodeStep.handle_message_ignore_n codec n _ msg sigs rfl
        (by rw [hdec]; simp only [hraw]; exact Or.inr
             (Or.inr (Or.inr trivial)))]
      simp [hAEv]
    by_cases hvs : EnumeratedNetwork.ValidSig crypto src raw sigs[0]!
    swap
    · simp only [hAEv, c3, hvs, and_false, ↓reduceIte, Option.isSome_none,
        Bool.false_eq_true, false_and]
      by_cases c1 : src ∈ n.votes
      · rw [NodeStep.handle_message_ignore_n codec n _ msg sigs rfl
            (by rw [hdec]; exact Or.inl c1)]
      by_cases c2 : src < n.params.size
      · rw [(NodeStep.handle_message_vote_n codec n _ msg sigs src raw proof
          pcert rfl hdec c1 c2 c3 hraw).1
          (fun hok => hvs (by
            have := hok.1
            simp only [idProcedures, EnumeratedNetwork.verify, decide_eq_true_eq] at this
            exact this.1))]
      · rw [NodeStep.handle_message_ignore_n codec n _ msg sigs rfl
          (by rw [hdec]; exact Or.inr (Or.inl (Nat.le_of_not_lt c2)))]
    simp only [hAEv, c3, hvs, and_self, ↓reduceIte, Option.isSome_some,
        Option.get!_some, true_and]
    by_cases c2 : src < n.params.size
    swap
    · rw [NodeStep.handle_message_ignore_n codec n _ msg sigs rfl
          (by rw [hdec]; exact Or.inr (Or.inl (Nat.le_of_not_lt c2)))]
      have : ¬ src < ast.nodes.length := by rw [hlenA, ← i3]; exact c2
      simp [this]
    by_cases c1 : src ∈ n.votes
    · rw [NodeStep.handle_message_ignore_n codec n _ msg sigs rfl
          (by rw [hdec]; exact Or.inl c1)]
      have hvps : n.vproof.isSome = true := by
        by_contra hc
        have h0 := i6 (by simpa using hc)
        have hk' : src ∈ n.votes.keys := by simpa using c1
        rw [Dafny.Map.size_eq_card_keys, Finset.card_eq_zero] at h0
        rw [h0] at hk'; simp at hk'
      have hvpn : n.vproof.isNone = false := by
        rcases hv' :
          n.vproof <;> simp only [hv', Option.isSome_none, Option.isNone_some,
          Bool.false_eq_true] at hvps ⊢
      have hvnc0 : ((validator crypto codec).voteNewCertificate
          ctx.checkPrepareCertificate
          ast.extra.priv dest src raw sigs).isSome = false := by
        simp only [validator, voteNewCertificate, voteNewCertificateHelper]
        have hpn : (ast.extra.priv.nodes[dest]!).get! = n := by
          simp [ast, ProofBuilder.interpretStateExtra, interpretExtra,
              interpretPrivate, hn]
        simp only [hpn]
        split_ifs
        all_goals first
          | rfl
          | (rename_i hh; exact absurd c1 hh.1)
      simp only [AbstractHSViewChangeVote.NodeEarlySendOk, interpretTransition,
        NextNewSuperminority,
        hd, hn, Option.get!_some, hdec, Option.isSome_some, c1,
        not_true_eq_false, false_and, and_false, decide_false,
        AbstractHSViewChangeVote.MessageReceiveOk, hvote src raw proof hdec,
          c3, hvs, and_self,
        ↓reduceIte, hraw, hvps, hvpn, Bool.false_eq_true, hvnc0]
      split_ifs <;> simp
    have hsl : src < st.nodes.length := by rw [← i3]; exact c2
    have hEnter : AbstractHSViewChangeVote.MessageEnterOk (validator crypto codec)
        { vproof := n.vproof, send := n.send, recv := n.cert.isSome, start :=
            n.start, time := dd }
        (if src < ast.nodes.length then ast.nodes[src]! else none)
        { src := src, pcert := pcert, raw := raw, proof := proof }
          ctx.checkViewProof ↔
        (EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
          src raw sigs[0]! () = true ∧
            (n.vproof.isNone = true → ctx.checkViewProof proof () = true)) :=
      NodeStep.enter_ok_iff_n crypto codec cparams st src raw
        sigs[0]! pcert proof
        { vproof := n.vproof, send := n.send, recv := n.cert.isSome, start :=
            n.start, time := dd }
        ctx.checkViewProof h1 h2 hsl hraw hvs
    have hsl' : src < ast.nodes.length := by rw [hlenA]; exact hsl
    simp only [hsl', true_and, ↓reduceIte] at hEnter ⊢
    have hV := NodeStep.handle_message_vote_n codec n
      ({ sys := idProcedures crypto addr (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed dd,
         env := ∅, ctx := ctx, evt := Runtime.Event.message msg sigs } :
        NodeRuntime.Input Buffer HSViewChangeVoteAPI.Context LazySignature)
      msg sigs src raw proof pcert rfl hdec c1 c2 c3 hraw
    have hclk : (idProcedures crypto addr (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed dd).clock () = dd := rfl
    have hvf : (idProcedures crypto addr (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed
        dd).verify = EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed := rfl
    simp only [hclk, hvf] at hV
    by_cases hokc : EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed src raw sigs[0]! () = true ∧
          (n.vproof.isSome = true ∨ ctx.checkViewProof proof () = true)
    swap
    · rw [hV.1 hokc]
      have : ¬ AbstractHSViewChangeVote.MessageEnterOk (validator crypto codec)
          { vproof := n.vproof, send := n.send, recv := n.cert.isSome,
              start := n.start,
            time := dd } ast.nodes[src]!
              { src := src, pcert := pcert, raw := raw, proof := proof }
          ctx.checkViewProof := by
        rw [hEnter]; rintro ⟨a, b⟩; apply hokc; refine ⟨a, ?_⟩
        rcases hvp : n.vproof
        · exact Or.inr (b (by rw [hvp]; rfl))
        · exact Or.inl rfl
      simp only [this, hAEv, ↓reduceIte]
    have hent : AbstractHSViewChangeVote.MessageEnterOk (validator crypto codec)
          { vproof := n.vproof, send := n.send, recv := n.cert.isSome,
              start := n.start,
            time := dd } ast.nodes[src]!
              { src := src, pcert := pcert, raw := raw, proof := proof }
          ctx.checkViewProof := by
      rw [hEnter]; refine ⟨hokc.1, fun hnone => hokc.2.resolve_left ?_⟩
      rw [Option.isNone_iff_eq_none.mp hnone]; exact Bool.false_ne_true
    obtain ⟨r1, r2, r3, r4⟩ := hV.2 hokc
    simp only [hent, ↓reduceIte]
    rw [r1, r2]
    have hver := hokc.1
    have hcount : n.voters.length + 1 +
        Partition.count (AbstractHSViewChangeVote.seqHonest ast.nodes) ≤
        Partition.count (AbstractHSViewChangeVote.nodesSent ast.nodes) +
          st.nodes.length ∧
        Quorum.supermajority st.nodes.length
          (Partition.count (AbstractHSViewChangeVote.seqHonest ast.nodes)) :=
      NodeStep.new_voter_count_n crypto codec cparams st dest n src raw sigs[0]!
        pcert h2 hni c1 hsl hver hraw
    have hMOk : AbstractHSViewChangeVote.MessageOk (validator crypto codec)
        { vproof := n.vproof, send := n.send, recv := n.cert.isSome, start :=
            n.start, time := dd }
        ast.nodes[src]!
          { src := src, pcert := pcert, raw := raw, proof := proof }
        ctx.checkPrepareCertificate ctx.checkViewProof ↔
        (pcert.isNone = true ∨
            (ctx.checkPrepareCertificate pcert.get! ()).isSome = true) := by
      simp only [AbstractHSViewChangeVote.MessageOk, hent, true_and]
      rcases pcert <;> simp
    have hstart : (if n.vproof.isNone = true then
        (if dd > n.time then dd else n.time) else n.start) =
        (if n.vproof.isNone = true then dd else n.start) := by
      rcases hvp : n.vproof with _ | vp
      · have h0 := i17 (by simp [hvp])
        simp only [Option.isNone_none, ↓reduceIte, h0]
        by_cases hp : dd > 0
        · simp [hp]
        · simp only [hp, ↓reduceIte]; exact (Nat.eq_zero_of_not_pos hp).symm
      · rfl
    have hst2 : (if n.vproof =
        none then (if n.time < dd then dd else n.time) else n.start) =
        (if n.vproof = none then dd else n.start) := by
      have := hstart; simp only [gt_iff_lt, Option.isNone_iff_eq_none]
          at this; exact this
    by_cases hcnt : pcert.isNone = true ∨
        (ctx.checkPrepareCertificate pcert.get! ()).isSome = true
    · obtain ⟨r5, r6, -⟩ := r4 hcnt
      simp only [hMOk.2 hcnt, ↓reduceIte]
      rw [r5, r6, hstart]
      simp only [AbstractHSViewChangeVote.NodeEarlySendOk, hMOk.2 hcnt, true_and,
        interpretTransition, NextNewSuperminority, hd, hn,
          Option.get!_some, hdec,
        Option.isSome_some, decide_eq_true_eq, AbstractHSViewChangeVote.summarize,
          c1,
        not_false_eq_true, AbstractHSViewChangeVote.MessageReceiveOk,
          hvote src raw proof hdec,
        c3, hvs, and_self, ↓reduceIte, hraw, Option.get!_some, hsl', i3]
      have hvnc : ((validator crypto codec).voteNewCertificate
          ctx.checkPrepareCertificate ast.extra.priv dest src raw sigs).isSome =
          Quorum.supermajority st.nodes.length (n.voters.length + 1) :=
        NodeStep.voteNewCertificate_is_some_n crypto codec st dest n
          ctx.checkPrepareCertificate src raw sigs
          pcert hd hn hni c1 hsl c3 hraw
      obtain ⟨hc1, hc2⟩ := hcount
      have hes : Quorum.superminority st.nodes.length (n.voters.length + 1) =
          true → AbstractHSViewChangeVote.ExistsSent ast.nodes := by
        intro hq
        simp only [AbstractHSViewChangeVote.ExistsSent]
        simp only [Quorum.superminority, Quorum.supermajority,
            decide_eq_true_eq] at hq hc2
        omega
      have hms : Quorum.supermajority st.nodes.length (n.voters.length + 1) =
          true → AbstractHSViewChangeVote.MajoritySent ast.nodes := by
        intro hq
        simp only [AbstractHSViewChangeVote.MajoritySent, Quorum.majority,
            decide_eq_true_eq]
        have hle :
            Partition.count (AbstractHSViewChangeVote.seqHonest ast.nodes) ≤
            st.nodes.length := by
          have :=
              Partition.count_spec (AbstractHSViewChangeVote.seqHonest ast.nodes)
          rw [← AbstractHSViewChangeVote.seqHonest_spec, hlenA]
              at this; exact this
        simp only [Quorum.supermajority, decide_eq_true_eq] at hq hc2
        omega
      have hsc :
          (n.send.isNone = true ∧ AbstractHSViewChangeVote.ExistsSent ast.nodes ∧
          n.send.isNone = true ∧
            Quorum.superminority st.nodes.length (n.voters.length + 1) = true) ↔
              (Quorum.superminority st.nodes.length
                (n.voters.length + 1) = true ∧
          n.send.isNone = true) := by
        constructor
        · rintro ⟨a, -, -, b⟩; exact ⟨b, a⟩
        · rintro ⟨b, a⟩; exact ⟨a, hes b, a, b⟩
      have hrc : (n.cert.isSome || decide
          (AbstractHSViewChangeVote.MajoritySent ast.nodes ∧
          ¬n.cert.isSome = true ∧ ((validator crypto codec).voteNewCertificate
            ctx.checkPrepareCertificate ast.extra.priv dest src raw
              sigs).isSome = true)) =
          (n.cert.isSome || Quorum.supermajority st.nodes.length
              (n.voters.length + 1)) := by
        rw [hvnc]
        by_cases hq :
            Quorum.supermajority st.nodes.length (n.voters.length + 1) = true
        · cases n.cert.isSome <;> simp [hms hq, hq]
        · cases n.cert.isSome <;> simp [hq]
      simp only [hsc, hrc]
      rcases ctx.interrupt () with ⟨p, val, oc⟩ | _ <;> simp
    · obtain ⟨r5, r6, -, -⟩ := r3 hcnt
      have : ¬ AbstractHSViewChangeVote.MessageOk (validator crypto codec)
        { vproof := n.vproof, send := n.send, recv := n.cert.isSome, start :=
            n.start, time := dd }
        ast.nodes[src]!
          { src := src, pcert := pcert, raw := raw, proof := proof }
        ctx.checkPrepareCertificate ctx.checkViewProof :=
          fun h => hcnt (hMOk.1 h)
      simp only [this, ↓reduceIte]
      rw [r5, r6]
      rcases ctx.interrupt () with ⟨p, val, oc⟩ | _ <;> simp [hst2]
    · rw [NodeStep.handle_message_ignore_n codec n _ msg sigs rfl
        (by rw [hdec]; simp only [hraw]; exact Or.inr
             (Or.inr (Or.inr trivial)))]
      simp [hAEv, hraw]
  ·
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14,
      i15, i16, i17, i18, i19, i20, hk, hc, hv⟩ := id hni
    have hv0 : (validator crypto codec).vote msg sigs = none := by
      simp [validator, decodeVoteAnyway, hdec]
    have hclk : (idProcedures crypto addr (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed dd).clock () = dd := rfl
    simp only [hv0, Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte,
      AbstractHSViewChangeVote.AcceptEntry, hent0, hdec, Option.isSome_some,
      Option.get!_some, true_and, HSViewChangeVoteImplementation.handleHelper,
      HSViewChangeVoteImplementation.enterBy, hclk]
    rcases hvp : n.vproof with _ | vp
    · have h0 : n.time = 0 := i17 (by simp [hvp])
      by_cases hck : ctx.checkViewProof eproof () = true
      · simp only [hvp, hck, h0, Option.isNone_none, Option.isSome_none, true_and,
          ↓reduceIte, Bool.false_eq_true]
        by_cases hp : dd > 0
        · cases ctx.interrupt () <;> simp [hp]
        · have : dd = 0 := Nat.eq_zero_of_not_pos hp
          cases ctx.interrupt () <;> simp [this]
      · simp [hvp, hck]
    · simp [hvp]
theorem NodeStep.dest_step_n {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State)
    (dest : Nat) (ctx : HSViewChangeVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (n : HSViewChangeVoteImplementation.Node LazySignature)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st)
    (hd : dest < st.nodes.length) (hn : st.nodes[dest]! = some n) :
    let tr : HSViewChangeNetwork.Transition Nonce := .local_ dest ctx l
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let atr : AbstractNetwork.Transition HSViewChangeVoteAPI.Context Nonce
        (AbstractHSViewChangeVote.ExtraTransition Private) :=
      { base := tr, abs := interpretTransition crypto addr codec cparams st tr }
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    ∃ n', st'.nodes[dest]! = some n' ∧ interpretNode codec cparams st' dest n' =
        AbstractHSViewChangeVote.nextNode ((validator crypto) codec) crypto
          codec ast atr dest (interpretNode codec cparams st dest n) := by
  rcases l with _ | etime | ⟨created, src0, msg, presigs⟩
  · exact dest_step_interrupt_n crypto (addr := addr) codec cparams st dest ctx n h2 hD hd hn
  · exact dest_step_timeout_n crypto (addr := addr) codec cparams st dest ctx etime n h2 hD hd
      hn
  · exact dest_step_message_n crypto (addr := addr) codec cparams st dest ctx created src0 msg
      presigs n h1 h2 hD hd hn

theorem NodeStep.other_step_n {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State)
    (tr : HSViewChangeNetwork.Transition Nonce) (i : Nat)
    (h : match tr with | .local_ dest _ _ => i ≠ dest | _ => True) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    st'.nodes[i]! = st.nodes[i]! ∧
    (if i ∈ st'.sched.donet then st'.sched.donet.get! i else 0) =
      (if i ∈ st.sched.donet then st.sched.donet.get! i else 0) := by
  intro st'
  have hd : st'.sched.donet = (EnumeratedNetwork.schedHandle st.sched tr).donet :=
    NetworkSimplification.next_donet crypto _ _ st tr
  refine
      ⟨?_, by rw [hd]; exact NodeStep.schedHandle_donet_other_n st.sched tr i h⟩
  simp only [st']
  unfold EnumeratedNetwork.nextState
  split
  · split <;> rfl
  · split
    next g _ _ => rcases g <;> rfl
    next dest ctx l _ _ =>
      simp only at h
      simp only
      by_cases hi : i < st.nodes.length
      · rw [getElem!_pos _ i (by simpa using hi), getElem!_pos _ i hi,
          List.getElem_set_ne (Ne.symm h)]
      · rw [getElem!_neg _ i (by simpa using hi), getElem!_neg _ i hi]

theorem NodeStep.reachable_node_next_core {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st

    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition HSViewChangeVoteAPI.Context Nonce
        (AbstractHSViewChangeVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }

    let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'
    ast'.nodes = (ProofBuilder.next AbstractHSViewChangeVote.TickOk
      (AbstractHSViewChangeVote.nextBase (validator crypto codec) crypto codec)
      (AbstractHSViewChangeVote.nextNode (validator crypto codec) crypto codec)
        ast atr).nodes := by
  intro ast ftr atr st' ast'
  rw [NodeStep.abs_nextNodes_n]
  have hlen' : st'.nodes.length = st.nodes.length :=
      NodeStep.ns_length_n crypto (addr := addr) codec st tr
  have hlenA : ast.nodes.length = st.nodes.length :=
      NodeStep.interpretNodes_length_n codec cparams st
  rcases tr with g | ⟨dest, ctx, l⟩
  · obtain ⟨g', hg'⟩ :=
        NodeStep.filter_global_n (C := HSViewChangeVoteAPI.Context)
        (NN := Nonce) st g
    simp only [atr, ftr, hg']
    apply List.ext_getElem!_option
    · simp [ast', ast, ProofBuilder.interpretStateExtra,
            NodeStep.interpretNodes_length_n, hlen']
    intro i hi
    have hi' : i < st.nodes.length := by
      simpa [ast', ProofBuilder.interpretStateExtra,
             NodeStep.interpretNodes_length_n, hlen'] using hi
    obtain ⟨hn, ht⟩ :=
        NodeStep.other_step_n crypto (addr := addr) codec st (.global g) i trivial
    simp only [ast', ast, ProofBuilder.interpretStateExtra]
    rw [NodeStep.interpretNodes_get_n codec cparams st' i (by omega),
        NodeStep.interpretNodes_get_n codec cparams st i hi',
      hn]
    rcases st.nodes[i]! with _ | n
    · rfl
    · simp only [NodeStep.interpretNode_donet_n codec cparams st st' i n ht]
  · simp only [atr, ftr, NodeStep.filter_local_n]
    apply List.ext_getElem!_option
    · simp [ast', ast, ProofBuilder.interpretStateExtra,
            NodeStep.interpretNodes_length_n, hlen', ProofBuilder.nextNodes]
    intro i hi
    have hi' : i < st.nodes.length := by
      simpa [ast', ProofBuilder.interpretStateExtra,
             NodeStep.interpretNodes_length_n, hlen'] using hi
    simp only [ast']
    rw [NodeStep.abs_nextNodes_get_n _ _ _ i (by omega)]
    have hast : ast.nodes = ProofBuilder.interpretNodes interpretNode codec
        cparams st := rfl
    simp only [ProofBuilder.interpretStateExtra]
    rw [NodeStep.interpretNodes_get_n codec cparams st' i (by omega), hast,
      NodeStep.interpretNodes_get_n codec cparams st i hi']
    by_cases hid : i = dest
    · subst hid
      rcases hn : st.nodes[i]! with _ | n
      ·
        have := NodeStep.ns_is_some_n (addr := addr) crypto codec st (.local_ i ctx l) i
        rw [hn] at this
        simp only [st']
        rcases h' : (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec)
          st (.local_ i ctx l)).nodes[i]! with _ | n'
        · rfl
        · rw [h'] at this; simp at this
      · obtain ⟨n', hn', heq⟩ :=
            NodeStep.dest_step_n crypto (addr := addr) codec cparams st i ctx l n h1 h2 hD hi'
              hn
        simp only [st'] at hn' ⊢
        rw [hn']
        simp only [heq]
        rfl
    · obtain ⟨hn, ht⟩ :=
          NodeStep.other_step_n crypto (addr := addr) codec st (.local_ dest ctx l) i hid
      rw [hn]
      rcases st.nodes[i]! with _ | n
      · rfl
      · simp only [NodeStep.interpretNode_donet_n codec cparams st st' i n ht,
                   AbstractHSViewChangeVote.nextNode,
          hid, ↓reduceIte]

theorem reachable_node_next_viewProof {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st)
    (h3 : match tr with | .local_ .. => True | _ => False) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st

    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition HSViewChangeVoteAPI.Context Nonce
        (AbstractHSViewChangeVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }

    let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'

    let lhs := ast'.nodes
    let rhs := (ProofBuilder.next AbstractHSViewChangeVote.TickOk
      (AbstractHSViewChangeVote.nextBase (validator crypto codec) crypto codec)
      (AbstractHSViewChangeVote.nextNode (validator crypto codec) crypto codec)
        ast atr).nodes

    match tr with
    | .local_ dest _ _ =>
      dest < lhs.length ∧
      dest < rhs.length ∧
      lhs[dest]!.isSome ∧
      rhs[dest]!.isSome
      →
      lhs[dest]!.get!.vproof = rhs[dest]!.get!.vproof
    | _ => True := by
  intro ast ftr atr st' ast' lhs rhs
  have hc : lhs = rhs :=
      NodeStep.reachable_node_next_core crypto (addr := addr) codec cparams st tr h1 h2 hD
  rcases tr with g | ⟨dest, ctx, l⟩
  · trivial
  · intro _
    rw [hc]

theorem reachable_node_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st

    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition HSViewChangeVoteAPI.Context Nonce
        (AbstractHSViewChangeVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }

    let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'
    ast'.nodes = (ProofBuilder.next AbstractHSViewChangeVote.TickOk
      (AbstractHSViewChangeVote.nextBase (validator crypto codec) crypto codec)
      (AbstractHSViewChangeVote.nextNode (validator crypto codec) crypto codec)
        ast atr).nodes :=
  NodeStep.reachable_node_next_core crypto (addr := addr) codec cparams st tr h1 h2 hD

theorem NodeStep.firstPendingVoteBetween_mem_n
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (HSViewChangeVoteImplementation.Node LazySignature)))
    (dest src : NodeID)
    (h : (firstPendingVoteBetween codec pendingm nodes dest src).isSome) :
    (firstPendingVoteBetween codec pendingm nodes dest src).get! ∈
      pendingVotesBetween codec pendingm dest src := by
  unfold firstPendingVoteBetween at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with h1 h2
  · simpa using h2
  · simp at h
  · simp at h

theorem NodeStep.first_pending_created_le_n {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (dest src : NodeID)
    (h1 : Invar crypto codec cparams st)
    (h : (firstPendingVoteBetween codec st.sched.pendingm st.nodes
        dest src).isSome) :
    (firstPendingVoteBetween codec st.sched.pendingm st.nodes dest
      src).get!.created ≤ st.sched.time := by
  have hm := NodeStep.firstPendingVoteBetween_mem_n codec st.sched.pendingm
      st.nodes dest src h
  simp only [pendingVotesBetween, Finset.mem_filter] at hm
  exact (h1.2.2.1 _ hm.1).2.1

theorem honestMajorityDeadlineSet_upper_bound {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (mtime : Time)
    (h1 : Invar crypto codec cparams st)
    (h2 : mtime ∈ honestMajorityDeadlineSet codec st.sched.delay
        st.sched.pendingm st.nodes) : mtime ≤ st.sched.time := by
  obtain ⟨dest, -, -, he⟩ := in_honestMajorityDeadlineSet codec _ _ _ mtime h2
  rw [← he]
  unfold leastMajorityBound
  have hM := Set_.min_spec (majorityTimeBoundSet
    (Partition.count (AbstractHSViewChangeVote.seqHonest st.nodes))
    (sourceDeadlines codec st.sched.delay st.sched.pendingm st.nodes dest))
  split at hM
  · rw [hM]; exact Nat.zero_le _
  · obtain ⟨hmem, -⟩ := hM
    generalize Set_.min_ _ = x at hmem ⊢
    simp only [majorityTimeBoundSet, Finset.mem_image, Finset.mem_filter,
        Finset.mem_range] at hmem
    obtain ⟨id, ⟨hid, -, -, hs⟩, rfl⟩ := hmem
    have hid' : id < st.nodes.length := by
      simpa [majorityTimeBounds, sourceDeadlines] using hid
    rw [getElem!_pos _ id (by simpa [sourceDeadlines] using hid')] at hs ⊢
    simp only [sourceDeadlines, Dafny.Seq.getElem_gen, Fin.getElem_fin] at hs ⊢
    split_ifs at hs ⊢ with ha hb
    · simp
    · exact NodeStep.first_pending_created_le_n crypto codec cparams st
          dest id h1 hb.2
    · simp at hs

theorem honestDeadlineSet_upper_bound {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (mtime : Time)
    (h1 : Invar crypto codec cparams st)
    (h2 : mtime ∈ honestDeadlineSet codec st.sched.delay
        st.sched.pendingm st.nodes) : mtime ≤ st.sched.time := by
  obtain ⟨src, dest, -, -, -, -, he⟩ :=
      in_honestDeadlineSet codec _ _ _ mtime h2
  rw [← he]
  unfold honestCreatedBetween
  dsimp only
  split_ifs with ha hb
  · exact Nat.zero_le _
  · exact NodeStep.first_pending_created_le_n crypto codec cparams
        st dest src h1 hb
  · exact Nat.zero_le _

theorem NodeStep.handle_keeps_n {Env LazySig : Type}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (n : HSViewChangeVoteImplementation.Node LazySig)
    (rt : NodeRuntime.Input Env HSViewChangeVoteAPI.Context LazySig) :
    (n.send.isSome = true →
        (HSViewChangeVoteImplementation.handleHelper codec n rt).1.send =
        n.send) ∧ (n.vproof.isSome = true →
      (HSViewChangeVoteImplementation.handleHelper codec n rt).1.vproof =
        n.vproof) := by
  rcases he : rt.evt with _ | etime | ⟨emsg, esigs⟩
  · simp only [HSViewChangeVoteImplementation.handleHelper, he]
    rcases rt.ctx.interrupt () with ⟨p, v, o⟩ | _
    · by_cases hv : n.vproof.isNone = true
      · simp only [hv, ↓reduceIte]
        refine ⟨fun _ => trivial, fun h => ?_⟩
        rcases hvp : n.vproof <;> simp_all
      · simp [hv]
    · simp
  · obtain ⟨t1, t2⟩ := NodeStep.handle_timeout_n codec n rt etime he
    refine ⟨fun hs => ?_, fun hv => (t2 hv).1⟩
    by_cases hv : n.vproof.isSome = true
    · rw [(t2 hv).2.2.2.2]
      have : ¬ (rt.ctx.left () = false ∧ n.send.isNone = true ∧
          n.start + ProtocolDefinitions.duration
          n.params.duration0 n.params.size (rt.ctx.failures ()) <
            (if etime > n.time then etime else n.time)) := by
        rintro ⟨-, h, -⟩; rcases hs' : n.send <;> simp_all
      simp only [this, ↓reduceIte]
    · rw [t1 (by simpa using hv)]
  · rcases hd : codec.dec emsg with _ | ⟨pc | ⟨src, raw, proof⟩ | eproof⟩
    · rw [NodeStep.handle_message_ignore_n codec n rt emsg esigs he
          (by rw [hd]; trivial)]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rw [NodeStep.handle_message_ignore_n codec n rt emsg esigs he
          (by rw [hd]; trivial)]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    by_cases c1 : src ∈ n.votes
    · rw [NodeStep.handle_message_ignore_n codec n rt emsg esigs he
          (by rw [hd]; exact Or.inl c1)]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    by_cases c2 : src < n.params.size
    swap
    · rw [NodeStep.handle_message_ignore_n codec n rt emsg esigs he
        (by rw [hd]; exact Or.inr (Or.inl (Nat.le_of_not_lt c2)))]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    by_cases c3 : esigs.length = 1
    swap
    · rw [NodeStep.handle_message_ignore_n codec n rt emsg esigs he
        (by rw [hd]; exact Or.inr (Or.inr (Or.inl c3)))]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    rcases hraw : codec.dec raw with _ | ⟨pcert | _ | _⟩
    · rw [NodeStep.handle_message_ignore_n codec n rt emsg esigs he
        (by rw [hd]; simp only [hraw]; exact Or.inr (Or.inr (Or.inr trivial)))]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    swap
    · rw [NodeStep.handle_message_ignore_n codec n rt emsg esigs he
        (by rw [hd]; simp only [hraw]; exact Or.inr (Or.inr (Or.inr trivial)))]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    have hV :=
        NodeStep.handle_message_vote_n codec n rt emsg esigs src raw proof pcert
        he hd c1 c2 c3 hraw
    by_cases hok : rt.sys.verify src raw esigs[0]! () = true ∧
        (n.vproof.isSome = true ∨ rt.ctx.checkViewProof proof () = true)
    · obtain ⟨r1, -, r3, r4⟩ := hV.2 hok
      refine ⟨fun hs => ?_, fun hv => by rw [r1]; simp [hv]⟩
      by_cases hc : pcert.isNone = true ∨
          (rt.ctx.checkPrepareCertificate pcert.get! ()).isSome = true
      · rw [(r4 hc).2.1]
        have :
            ¬ (Quorum.superminority n.params.size (n.voters.length + 1) = true ∧
            n.send.isNone = true) := by
          rintro ⟨-, h⟩; rcases hs' : n.send <;> simp_all
        simp only [this, ↓reduceIte]
      · exact (r3 hc).2.1
    · rw [hV.1 hok]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rw [NodeStep.handle_message_ignore_n codec n rt emsg esigs he
          (by rw [hd]; simp only [hraw]; exact Or.inr (Or.inr (Or.inr trivial)))]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · by_cases hvs : n.vproof.isSome = true
      · rw [NodeStep.handle_message_ignore_n codec n rt emsg esigs he
            (by rw [hd]; exact Or.inl hvs)]
        exact ⟨fun _ => rfl, fun _ => rfl⟩
      · refine ⟨fun _ => ?_, fun h => absurd h hvs⟩
        simp [HSViewChangeVoteImplementation.handleHelper, he, hd,
          HSViewChangeVoteImplementation.enterBy]
        split_ifs <;> rfl

theorem NodeStep.node_keeps_n {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State)
    (tr : HSViewChangeNetwork.Transition Nonce) (i : Nat)
    (n : HSViewChangeVoteImplementation.Node LazySignature)
    (hn : st.nodes[i]! = some n) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    ∃ n', st'.nodes[i]! = some n' ∧ (n.send.isSome = true → n'.send = n.send) ∧
      (n.vproof.isSome = true → n'.vproof = n.vproof) := by
  intro st'
  by_cases hloc : ∃ ctx l, tr = .local_ i ctx l ∧ EnumeratedNetwork.TransitionOk st tr
  · obtain ⟨ctx, l, rfl, hok⟩ := hloc
    have hi : i < st.nodes.length := hok.1
    refine
      ⟨_, NodeStep.local_step_handle_n crypto (addr := addr) codec st i ctx l n hi hn hok, ?_⟩
    exact NodeStep.handle_keeps_n codec n _
  · refine ⟨n, ?_, fun _ => rfl, fun _ => rfl⟩
    rcases tr with g | ⟨dest, ctx, l⟩
    · rw [(NodeStep.other_step_n crypto (addr := addr) codec st (.global g) i trivial).1, hn]
    · by_cases hid : i = dest
      · subst hid
        have hnok : ¬ EnumeratedNetwork.TransitionOk st (.local_ i ctx l) :=
            fun h => hloc ⟨ctx, l, rfl, h⟩
        have : st'.nodes = st.nodes := by
          simp only [st']
          unfold EnumeratedNetwork.nextState
          rw [dite_eq_left_of_eq_true (eq_true hnok)]
          split <;> rfl
        rw [this, hn]
      · rw [(NodeStep.other_step_n crypto (addr := addr) codec st
            (.local_ dest ctx l) i hid).1, hn]

theorem NodeStep.min_eq_n (xs : Finset Nat) (m : Nat) (hm : m ∈ xs)
    (hle : ∀ x ∈ xs, m ≤ x) : Set_.min_ xs = m := by
  have hM := Set_.min_spec xs
  split at hM
  · rename_i h0; simp at h0; subst h0; simp at hm
  · obtain ⟨hmem, hb⟩ := hM
    simp only [Set_.boundedLess, decide_eq_true_eq] at hb
    exact Nat.le_antisymm (hb m hm) (hle _ hmem)

theorem firstPendingVoteBetween_stable {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (id : NodeID) (src : NodeID)
    (h1 : PendingMessagesInvar codec st) (h2 : Codec.Invertible codec) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    let evt := firstPendingVoteBetween codec st.sched.pendingm st.nodes id src
    let evt' := firstPendingVoteBetween codec st'.sched.pendingm
      st'.nodes id src
    evt.isSome ∧
    evt.get! ∈ pendingVotesBetween codec st'.sched.pendingm id src
    →
    evt = evt' := by
  intro st' evt evt' ⟨hs, hin'⟩
  have _h2 := h2
  have hm := NodeStep.firstPendingVoteBetween_mem_n codec st.sched.pendingm
      st.nodes id src hs
  have hcond : src < st.nodes.length ∧ st.nodes[src]!.isSome = true ∧
      st.nodes[src]!.get!.send.isSome = true ∧
        st.nodes[src]!.get!.vproof.isSome = true ∧
      (pendingVotesBetween codec st.sched.pendingm id src).card > 0 := by
    by_contra hc
    simp only [evt, firstPendingVoteBetween] at hs
    rw [ite_eq_right_iff.mpr (fun h => absurd h hc)] at hs
    simp at hs
  obtain ⟨c1, c2, c3, c4, c5⟩ := hcond
  obtain ⟨sn, hsn⟩ := Option.isSome_iff_exists.mp c2
  obtain ⟨sn', hsn', hk1, hk2⟩ :=
      NodeStep.node_keeps_n crypto (addr := addr) codec st tr src sn hsn
  rw [hsn, Option.get!_some] at c3 c4
  have hlen : st'.nodes.length = st.nodes.length :=
      NodeStep.ns_length_n crypto (addr := addr) codec st tr
  have hmin : Set_.min_ (messageEventCreatedSet
      (pendingVotesBetween codec st'.sched.pendingm id src)) =
      Set_.min_
        (messageEventCreatedSet
          (pendingVotesBetween codec st.sched.pendingm id src)) := by
    have hcm : (messageEventCreatedSet
        (pendingVotesBetween codec st.sched.pendingm id src)).card > 0 := by
      obtain ⟨e, he⟩ := Finset.card_pos.mp c5
      exact Finset.card_pos.mpr ⟨e.created, Finset.mem_image_of_mem _ he⟩
    have hM := Set_.min_spec (messageEventCreatedSet
      (pendingVotesBetween codec st.sched.pendingm id src))
    have h0 : ¬ (messageEventCreatedSet
        (pendingVotesBetween codec st.sched.pendingm id src)).card =
          0 := by omega
    simp only [h0, ↓reduceIte] at hM
    obtain ⟨hmem, hb⟩ := hM
    simp only [Set_.boundedLess, decide_eq_true_eq] at hb
    have hcr : evt.get!.created = Set_.min_ (messageEventCreatedSet
        (pendingVotesBetween codec st.sched.pendingm id src)) := by
      simp only [evt, firstPendingVoteBetween] at hs ⊢
      split_ifs at hs ⊢ with ha hb'
      · rfl
      · simp at hs
      · simp at hs
    apply NodeStep.min_eq_n
    · rw [← hcr]; exact Finset.mem_image_of_mem _ hin'
    · intro x hx
      simp only [messageEventCreatedSet, Finset.mem_image] at hx
      obtain ⟨e, he, rfl⟩ := hx
      have he' := he
      simp only [pendingVotesBetween, Finset.mem_filter] at he'
      rcases (NetworkSimplification.nextState_facts crypto _ _ st tr).2.2.2.2 _
          he'.1 with hold | hnew
      · apply hb
        refine Finset.mem_image_of_mem _ ?_
        simp only [pendingVotesBetween, Finset.mem_filter]
        exact ⟨hold, he'.2⟩
      · rw [hnew, ← hcr]
        have hp := hm
        simp only [pendingVotesBetween, Finset.mem_filter] at hp
        exact (h1 _ hp.1).2.1
  have hsn'' : st'.nodes[src]! = some sn' := hsn'
  have he0 : evt.get! =
      { created := Set_.min_ (messageEventCreatedSet
          (pendingVotesBetween codec st.sched.pendingm id src))
        dest := id
        src := src
        msg := codec.enc (HSViewChangeVoteImplementation.Message.vote src
          (codec.enc (rawVote sn.send.get!)) sn.vproof.get!.1)
        sigs := [codec.enc (rawVote sn.send.get!)] } := by
    simp only [evt, firstPendingVoteBetween] at hs ⊢
    split_ifs at hs ⊢ with ha hb'
    · simp [hsn]
    · simp at hs
    · simp at hs
  have hc5' : (pendingVotesBetween codec st'.sched.pendingm id src).card > 0 :=
    Finset.card_pos.mpr ⟨_, hin'⟩
  rw [he0] at hm hin'
  simp only [evt', evt, firstPendingVoteBetween, hlen, c1, hsn'', hsn,
    Option.isSome_some,
    Option.get!_some, hk1 c3, hk2 c4, c3, c4, c5, hc5', hmin, and_self,
      ↓reduceIte, hm,
    hin']

end HSViewChangeRemoveNetwork
