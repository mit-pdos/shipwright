import Lib4H.HSViewChangeVote.ReachableExtra
import Lib4H.HSViewChangeVote.RelayNext
import Lib4H.HSViewChangeVote.RelayTask

open Runtime (NodeID Time)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace HSViewChangeRemoveNetwork

def pendingVoteTransmissions (Nonce : Type)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (dir : Runtime.Directory)
    (node : HSViewChangeVoteImplementation.Node LazySignature) (pcert : Option
        (ValueCertificate × ViewValue)) (vproof : ViewProof × ViewValue ×
      Option ValueCertificate) : Finset EnumeratedNetwork.Transmission :=
  let vpcert := if vproof.2.2.isSome then some (vproof.2.2.get!, vproof.2.1) else none
  let pcert0 := if pcert.isSome then pcert else vpcert
  let pcert := if node.send.isNone then unwrapCert pcert0 else unwrapCert
                                                                node.send.get!
  let rmsg := HSViewChangeVoteImplementation.Message.rawVote pcert
  let rmsgdata := codec.enc rmsg
  let sig := rmsgdata
  let vmsg := HSViewChangeVoteImplementation.Message.vote node.params.id
    rmsgdata vproof.1
  let vmsgdata := codec.enc vmsg
  (Finset.range node.params.size).image (fun id =>
    ({ dest := EnumeratedNetwork.rankAddress dir id, msg := vmsgdata, sigs := [sig] } :
      EnumeratedNetwork.Transmission))

noncomputable def receiveMeasureAtH
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (duration : Nat) (base : Nat)
    (dest : NodeID) (src : NodeID) : (Nat × Nat) × HSViewChangeNetwork.Task :=
  let evt := firstPendingVoteBetween codec st.sched.pendingm st.nodes dest src
  if evt.isSome then
    ((base, 0), EnumeratedNetwork.Task.messageF evt.get!)
  else if src < st.nodes.length ∧ st.nodes[src]!.isSome then
    let snode := st.nodes[src]!.get!
    let sdeadline := snode.sent + duration
    if st.sched.time ≤ sdeadline then
      let left := sdeadline - st.sched.time
      ((base + 3, left), EnumeratedNetwork.Task.tickF)
    else if src ∉ st.sched.donet then
      ((base + 2, 0), EnumeratedNetwork.Task.timeoutF src)
    else if snode.time < st.sched.time then
      let left :=
          if snode.time ≤ sdeadline + 1 then sdeadline + 1 - snode.time else 0
      ((base + 1, left), EnumeratedNetwork.Task.timeoutF src)
    else
      ((base + 2, snode.time + 1 - st.sched.time), EnumeratedNetwork.Task.tickF)
  else
    ((0, 0), EnumeratedNetwork.Task.tickF)

noncomputable def measureH {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (params : List (Option HSViewChangeVoteAPI.Parameters))
    (atask : AbstractHSViewChangeVote.Task) (st : HSViewChangeNetwork.State) :
    (Nat × Nat) × HSViewChangeNetwork.Task :=
  let adest := match atask with
    | .sendF dest => dest
    | .receiveF dest => dest
    | .relayF dest => dest
  if adest < st.nodes.length ∧ st.nodes[adest]!.isSome then
    let node := st.nodes[adest]!.get!
    let duration :=
      ProtocolDefinitions.duration node.params.duration0 node.params.size
      node.params.view

    match atask with
    | .sendF _ =>
      if node.vproof.isNone then
        let src := SeqUtil.find (nodesStarted st.nodes)
        if src < st.nodes.length ∧ st.nodes[src]!.isSome then
          receiveMeasureAtH codec st duration (3 + src + src + src + src)
            adest src
        else
          ((0, 0), EnumeratedNetwork.Task.tickF)
      else
        let r := receiveMeasureAtH codec st duration 0 adest adest
        ((r.1.1 - 1, r.1.2), r.2)

    | .receiveF _ =>
      let target := receiveTarget codec params atask st
      let dest := target.1
      let src := target.2.1
      let base := target.2.2
      if base = 0 then
        ((0, 0), EnumeratedNetwork.Task.tickF)
      else
        receiveMeasureAtH codec st duration base dest src

    | .relayF _ => relayMeasure codec st adest

  else
    ((0, 0), EnumeratedNetwork.Task.tickF)

noncomputable def refinementH {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) :
    Route Nonce :=
  { refinementP crypto addr with measure := measureH }

theorem receiveMeasureAtH_spec
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (duration : Nat) (base : Nat)
    (dest : NodeID) (src : NodeID) :
    let res := receiveMeasureAtH codec st duration base dest src
    res.1.1 = 0 ∨ (base ≤ res.1.1 ∧ res.1.1 ≤ base + 3) := by
  simp only [receiveMeasureAtH]
  split_ifs <;> simp

theorem duration_mono_t (duration0 : Runtime.Time) (size : NodeID)
    (f v : Nat) (h : f ≤ v) :
    ProtocolDefinitions.duration duration0 size f ≤
      ProtocolDefinitions.duration duration0 size v :=
  ProtocolDefinitions.duration_grows duration0 size f v h

theorem interpretNodes_length_t
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) :
    (ProofBuilder.interpretNodes interpretNode codec cparams st).length =
      st.nodes.length := by
  simp [ProofBuilder.interpretNodes]

theorem interpretNodes_get_t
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

theorem seqHonest_get_t {T : Type} (nodes : List (Option T)) (i : Nat)
    (hi : i < nodes.length) :
    (AbstractHSViewChangeVote.seqHonest nodes)[i]! = nodes[i]!.isSome := by
  rw [getElem!_pos _ i
    (by simpa [AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes] using hi),
    getElem!_pos _ i hi]
  simp [AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes]

theorem nodesSent_get_t (nodes : List (Option AbstractHSViewChangeVote.Node))
    (i : Nat)
    (hi : i < nodes.length) : (AbstractHSViewChangeVote.nodesSent nodes)[i]! =
      (nodes[i]!.isSome && nodes[i]!.get!.send.isSome) := by
  rw [getElem!_pos _ i (by simpa [AbstractHSViewChangeVote.nodesSent] using hi),
    getElem!_pos _ i hi]
  simp [AbstractHSViewChangeVote.nodesSent]

theorem honest_view_partition_contains_sent_t {Nonce : Type}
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
  have hlen := interpretNodes_length_t codec cparams st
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
  rw [seqHonest_get_t _ i hlen'] at hh
  have hsome : st.nodes[i]!.isSome := by
    simp only [ast, ProofBuilder.interpretStateExtra] at hh
    rw [interpretNodes_get_t codec cparams st i hi] at hh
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
  rw [nodesSent_get_t _ i hlen']
  simp only [ast, ProofBuilder.interpretStateExtra]
  rw [interpretNodes_get_t codec cparams st i hi]
  rcases h : st.nodes[i]! with _ | n
  · simp [h] at hsome
  · simp only [h, Option.get!_some] at hs
    simp [interpretNode, hs.1]

theorem seqHonest_interp_t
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

theorem count_zero_of_find_t (w : List Bool) (h : SeqUtil.find w = w.length) :
    Partition.count w = 0 := by
  by_contra hc
  obtain ⟨hl, -⟩ := NetworkSimplification.find_true w (by omega)
  omega

theorem handle_step_t {Env LazySig : Type}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (n : HSViewChangeVoteImplementation.Node LazySig)
    (rt : NodeRuntime.Input Env HSViewChangeVoteAPI.Context LazySig) :
    (HSViewChangeVoteImplementation.handleHelper codec n rt).1.params = n.params ∧
    (n.send.isSome →
        (HSViewChangeVoteImplementation.handleHelper codec n rt).1.send.isSome) ∧
    ((HSViewChangeVoteImplementation.handleHelper codec n rt).1.voters =
        n.voters ∨
    ∃ x, (HSViewChangeVoteImplementation.handleHelper codec n rt).1.voters =
      n.voters ++ [x]) := by
  obtain ⟨sys, env, ctx, evt⟩ := rt
  unfold HSViewChangeVoteImplementation.handleHelper
  rcases evt with _ | etime | ⟨emsg, esigs⟩
  · simp only
    split
    · split_ifs <;> simp
    · simp
  · simp only
    generalize (!ctx.left () && n.send.isNone && ProtocolDefinitions.expired
      n.params.duration0 n.params.size
      (ctx.failures ()) (if n.vproof.isNone = true then
        if etime > n.time then etime else n.time
        else n.start) (if etime > n.time then etime else n.time) &&
        n.vproof.isSome) = b1
    generalize (!ctx.left () && n.send.isSome && ProtocolDefinitions.expired
      n.params.duration0 n.params.size
      (ctx.failures ()) n.sent (if etime > n.time then etime else n.time) &&
        n.vproof.isSome) = b2
    generalize n.vproof.isSome = b0
    cases b0 <;> cases b1 <;> cases b2 <;> simp
  · simp only
    rcases codec.dec emsg with _ | ⟨pcert | ⟨src, raw, proof⟩ | proof⟩
    · simp
    · simp
    · simp only
      by_cases c1 : src ∈ n.votes
      · simp [c1]
      by_cases c2 : src ≥ n.params.size
      · simp [c1, c2]
      by_cases c3 : esigs.length ≠ 1
      · simp [c1, c2, c3]
      simp only [c1, c2, c3, ↓reduceIte]
      rcases codec.dec raw with _ | ⟨pcert | _ | _⟩
      · simp
      · simp only
        generalize (sys.verify src raw esigs[0]! () &&
          (if n.vproof.isSome = true then RuntimeLibrary.futureTrue
            else ctx.checkViewProof proof) ()) = b1
        generalize (!(!pcert.isSome || ((if pcert.isSome = true then ctx.checkPrepareCertificate
          pcert.get! else RuntimeLibrary.futureNone) ()).isSome)) = b2
        generalize (Quorum.superminority n.params.size
          (n.voters ++
            [(src, ({ raw := raw, pcert := pcert, sig := esigs[0]! } :
            HSViewChangeVoteImplementation.Record))]).length &&
              n.send.isNone) = b3
        cases b1 <;> cases b2 <;> cases b3 <;> simp
      · simp

      · simp
    · simp only; split_ifs <;> simp [HSViewChangeVoteImplementation.enterBy, HSViewChangeVoteImplementation.relayEntry]
theorem nextState_local_eq_t {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (dest : Nat) (ctx : Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l)) :
    EnumeratedNetwork.nextState crypto addr handle st (.local_ dest ctx l) =
      let time := if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0
      let input : Runtime.Input Buffer Context LazySignature :=
        { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
            st.sched.signed time,
          env := ∅, ctx := ctx, evt :=
            EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) }
      let r := handle (st.nodes[dest]!.get h.2.1) input
      { sched := EnumeratedNetwork.schedTransmit crypto
            addr (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l)) r.2 dest,
        nodes := st.nodes.set dest (some r.1) } := by
  unfold EnumeratedNetwork.nextState
  simp only [h, not_true_eq_false, dite_false]

theorem nextNode_step_t {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (i : Nat) (hi : i < st.nodes.length) (hs : st.nodes[i]!.isSome) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    st'.nodes.length = st.nodes.length ∧ st'.nodes[i]!.isSome ∧
    st'.nodes[i]!.get!.params = st.nodes[i]!.get!.params ∧
    (st.nodes[i]!.get!.send.isSome → st'.nodes[i]!.get!.send.isSome) ∧
    (st'.nodes[i]!.get!.voters = st.nodes[i]!.get!.voters ∨
      ∃ x, st'.nodes[i]!.get!.voters = st.nodes[i]!.get!.voters ++ [x]) := by
  intro st'
  have hlen : st'.nodes.length = st.nodes.length :=
    (NetworkSimplification.nextState_facts crypto _ _ st tr).2.2.1
  refine ⟨hlen, ?_⟩
  by_cases hok : EnumeratedNetwork.TransitionOk st tr
  · rcases tr with g | ⟨dest, ctx, l⟩
    · have : st'.nodes = st.nodes := by
        simp only [st']
        unfold EnumeratedNetwork.nextState
        simp only [hok, not_true_eq_false, dite_false]
        split <;> rfl
      rw [this]
      exact ⟨hs, rfl, id, Or.inl rfl⟩
    · have heq := nextState_local_eq_t (addr := addr) crypto
        (HSViewChangeVoteImplementation.program.handle codec) st dest ctx l hok
      simp only [st'] at hlen ⊢
      rw [heq]
      dsimp only
      by_cases hd : i = dest
      · subst hd
        rw [getElem!_pos _ i (by simpa using hi), List.getElem_set_self,
            Option.get!_some]
        refine ⟨rfl, ?_⟩
        have hnd : st.nodes[i]!.get hok.2.1 =
            st.nodes[i]!.get! := by rw [Option.get_eq_get!]
        rw [hnd]
        exact handle_step_t codec _ _
      · have : ∀ x, (st.nodes.set dest x)[i]! = st.nodes[i]! := by
          intro x
          rw [getElem!_pos _ i (by simpa using hi), getElem!_pos _ i hi,
            List.getElem_set_ne (Ne.symm hd)]
        rw [this]
        exact ⟨hs, rfl, id, Or.inl rfl⟩
  · have : st'.nodes = st.nodes := by
      simp only [st']
      unfold EnumeratedNetwork.nextState
      simp only [hok, not_false_eq_true, dite_true]
      split <;> rfl
    rw [this]
    exact ⟨hs, rfl, id, Or.inl rfl⟩

theorem next_voters_t {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (i : Nat) (hi : i < st.nodes.length) (hs : st.nodes[i]!.isSome) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    st'.nodes.length = st.nodes.length ∧ st'.nodes[i]!.isSome ∧
    (st'.nodes[i]!.get!.voters = st.nodes[i]!.get!.voters ∨
      ∃ x, st'.nodes[i]!.get!.voters = st.nodes[i]!.get!.voters ++ [x]) := by
  obtain ⟨a, b, -, -, c⟩ := nextNode_step_t crypto (addr := addr) codec st tr i hi hs
  exact ⟨a, b, c⟩

theorem voterPartition_sent_aux {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (atask : AbstractHSViewChangeVote.Task) (st : HSViewChangeNetwork.State)
    (id : NodeID) (h1 : Invar crypto codec cparams st)
    (h2 : id < st.nodes.length) (h3 : st.nodes[id]!.isSome) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let dnode := st.nodes[id]!.get!
    let hpart := AbstractHSViewChangeVote.seqHonest ast.nodes
    let vpart := voterPartition st.nodes.length dnode.voters
    let spart := AbstractHSViewChangeVote.nodesSent ast.nodes
    let hvpart := Partition.and_ hpart vpart
    let nhvpart := Partition.compl_ hvpart spart
    let src := SeqUtil.find nhvpart
    src = nhvpart.length ∧
    AbstractHSViewChangeVote.MajoritySent ast.nodes
    →
    dnode.send.isSome := by
  intro ast dnode hpart vpart spart hvpart nhvpart src ⟨hsrc, hmaj⟩
  have hni : NodeInvar crypto codec st id dnode := h1.1 id ⟨h2, h3⟩
  obtain ⟨-, -, i3, -, -, -, -, -, -, i10, -, -, -, -, -, -, -, -, -, -,
      -, hc, hv⟩ := hni
  have hsub : Partition.sub_ hvpart spart :=
    honest_view_partition_contains_sent_t crypto codec cparams st dnode.votes
      dnode.voters h1 hv
  have hneg := Partition.negate hvpart spart hsub
  have h0 : Partition.count nhvpart = 0 := count_zero_of_find_t nhvpart hsrc
  have hlen : ast.nodes.length = st.nodes.length :=
      interpretNodes_length_t codec cparams st
  have hhv : Partition.count hvpart ≤ Partition.count vpart :=
    Partition.less_eq _ _ (Partition.and_sub hpart vpart (by
      simp [hpart, vpart, voterPartition,
          ← AbstractHSViewChangeVote.seqHonest_spec, hlen])).2
  have hsm : Partition.count hpart + Partition.count hpart +
      Partition.count hpart > st.nodes.length + st.nodes.length := by
    have := h1.2.2.2
    have heq : hpart = AbstractHSViewChangeVote.seqHonest st.nodes := by
      simp [hpart, ast, ProofBuilder.interpretStateExtra, seqHonest_interp_t]
    rw [heq]
    simpa [Quorum.supermajority] using this
  have hm2 : Partition.count spart +
      Partition.count spart > Partition.count hpart := by
    have := hmaj
    simp only [AbstractHSViewChangeVote.MajoritySent, Quorum.majority,
        decide_eq_true_eq] at this
    exact this
  have : Partition.count hvpart = Partition.count spart := by
    have := hneg.2; simp only [nhvpart] at h0; omega
  have hc' : Partition.count vpart = dnode.voters.length := hc
  apply i10.2
  rw [i3]
  simp only [Quorum.superminority, decide_eq_true_eq]
  omega

theorem seqHonest_next_t {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce) :
    AbstractHSViewChangeVote.seqHonest (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st tr).nodes =
      AbstractHSViewChangeVote.seqHonest st.nodes :=
  ProofBuilder.nextState_map_isSome crypto
    addr (HSViewChangeVoteImplementation.program.handle codec) st tr

theorem and_get_t (a b : Partition.T) (i : Nat) (hl : a.length = b.length)
    (hi : i < a.length) : (Partition.and_ a b)[i]! = (a[i]! && b[i]!) := by
  rw [Partition.and_eq hl, getElem!_pos _ i (by simp; omega),
    getElem!_pos a i hi, getElem!_pos b i (by omega)]
  simp

theorem voterPartition_growth_aux {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (atask : AbstractHSViewChangeVote.Task) (st : HSViewChangeNetwork.State)
    (tr : HSViewChangeNetwork.Transition Nonce) (id : NodeID)
    (h1 : id < st.nodes.length) (h2 : st.nodes[id]!.isSome) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st'
    let node := st.nodes[id]!.get!
    let node' := st'.nodes[id]!.get!
    let hpart := AbstractHSViewChangeVote.seqHonest ast.nodes
    let hpart' := AbstractHSViewChangeVote.seqHonest ast'.nodes
    let vpart := voterPartition st.nodes.length node.voters
    let vpart' := voterPartition st'.nodes.length node'.voters
    let hvpart' := Partition.and_ hpart' vpart'
    let hvpart := Partition.and_ hpart vpart
    Partition.sub_ hvpart hvpart' := by
  intro st' ast ast' node node' hpart hpart' vpart vpart' hvpart' hvpart
  obtain ⟨hlen, -, hvs⟩ := next_voters_t crypto (addr := addr) codec st tr id h1 h2
  have hh : hpart' = hpart := by
    simp only [hpart', hpart, ast', ast, ProofBuilder.interpretStateExtra,
        seqHonest_interp_t]
    exact seqHonest_next_t crypto (addr := addr) codec st tr
  have hlh : hpart.length = st.nodes.length := by
    simp [hpart, ast, ProofBuilder.interpretStateExtra,
      ← AbstractHSViewChangeVote.seqHonest_spec, interpretNodes_length_t]
  have hlen' : st'.nodes.length = st.nodes.length := hlen
  have hv : vpart' = voterPartition st.nodes.length node'.voters := by
    simp only [vpart', hlen']
  apply Partition.sub_and_of_pointwise _ _ _ st.nodes.length hlh
      (by simp [vpart, voterPartition])
  · simp [hvpart', hh, hv, Partition.and_eq, hlh, voterPartition]
  intro i hi ha hb
  rw [and_get_t _ _ i (by rw [hh, hv, hlh]; simp [voterPartition])
      (by rw [hh, hlh]; exact hi), hh, ha, hv, Bool.true_and]
  simp only [vpart, voterPartition] at hb
  simp only [voterPartition]
  rw [Dafny.Seq.getElem!_gen _ _ i hi] at hb ⊢
  simp only [decide_eq_true_eq] at hb ⊢
  simp only [HSViewChangeVoteImplementation.voterIDs, Dafny.Set.mem_ofFn] at hb ⊢
  obtain ⟨k, hk, hke⟩ := hb
  rcases hvs with hvs | ⟨x, hvs⟩
  · exact ⟨k, by simp only [node'] at hvs ⊢; rw [hvs]; exact hk,
      by simp only [node'] at hvs ⊢; rw [hvs]; exact hke⟩
  · refine ⟨k, by simp only [node'] at hvs ⊢; rw [hvs]; simp
                                        only [List.length_append,
      List.length_singleton]; simp only [node] at hk; omega, ?_⟩
    simp only [node'] at hvs ⊢
    rw [hvs, ← hke]
    simp only [node] at hk ⊢
    rw [getElem!_pos _ k (by rw [List.length_append]; omega),
      getElem!_pos _ k hk, List.getElem_append_left hk]

theorem nodesSent_interp_t
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (i : Nat) (hi : i < st.nodes.length) :
    (AbstractHSViewChangeVote.nodesSent
      (ProofBuilder.interpretNodes interpretNode codec cparams st))[i]! =
      (st.nodes[i]!.isSome && st.nodes[i]!.get!.send.isSome) := by
  rw [getElem!_pos _ i (by simpa [AbstractHSViewChangeVote.nodesSent,
    ProofBuilder.interpretNodes] using hi), getElem!_pos _ i hi]
  simp only [AbstractHSViewChangeVote.nodesSent, ProofBuilder.interpretNodes,
    Dafny.Seq.getElem_gen, Fin.getElem_fin]
  rcases st.nodes[i]'hi with _ | n <;> simp [interpretNode]

theorem compl_get_t (a b : Partition.T) (i : Nat)
    (h : i < (Partition.compl_ a b).length ∧
        (Partition.compl_ a b)[i]! = true) :
    i < a.length ∧ i < b.length ∧ a[i]! = false ∧ b[i]! = true := by
  by_cases hs : Partition.sub_ a b
  · have hl := Partition.sub_length hs
    rw [Partition.compl_eq hs] at h
    obtain ⟨h1, h2⟩ := h
    simp only [List.length_zipWith] at h1
    rw [getElem!_pos _ i (by simp; omega)] at h2
    simp only [List.getElem_zipWith, Bool.and_eq_true, Bool.not_eq_true'] at h2
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [getElem!_pos a i (by omega)]; exact h2.1
    · rw [getElem!_pos b i (by omega)]; exact h2.2
  · have : Partition.compl_ a b = [] := by simp [Partition.compl_, hs]
    rw [this] at h; simp at h

theorem receiveTarget_sender_aux {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (dest : NodeID)
    (src : NodeID) (h1 : Invar crypto codec cparams st)
    (h2 : dest < st.nodes.length ∧ st.nodes[dest]!.isSome) (h3 :
      let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
      let hpart := AbstractHSViewChangeVote.seqHonest ast.nodes
      let spart := AbstractHSViewChangeVote.nodesSent ast.nodes
      let vpart := voterPartition st.nodes.length st.nodes[dest]!.get!.voters
      let nhvpart := Partition.compl_ (Partition.and_ hpart vpart) spart
      src < nhvpart.length ∧ nhvpart[src]! = true) :
    src < st.nodes.length ∧
    st.nodes[src]!.isSome ∧
    st.nodes[src]!.get!.send.isSome ∧
    ¬ (voterPartition st.nodes.length st.nodes[dest]!.get!.voters)[src]! := by
  have _h1 :=
      h1
  have _h2 := h2
  obtain ⟨ha, hb, hc, hd⟩ := compl_get_t _ _ src h3
  have hlenA := interpretNodes_length_t codec cparams st
  simp only [AbstractHSViewChangeVote.nodesSent, Dafny.Seq.length_gen,
    ProofBuilder.interpretStateExtra, hlenA] at hb
  have hsent := nodesSent_interp_t codec cparams st src hb
  simp only [ProofBuilder.interpretStateExtra] at hd hc
  rw [hsent] at hd
  simp only [Bool.and_eq_true] at hd
  refine ⟨hb, hd.1, hd.2, ?_⟩
  have hh : (AbstractHSViewChangeVote.seqHonest
      (ProofBuilder.interpretNodes interpretNode codec cparams st))[src]! =
        true := by
    rw [seqHonest_interp_t, seqHonest_get_t _ _ hb]; exact hd.1
  rw [and_get_t _ _ src
    (by simp [← AbstractHSViewChangeVote.seqHonest_spec, hlenA, voterPartition])
    (by rw [← AbstractHSViewChangeVote.seqHonest_spec, hlenA]; exact hb),
      hh] at hc
  simpa using hc

private noncomputable def targetDestT
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (atask : AbstractHSViewChangeVote.Task)
    (st : HSViewChangeNetwork.State) : Nat :=
  let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
    interpretNode st
  let hpart := AbstractHSViewChangeVote.seqHonest ast.nodes
  let spart := AbstractHSViewChangeVote.nodesSent ast.nodes
  if spart ≠ hpart then SeqUtil.find (Partition.compl_ spart hpart) else
    match atask with
    | .sendF dest => dest
    | .receiveF dest => dest
    | .relayF dest => dest

theorem receiveTarget_unfold_t
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (atask : AbstractHSViewChangeVote.Task) (st : HSViewChangeNetwork.State) :
    receiveTarget codec cparams atask st =
      let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
      let hpart := AbstractHSViewChangeVote.seqHonest ast.nodes
      let hsize := Partition.count hpart
      let spart := AbstractHSViewChangeVote.nodesSent ast.nodes
      let nspart := Partition.compl_ spart hpart
      let dest := targetDestT codec cparams atask st
      if dest < st.nodes.length ∧ st.nodes[dest]!.isSome then
        let dnode := st.nodes[dest]!.get!
        let vpart := voterPartition st.nodes.length dnode.voters
        let hvpart := Partition.and_ hpart vpart
        let hvsize := Partition.count hvpart
        let left := if hvsize ≤ hsize then hsize - hvsize else 0
        let nhvpart := Partition.compl_ hvpart spart
        let src := SeqUtil.find nhvpart
        (dest, src, receiveBase (Partition.count nspart) hsize left)
      else
        (dest, 0, 0) := rfl

theorem receiveTarget_at_t
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (atask : AbstractHSViewChangeVote.Task) (st : HSViewChangeNetwork.State)
    (hv : targetDestT codec cparams atask st < st.nodes.length ∧
      st.nodes[targetDestT codec cparams atask st]!.isSome) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let hpart := AbstractHSViewChangeVote.seqHonest ast.nodes
    let spart := AbstractHSViewChangeVote.nodesSent ast.nodes
    let d := targetDestT codec cparams atask st
    let target := receiveTarget codec cparams atask st
    target.1 = d ∧
    target.2.1 = SeqUtil.find (Partition.compl_ (Partition.and_ hpart
      (voterPartition st.nodes.length st.nodes[d]!.get!.voters)) spart) ∧
    target.2.2 ≠ 0 := by
  intro ast hpart spart d target
  simp only [target, receiveTarget_unfold_t]
  simp only [hv, and_self, ↓reduceIte]
  refine ⟨rfl, rfl, ?_⟩
  exact Nat.ne_of_gt
      (Nat.lt_of_lt_of_le (by decide : 0 < 4) (receiveBase_spec _ _ _))

theorem sub_sent_honest_t (nodes : List (Option AbstractHSViewChangeVote.Node)) :
    Partition.sub_ (AbstractHSViewChangeVote.nodesSent nodes)
    (AbstractHSViewChangeVote.seqHonest nodes) := by
  rw [Partition.sub_iff]
  refine
      ⟨by simp
           [AbstractHSViewChangeVote.nodesSent, AbstractHSViewChangeVote.seqHonest,
           EnumeratedNetwork.honestNodes], ?_⟩
  intro i h h' hi
  simp only [AbstractHSViewChangeVote.nodesSent, AbstractHSViewChangeVote.seqHonest,
    EnumeratedNetwork.honestNodes,
    Dafny.Seq.getElem_gen, Bool.and_eq_true, List.getElem_map] at hi ⊢
  exact hi.1

theorem find_set_t (w : List Bool) (h : SeqUtil.find w ≠ w.length) :
    SeqUtil.find w < w.length ∧ w[SeqUtil.find w]! = true := by
  have hs := SeqUtil.find_spec w
  have hl : SeqUtil.find w < w.length := by omega
  exact ⟨hl, by rw [getElem!_pos w _ hl]; exact hs.2 hl⟩

theorem receive_early_send_target_aux {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (atask : AbstractHSViewChangeVote.Task) (st : HSViewChangeNetwork.State)
    (h1 : Invar crypto codec cparams st) (h2 :
      let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
      AbstractHSViewChangeVote.seqHonest ast.nodes ≠
        AbstractHSViewChangeVote.nodesSent ast.nodes ∧
      AbstractHSViewChangeVote.MajoritySent ast.nodes) :
    let target := receiveTarget codec cparams atask st
    let dest := target.1
    let src := target.2.1
    let base := target.2.2
    base ≠ 0 ∧
    dest < st.nodes.length ∧
    st.nodes[dest]!.isSome ∧
    src < st.nodes.length ∧
    st.nodes[src]!.isSome ∧
    st.nodes[src]!.get!.send.isSome ∧
    ¬ (voterPartition st.nodes.length st.nodes[dest]!.get!.voters)[src]! := by
  intro target dest src base
  obtain ⟨hne, hmaj⟩ := h2
  set ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
    interpretNode st
    with hast
  have hlenA : ast.nodes.length = st.nodes.length :=
      interpretNodes_length_t codec cparams st
  have hsub := sub_sent_honest_t ast.nodes
  have hneg := Partition.negate _ _ hsub
  have hlt := Partition.less _ _ hsub (Ne.symm hne)
  have hd : targetDestT codec cparams atask st = SeqUtil.find
        (Partition.compl_ (AbstractHSViewChangeVote.nodesSent ast.nodes)
        (AbstractHSViewChangeVote.seqHonest ast.nodes)) := by
    simp only [targetDestT, ← hast, ne_eq, Ne.symm hne,
        not_false_eq_true, ↓reduceIte]
  obtain ⟨hdl, hdt⟩ := NetworkSimplification.find_true (Partition.compl_
    (AbstractHSViewChangeVote.nodesSent ast.nodes)
      (AbstractHSViewChangeVote.seqHonest ast.nodes))
    (by have := hneg.2; omega)
  have hdt' : (Partition.compl_ (AbstractHSViewChangeVote.nodesSent ast.nodes)
      (AbstractHSViewChangeVote.seqHonest ast.nodes))[SeqUtil.find
        (Partition.compl_
        (AbstractHSViewChangeVote.nodesSent ast.nodes)
        (AbstractHSViewChangeVote.seqHonest ast.nodes))]! = true := by
    rw [getElem!_pos
      (Partition.compl_ (AbstractHSViewChangeVote.nodesSent ast.nodes)
      (AbstractHSViewChangeVote.seqHonest ast.nodes)) _ hdl]; exact hdt
  obtain ⟨-, hb, hc, hdd⟩ := compl_get_t _ _ _ ⟨hdl, hdt'⟩
  rw [← hd] at hb hc hdd
  have hbl : targetDestT codec cparams atask st < st.nodes.length := by
    rw [← AbstractHSViewChangeVote.seqHonest_spec, hlenA] at hb; exact hb
  have hds : st.nodes[targetDestT codec cparams atask st]!.isSome := by
    rw [hast, ProofBuilder.interpretStateExtra, seqHonest_interp_t,
        seqHonest_get_t _ _ hbl] at hdd
    exact hdd
  have hsend :
      st.nodes[targetDestT codec cparams atask st]!.get!.send.isNone := by
    rw [hast, ProofBuilder.interpretStateExtra, nodesSent_interp_t codec
      cparams st _ hbl, hds, Bool.true_and] at hc
    simpa using hc
  obtain ⟨t1, t2, t3⟩ := receiveTarget_at_t codec cparams atask st ⟨hbl, hds⟩
  simp only [← hast] at t2
  have hdest : dest = targetDestT codec cparams atask st := t1
  have hsrc : src = _ := t2
  rw [hdest, hsrc]
  refine ⟨t3, hbl, hds, ?_⟩
  by_cases hf : SeqUtil.find (Partition.compl_ (Partition.and_
      (AbstractHSViewChangeVote.seqHonest ast.nodes)
        (voterPartition st.nodes.length
        st.nodes[targetDestT codec cparams atask st]!.get!.voters))
      (AbstractHSViewChangeVote.nodesSent ast.nodes)) =
      (Partition.compl_ (Partition.and_
      (AbstractHSViewChangeVote.seqHonest ast.nodes)
        (voterPartition st.nodes.length
        st.nodes[targetDestT codec cparams atask st]!.get!.voters))
      (AbstractHSViewChangeVote.nodesSent ast.nodes)).length
  · exfalso
    have := voterPartition_sent_aux crypto codec cparams atask st _ h1
        hbl hds ⟨hf, hmaj⟩
    simp_all
  · exact receiveTarget_sender_aux crypto codec cparams st _ _ h1 ⟨hbl, hds⟩
        (find_set_t _ hf)

theorem receive_final_target_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (atask : AbstractHSViewChangeVote.Task)
    (st : HSViewChangeNetwork.State) (adest : Nat)
    (h1 : Invar crypto codec cparams st)
    (h2 : adest < st.nodes.length ∧ st.nodes[adest]!.isSome)
    (h3 : st.nodes[adest]!.get!.cert.isNone) (h4 :
      let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
      AbstractHSViewChangeVote.seqHonest ast.nodes =
        AbstractHSViewChangeVote.nodesSent ast.nodes)
    (hTD : targetDestT codec cparams atask st = adest) :
    let target := receiveTarget codec cparams atask st
    let dest := target.1
    let src := target.2.1
    let base := target.2.2
    base ≠ 0 ∧ dest = adest ∧
    src < st.nodes.length ∧
    st.nodes[src]!.isSome ∧
    st.nodes[src]!.get!.send.isSome ∧
    ¬ (voterPartition st.nodes.length st.nodes[dest]!.get!.voters)[src]! := by
  intro target dest src base
  set ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
    interpretNode st
    with hast
  have hlenA : ast.nodes.length = st.nodes.length :=
      interpretNodes_length_t codec cparams st
  obtain ⟨t1, t2, t3⟩ :=
      receiveTarget_at_t codec cparams atask st (by rw [hTD]; exact h2)
  simp only [← hast, hTD] at t1 t2
  have hdest : dest = adest := t1
  have hsrc : src = _ := t2
  rw [hdest, hsrc]
  refine ⟨t3, rfl, ?_⟩
  set dnode := st.nodes[adest]!.get! with hdn
  have hni : NodeInvar crypto codec st adest dnode := h1.1 adest h2
  obtain ⟨-, -, i3, -, -, -, i7, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, hc, hv⟩ := hni
  set hpart := AbstractHSViewChangeVote.seqHonest ast.nodes with hhp
  set vpart := voterPartition st.nodes.length dnode.voters with hvp
  set spart := AbstractHSViewChangeVote.nodesSent ast.nodes with hsp
  set hvpart := Partition.and_ hpart vpart with hhv
  by_cases hf : SeqUtil.find (Partition.compl_ hvpart spart) =
      (Partition.compl_ hvpart spart).length
  · exfalso
    have h0 := count_zero_of_find_t _ hf
    have hsub : Partition.sub_ hvpart spart :=
      honest_view_partition_contains_sent_t crypto codec cparams st dnode.votes
        dnode.voters h1 hv
    have hneg := (Partition.negate hvpart spart hsub).2
    have hhvle : Partition.count hvpart ≤ Partition.count vpart :=
      Partition.less_eq _ _ (Partition.and_sub hpart vpart (by
        simp [hpart, vpart, voterPartition,
            ← AbstractHSViewChangeVote.seqHonest_spec, hlenA])).2
    have hsm : Partition.count hpart + Partition.count hpart +
        Partition.count hpart > st.nodes.length + st.nodes.length := by
      have := h1.2.2.2
      have heq : hpart = AbstractHSViewChangeVote.seqHonest st.nodes := by
        simp [hpart, ast, ProofBuilder.interpretStateExtra, seqHonest_interp_t]
      rw [heq]
      simpa [Quorum.supermajority] using this
    have hhs : hpart = spart := h4
    have hc' : Partition.count vpart = dnode.voters.length := hc
    have hcs : Partition.count spart = Partition.count hpart := by rw [hhs]
    apply i7 h3
    simp only [Quorum.supermajority, decide_eq_true_eq, i3]
    omega
  · exact receiveTarget_sender_aux crypto codec cparams st _ _ h1 h2
        (find_set_t _ hf)

theorem receive_final_target_aux {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (atask : AbstractHSViewChangeVote.Task) (st : HSViewChangeNetwork.State)
    (h1 : Invar crypto codec cparams st)
    (h2 : match atask with
      | .sendF adest => adest < st.nodes.length ∧ st.nodes[adest]!.isSome
      | .receiveF adest => adest < st.nodes.length ∧ st.nodes[adest]!.isSome
      | .relayF adest => False)
    (h3 : match atask with
      | .sendF adest => st.nodes[adest]!.get!.cert.isNone
      | .receiveF adest => st.nodes[adest]!.get!.cert.isNone
      | .relayF adest => False)
    (h4 :
      let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
      AbstractHSViewChangeVote.seqHonest ast.nodes =
        AbstractHSViewChangeVote.nodesSent ast.nodes) :
    let target := receiveTarget codec cparams atask st
    let dest := target.1
    let src := target.2.1
    let base := target.2.2
    base ≠ 0 ∧
    (match atask with
     | .sendF adest => dest = adest
     | .receiveF adest => dest = adest
     | .relayF adest => dest = adest) ∧
    src < st.nodes.length ∧
    st.nodes[src]!.isSome ∧
    st.nodes[src]!.get!.send.isSome ∧
    ¬ (voterPartition st.nodes.length st.nodes[dest]!.get!.voters)[src]! := by
  cases atask with
  | relayF _ => exact h2.elim
  | sendF adest =>
    exact receive_final_target_at crypto codec cparams _ st adest h1 h2 h3 h4
      (by simp only [targetDestT, h4, ne_eq, not_true_eq_false, ↓reduceIte])
  | receiveF adest =>
    exact receive_final_target_at crypto codec cparams _ st adest h1 h2 h3 h4
      (by simp only [targetDestT, h4, ne_eq, not_true_eq_false, ↓reduceIte])

theorem task_at_iff_t {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (atask : AbstractHSViewChangeVote.Task) (st : HSViewChangeNetwork.State)
    (tr : HSViewChangeNetwork.Transition Nonce) :
    ProofBuilder.ReducedConditionsTaskAt crypto addr codec cparams
      Orders.NatNat interpretExtra
      interpretNode (fun _ => interpretTransition crypto addr) measureH (InvarP crypto addr)
        HSViewChangeVoteImplementation.program
      (AbstractHSViewChangeVote.Fair (validator crypto codec) crypto codec)
      AbstractHSViewChangeVote.ContextStep atask st tr ↔
      (InvarP crypto addr codec cparams st → AbstractHSViewChangeVote.ContextStep
        (ProofBuilder.interpretStateExtra codec cparams interpretExtra
            interpretNode st)
        { base := NetworkAbstraction.filterTransition st tr,
          abs := interpretTransition crypto addr codec cparams st tr } →
      AbstractHSViewChangeVote.Fair ((validator crypto) codec) crypto codec atask
        (ProofBuilder.interpretStateExtra codec cparams interpretExtra
            interpretNode st)
        { base := NetworkAbstraction.filterTransition st tr,
          abs := interpretTransition crypto addr codec cparams st tr } ∨
      (let m := measureH crypto codec cparams atask st
       let m' := measureH crypto codec cparams atask
         (EnumeratedNetwork.nextState crypto
             addr (HSViewChangeVoteImplementation.program.handle codec) st tr)
       (m'.1.1 < m.1.1 ∨ (m'.1.1 = m.1.1 ∧ m'.1.2 < m.1.2)) ∨
       (¬ SimpleNetwork.Fair m.2 st tr ∧ m.1 = m'.1 ∧ m.2 = m'.2))) :=
  ⟨fun h hinv hcs => h ⟨hinv, hcs⟩, fun h hinv => h hinv.1 hinv.2⟩

theorem interpretNode_fields_t
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (i : Nat) (hi : i < st.nodes.length)
    (hs : st.nodes[i]!.isSome) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    ast.nodes[i]!.isSome = st.nodes[i]!.isSome ∧
    ast.nodes[i]!.get!.recv = st.nodes[i]!.get!.cert.isSome ∧
    ast.nodes[i]!.get!.send = st.nodes[i]!.get!.send ∧
    ast.nodes[i]!.get!.vproof = st.nodes[i]!.get!.vproof := by
  intro ast
  simp only [ast, ProofBuilder.interpretStateExtra]
  rw [interpretNodes_get_t codec cparams st i hi]
  rcases hn : st.nodes[i]! with _ | n
  · rw [hn] at hs; simp at hs
  · simp [interpretNode]

theorem filter_local_t {N C NN : Type} (st : EnumeratedNetwork.State N)
    (dest : Nat) (ctx : C) (l : EnumeratedNetwork.LocalTransition NN) :
    NetworkAbstraction.filterTransition st (.local_ dest ctx l) =
      .local_ dest ctx l := by
  simp [NetworkAbstraction.filterTransition]

theorem contextStep_concrete_t {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (dest : NodeID)
    (ctx : HSViewChangeVoteAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hd : dest < st.nodes.length) (hs : st.nodes[dest]!.isSome = true)
    (hcs : AbstractHSViewChangeVote.ContextStep
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st)
      ({ base := NetworkAbstraction.filterTransition st (.local_ dest ctx l),
         abs := interpretTransition crypto addr codec cparams st
           (.local_ dest ctx l) } :
        AbstractHSViewChangeVote.Transition Private Nonce)) :
    ValidContext st.nodes ctx := by
  have h := (AbstractHSViewChangeVote.contextStep_old _ _).1 hcs
  simp only [filter_local_t] at h
  apply concrete_validContext codec cparams st ctx
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  refine h ⟨by simpa [ProofBuilder.interpretStateExtra,
    interpretNodes_length_t] using hd, ?_⟩
  simp only [ProofBuilder.interpretStateExtra]
  rw [interpretNodes_get_t codec cparams st dest hd, hn]
  rfl

theorem liveStep_concrete_t {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (hI : Invar crypto codec cparams st)
    (hlive : AbstractHSViewChangeVote.LiveStep
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st)
      ({ base := NetworkAbstraction.filterTransition st tr,
         abs := interpretTransition crypto addr codec cparams st tr } :
        AbstractHSViewChangeVote.Transition Private Nonce)) :
    ∀ i ctx l, tr = .local_ i ctx l → i < st.nodes.length →
      st.nodes[i]!.isSome →
      ctx.left () = false ∧
      ctx.failures () ≤ st.nodes[i]!.get!.params.view := by
  intro i ctx l htr hi hs
  subst htr
  have h := (AbstractHSViewChangeVote.liveStep_old _ _).1 hlive
  simp only [filter_local_t] at h
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨hl, hf⟩ := h ⟨by simpa [ProofBuilder.interpretStateExtra,
    interpretNodes_length_t] using hi, by
      simp only [ProofBuilder.interpretStateExtra]
      rw [interpretNodes_get_t codec cparams st i hi, hn]
      rfl⟩
  obtain ⟨-, hview, -⟩ := hI.1 i ⟨hi, hs⟩
  refine ⟨by simpa using hl, ?_⟩
  rw [hview]
  simpa [ProofBuilder.interpretStateExtra, interpretExtra] using hf

theorem receiveTarget_cases_t
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (atask : AbstractHSViewChangeVote.Task) (st : HSViewChangeNetwork.State) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let hpart := AbstractHSViewChangeVote.seqHonest ast.nodes
    let spart := AbstractHSViewChangeVote.nodesSent ast.nodes
    let d := targetDestT codec cparams atask st
    let target := receiveTarget codec cparams atask st
    let hvpart := Partition.and_ hpart
      (voterPartition st.nodes.length st.nodes[d]!.get!.voters)
    target.1 = d ∧
    (¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome) → target.2.2 = 0) ∧
    (d < st.nodes.length ∧ st.nodes[d]!.isSome →
      target.2.1 = SeqUtil.find (Partition.compl_ hvpart spart) ∧
      target.2.2 = receiveBase (Partition.count (Partition.compl_ spart hpart))
        (Partition.count hpart)
        (if Partition.count hvpart ≤ Partition.count hpart then
          Partition.count hpart - Partition.count hvpart else 0)) := by
  intro ast hpart spart d target hvpart
  simp only [target, receiveTarget_unfold_t]
  refine ⟨?_, fun hv => ?_, fun hv => ?_⟩
  · split <;> rfl
  · simp only [d] at hv; simp only [hv, ↓reduceIte]
  · simp only [d] at hv; simp only [hv, and_self, ↓reduceIte]; exact ⟨rfl, rfl⟩

theorem sub_of_get_t (a b : Partition.T) (hl : a.length = b.length)
    (h : ∀ i, i < a.length → a[i]! = true → b[i]! = true) :
      Partition.sub_ a b := by
  rw [Partition.sub_iff]
  refine ⟨hl, fun i h1 h2 hi => ?_⟩
  have := h i h1 (by rw [getElem!_pos a i h1]; exact hi)
  rwa [getElem!_pos b i h2] at this

theorem sent_growth_t {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st'
    AbstractHSViewChangeVote.seqHonest ast'.nodes =
      AbstractHSViewChangeVote.seqHonest ast.nodes ∧
    Partition.sub_ (AbstractHSViewChangeVote.nodesSent ast.nodes)
      (AbstractHSViewChangeVote.nodesSent ast'.nodes) := by
  intro st' ast ast'
  have hlen : st'.nodes.length = st.nodes.length :=
    (NetworkSimplification.nextState_facts crypto _ _ st tr).2.2.1
  refine ⟨?_, ?_⟩
  · simp only [ast', ast, ProofBuilder.interpretStateExtra, seqHonest_interp_t]
    exact seqHonest_next_t crypto (addr := addr) codec st tr
  · apply sub_of_get_t
    · simp [ast, ast', AbstractHSViewChangeVote.nodesSent,
        ProofBuilder.interpretStateExtra, interpretNodes_length_t, hlen]
    intro i hi h
    have hi' : i < st.nodes.length := by
      simpa [ast, AbstractHSViewChangeVote.nodesSent,
        ProofBuilder.interpretStateExtra, interpretNodes_length_t] using hi
    simp only [ast, ProofBuilder.interpretStateExtra] at h
    rw [nodesSent_interp_t codec cparams st i hi', Bool.and_eq_true] at h
    obtain ⟨-, -, -, hsnd, -⟩ := nextNode_step_t crypto (addr := addr) codec st tr i hi' h.1
    obtain ⟨-, hs', -⟩ := nextNode_step_t crypto (addr := addr) codec st tr i hi' h.1
    simp only [ast', ProofBuilder.interpretStateExtra]
    rw [nodesSent_interp_t codec cparams st' i (by rw [hlen]; exact hi'),
        Bool.and_eq_true]
    exact ⟨hs', hsnd h.2⟩

theorem left_le_t (a b : Nat) : (if a ≤ b then b - a else 0) ≤ b := by
  split <;> omega

theorem receiveTarget_step_aux {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (atask : AbstractHSViewChangeVote.Task) (st : HSViewChangeNetwork.State)
    (tr : HSViewChangeNetwork.Transition Nonce) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st'
    let target := receiveTarget codec cparams atask st
    let dest := target.1
    let src := target.2.1
    let base := target.2.2
    let target' := receiveTarget codec cparams atask st'
    let dest' := target'.1
    let src' := target'.2.1
    let base' := target'.2.2
    base ≠ 0 → base' + 3 < base ∨ (dest' = dest ∧ src' = src ∧ base' = base ∧
       dest < st.nodes.length ∧
       st.nodes[dest]!.isSome ∧
       dest < st'.nodes.length ∧
       st'.nodes[dest]!.isSome ∧
       Partition.and_ (AbstractHSViewChangeVote.seqHonest ast'.nodes)
           (voterPartition st'.nodes.length st'.nodes[dest]!.get!.voters) =
         Partition.and_ (AbstractHSViewChangeVote.seqHonest ast.nodes)
           (voterPartition st.nodes.length st.nodes[dest]!.get!.voters)) := by
  intro st' ast ast' target dest src base target' dest' src' base' hb
  obtain ⟨hhs, hsub⟩ := sent_growth_t crypto (addr := addr) codec cparams st tr
  obtain ⟨c1, c2, c3⟩ := receiveTarget_cases_t codec cparams atask st
  obtain ⟨c1', c2', c3'⟩ := receiveTarget_cases_t codec cparams atask st'
  have hv : targetDestT codec cparams atask st < st.nodes.length ∧
      st.nodes[targetDestT codec cparams atask st]!.isSome := by
    by_contra hn; exact hb (c2 hn)
  obtain ⟨e1, e2⟩ := c3 hv
  have hlen : st'.nodes.length = st.nodes.length :=
    (NetworkSimplification.nextState_facts crypto _ _ st tr).2.2.1
  have hneg := (Partition.negate _ _ (sub_sent_honest_t ast.nodes)).2
  have hneg' := (Partition.negate _ _ (sub_sent_honest_t ast'.nodes)).2
  rw [hhs] at hneg'
  have hb4 : base ≥ 4 := by
    show target.2.2 ≥ 4
    rw [e2]; exact receiveBase_spec _ _ _
  have hhsX : AbstractHSViewChangeVote.seqHonest
      (ProofBuilder.interpretStateExtra codec cparams
      interpretExtra interpretNode st').nodes = AbstractHSViewChangeVote.seqHonest
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
          interpretNode st).nodes := hhs
  have hdest : dest = targetDestT codec cparams atask st := c1
  by_cases hss : AbstractHSViewChangeVote.nodesSent ast.nodes =
      AbstractHSViewChangeVote.nodesSent ast'.nodes
  · have hssX : AbstractHSViewChangeVote.nodesSent
        (ProofBuilder.interpretStateExtra codec cparams
        interpretExtra interpretNode st').nodes =
          AbstractHSViewChangeVote.nodesSent
        (ProofBuilder.interpretStateExtra codec cparams interpretExtra
            interpretNode st).nodes :=
      hss.symm
    have hTD : targetDestT codec cparams atask st' =
        targetDestT codec cparams atask st := by
      simp only [targetDestT, hhsX, hssX]
    obtain ⟨-, hv1', -, -, -⟩ := nextNode_step_t crypto (addr := addr) codec st tr _ hv.1 hv.2
    have hv' : targetDestT codec cparams atask st' < st'.nodes.length ∧
        st'.nodes[targetDestT codec cparams atask st']!.isSome := by
      rw [hTD, hlen]; exact ⟨hv.1, hv1'⟩
    obtain ⟨e1', e2'⟩ := c3' hv'
    have hgrow :=
        voterPartition_growth_aux (addr := addr) crypto codec cparams atask st tr _ hv.1 hv.2
    simp only at hgrow
    simp only [hTD, hhsX, hssX] at e1' e2'
    have hdest' : dest' = targetDestT codec cparams atask st := by
      show target'.1 = _; rw [c1', hTD]
    have hsrc : src = _ := e1
    have hsrc' : src' = _ := e1'
    have hbase : base = _ := e2
    have hbase' : base' = _ := e2'
    have hgrow' :
        Partition.sub_ (Partition.and_ (AbstractHSViewChangeVote.seqHonest
        (ProofBuilder.interpretStateExtra codec cparams interpretExtra
            interpretNode st).nodes)
        (voterPartition st.nodes.length
            st.nodes[targetDestT codec cparams atask st]!.get!.voters))
        (Partition.and_ (AbstractHSViewChangeVote.seqHonest
        (ProofBuilder.interpretStateExtra codec cparams interpretExtra
            interpretNode st).nodes)
        (voterPartition st'.nodes.length
            st'.nodes[targetDestT codec cparams atask st]!.get!.voters))
        := by
      have := hgrow; rw
        [show AbstractHSViewChangeVote.seqHonest (ProofBuilder.interpretStateExtra
        codec cparams interpretExtra interpretNode st').nodes =
                          _ from hhsX] at this; exact this
    rw [hsrc, hsrc', hbase, hbase', hdest', hdest]
    simp only [ast, ast', hhsX]
    have hHl : (AbstractHSViewChangeVote.seqHonest
        (ProofBuilder.interpretStateExtra codec cparams
        interpretExtra interpretNode st).nodes).length = st.nodes.length := by
      rw [← AbstractHSViewChangeVote.seqHonest_spec]; exact
          interpretNodes_length_t codec cparams st
    generalize AbstractHSViewChangeVote.seqHonest
      (ProofBuilder.interpretStateExtra codec cparams
      interpretExtra interpretNode st).nodes = H at hgrow' hHl ⊢
    have hV'l : (voterPartition st'.nodes.length
        st'.nodes[targetDestT codec cparams atask st]!.get!.voters).length =
          st.nodes.length := by
      simp [voterPartition, hlen]
    generalize voterPartition st'.nodes.length
      st'.nodes[targetDestT codec cparams atask st]!.get!.voters =
        V' at hgrow' hV'l ⊢
    by_cases heq : Partition.and_ H V' = Partition.and_ H
        (voterPartition st.nodes.length
            st.nodes[targetDestT codec cparams atask st]!.get!.voters)
    · right
      rw [heq]
      refine ⟨?_, ?_, ?_, hv.1, hv.2, by rw [hlen]; exact hv.1, hv1', ?_⟩ <;>
        first | rfl | trivial
    · left
      apply receiveBase_less _ _ _ _ _ (left_le_t _ _) (left_le_t _ _)
      right
      refine ⟨rfl, ?_⟩
      have hlt := Partition.less _ _ hgrow' (Ne.symm heq)
      have hle := Partition.less_eq _ _ (Partition.and_sub H V' (by omega)).1
      split_ifs <;> omega
  · left
    have hlt := Partition.less _ _ hsub hss
    by_cases hv' : targetDestT codec cparams atask st' < st'.nodes.length ∧
        st'.nodes[targetDestT codec cparams atask st']!.isSome
    · obtain ⟨-, e2'⟩ := c3' hv'
      have hbase : base = _ := e2
      have hbase' : base' = _ := e2'
      rw [hbase, hbase']
      simp only [hhsX]
      apply receiveBase_less _ _ _ _ _ (left_le_t _ _) (left_le_t _ _)
      left
      have A : Partition.count
          (AbstractHSViewChangeVote.nodesSent (ProofBuilder.interpretStateExtra
          codec cparams interpretExtra interpretNode st).nodes) +
          Partition.count (Partition.compl_ (AbstractHSViewChangeVote.nodesSent
          (ProofBuilder.interpretStateExtra codec cparams interpretExtra
              interpretNode st).nodes)
          (AbstractHSViewChangeVote.seqHonest
              (ProofBuilder.interpretStateExtra codec cparams
          interpretExtra interpretNode st).nodes)) =
            Partition.count (AbstractHSViewChangeVote.seqHonest
          (ProofBuilder.interpretStateExtra codec cparams interpretExtra
              interpretNode st).nodes)
          := hneg
      have B : Partition.count
          (AbstractHSViewChangeVote.nodesSent (ProofBuilder.interpretStateExtra
          codec cparams interpretExtra interpretNode st').nodes) +
          Partition.count (Partition.compl_ (AbstractHSViewChangeVote.nodesSent
          (ProofBuilder.interpretStateExtra codec cparams interpretExtra
              interpretNode st').nodes)
          (AbstractHSViewChangeVote.seqHonest
              (ProofBuilder.interpretStateExtra codec cparams
          interpretExtra interpretNode st).nodes)) =
            Partition.count (AbstractHSViewChangeVote.seqHonest
          (ProofBuilder.interpretStateExtra codec cparams interpretExtra
              interpretNode st).nodes)
          := hneg'
      have C : Partition.count
          (AbstractHSViewChangeVote.nodesSent (ProofBuilder.interpretStateExtra
          codec cparams interpretExtra interpretNode st).nodes) <
          Partition.count
            (AbstractHSViewChangeVote.nodesSent (ProofBuilder.interpretStateExtra
          codec cparams interpretExtra interpretNode st').nodes) := hlt
      omega
    · have hbase' : base' = 0 := c2' hv'
      omega

theorem measure_receive_t {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (adest : Nat)
    (hv : adest < st.nodes.length ∧ st.nodes[adest]!.isSome) :
    let node := st.nodes[adest]!.get!
    let target := receiveTarget codec cparams (.receiveF adest) st
    measureH crypto codec cparams (.receiveF adest) st =
      if target.2.2 = 0 then ((0, 0), EnumeratedNetwork.Task.tickF) else
        receiveMeasureAtH codec st
          (ProtocolDefinitions.duration node.params.duration0
          node.params.size node.params.view) target.2.2 target.1
            target.2.1 := by
  intro node target
  unfold measureH
  simp only [hv, and_self, ↓reduceIte]
  rfl

theorem receiveMeasureAt_ge_t
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (duration base dest src : Nat)
    (hs : src < st.nodes.length ∧ st.nodes[src]!.isSome) :
    base ≤ (receiveMeasureAtH codec st duration base dest src).1.1 := by
  unfold receiveMeasureAtH
  simp only [hs, and_self, ↓reduceIte]
  split_ifs <;> simp

theorem duration_eq_t {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (i j : Nat)
    (h : Invar crypto codec cparams st)
    (hi : i < st.nodes.length ∧ st.nodes[i]!.isSome)
    (hj : j < st.nodes.length ∧ st.nodes[j]!.isSome) :
    ProtocolDefinitions.duration st.nodes[i]!.get!.params.duration0
        st.nodes[i]!.get!.params.size st.nodes[i]!.get!.params.view =
      ProtocolDefinitions.duration st.nodes[j]!.get!.params.duration0
        st.nodes[j]!.get!.params.size st.nodes[j]!.get!.params.view := by
  obtain ⟨a1, a2, a3, -⟩ := h.1 i hi
  obtain ⟨b1, b2, b3, -⟩ := h.1 j hj
  rw [a1, a2, a3, b1, b2, b3]

theorem handle_sent_t (Nonce : Type)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (dir : Runtime.Directory)
    (n : HSViewChangeVoteImplementation.Node LazySignature)
    (rt : NodeRuntime.Input Buffer HSViewChangeVoteAPI.Context LazySignature)
    (hT : rt.sys.transmit = fun buf i msg sigs =>
      EnumeratedNetwork.transmit buf (EnumeratedNetwork.rankAddress dir i) msg sigs)
    (hS : rt.sys.sign = EnumeratedNetwork.sign)
    (hE : rt.env = ∅) :
    let r := HSViewChangeVoteImplementation.handleHelper codec n rt
    (r.1.send = n.send ∧ (n.vproof.isSome → r.1.sent = n.sent) ∧
      (n.vproof.isSome → r.2 = ∅)) ∨
    (r.1.vproof.isSome ∧ pendingVoteTransmissions Nonce codec dir n
        (rt.ctx.getPrepareCertificate ()) r.1.vproof.get! ⊆ r.2) := by
  intro r
  obtain ⟨sys, env, ctx, evt⟩ := rt
  simp only at hT hS hE
  subst hE
  simp only [r]
  unfold HSViewChangeVoteImplementation.handleHelper
  rcases evt with _ | etime | ⟨emsg, esigs⟩
  · left
    simp only
    split
    · split_ifs with hv <;> simp_all
    · simp
  · simp only [hT, hS, transmitAll_id]
    have hgp : ∀ v : Option (ValueCertificate × ViewValue),
        (if (ctx.getPrepareCertificate ()).isSome = true then some
                                                               (ctx.getPrepareCertificate ()).get!
          else v) = (if (ctx.getPrepareCertificate ()).isSome = true then ctx.getPrepareCertificate ()
          else v) := by
      intro v; rcases ctx.getPrepareCertificate () <;> simp
    simp only [hgp]
    by_cases hv : n.vproof.isSome = true
    · have hv' : n.vproof.isNone = false := by simpa using hv
      simp only [hv, hv', ↓reduceIte, Bool.false_eq_true, Bool.and_true]
      by_cases c1 : (!ctx.left () && n.send.isNone &&
          ProtocolDefinitions.expired
          n.params.duration0 n.params.size
          (ctx.failures ()) n.start
            (if etime > n.time then etime else n.time)) = true
      · simp only [c1, ↓reduceIte]
        right
        have hsn : n.send.isNone =
            true := by simp only [Bool.and_eq_true] at c1; exact c1.1.2
        simp [hv, pendingVoteTransmissions, EnumeratedNetwork.sign, Dafny.Set.ofFn,
            hsn, unwrapCert]
      · simp only [c1, ↓reduceIte, Bool.false_eq_true]
        by_cases c2 :
            (!ctx.left () && n.send.isSome &&
              ProtocolDefinitions.expired n.params.duration0
            n.params.size (ctx.failures ()) n.sent
              (if etime > n.time then etime else n.time)) = true
        · simp only [c2, ↓reduceIte]
          right
          have hsn : n.send.isNone = false := by
            simp only [Bool.and_eq_true] at c2; simpa using c2.1.2
          simp [hv, pendingVoteTransmissions, EnumeratedNetwork.sign, Dafny.Set.ofFn,
              hsn, unwrapCert]
        · simp only [c2, ↓reduceIte, Bool.false_eq_true]
          left; simp
    · have hv' : n.vproof.isSome = false := by simpa using hv
      simp only [hv', ↓reduceIte, Bool.false_eq_true]
      left; simp
  · simp only
    rcases codec.dec emsg with _ | ⟨pcert | ⟨src, raw, proof⟩ | proof⟩
    · left; simp
    · left; simp
    · simp only
      by_cases c1 : src ∈ n.votes
      · left; simp [c1]
      by_cases c2 : src ≥ n.params.size
      · left; simp [c1, c2]
      by_cases c3 : esigs.length ≠ 1
      · left; simp [c1, c2, c3]
      simp only [c1, c2, c3, ↓reduceIte]
      rcases codec.dec raw with _ | ⟨pcert | _ | _⟩
      · left; simp
      · simp only [hT, hS, transmitAll_id]
        have hgp : ∀ v : Option (ValueCertificate × ViewValue),
            (if (ctx.getPrepareCertificate ()).isSome = true then
              some (ctx.getPrepareCertificate ()).get! else v) =
            (if (ctx.getPrepareCertificate ()).isSome = true then ctx.getPrepareCertificate ()
              else v) := by
          intro v; rcases ctx.getPrepareCertificate () <;> simp
        simp only [hgp]
        generalize (sys.verify src raw esigs[0]! () &&
          (if n.vproof.isSome = true then RuntimeLibrary.futureTrue
            else ctx.checkViewProof proof) ()) = b1
        generalize (!(!pcert.isSome || ((if pcert.isSome = true then ctx.checkPrepareCertificate
          pcert.get! else RuntimeLibrary.futureNone) ()).isSome)) = b2
        cases b1
        · left; simp
        cases b2
        · simp only [↓reduceIte, Bool.false_eq_true]
          by_cases b3 : (Quorum.superminority n.params.size
              (n.voters ++
                [(src, ({ raw := raw, pcert := pcert, sig := esigs[0]! } :
                HSViewChangeVoteImplementation.Record))]).length &&
                  n.send.isNone) = true
          · simp only [b3, ↓reduceIte]
            right
            have hsn : n.send.isNone =
                true := by simp only [Bool.and_eq_true] at b3; exact b3.2
            rcases hv : n.vproof <;>
              simp [pendingVoteTransmissions, EnumeratedNetwork.sign, Dafny.Set.ofFn,
                  hsn, unwrapCert, hv, HSViewChangeVoteImplementation.enterBy, HSViewChangeVoteImplementation.relayEntry, transmitAll_id]
          · simp only [b3, ↓reduceIte, Bool.false_eq_true]
            left
            rcases hv : n.vproof <;> simp [hv, HSViewChangeVoteImplementation.enterBy, HSViewChangeVoteImplementation.relayEntry]
        · left
          rcases hv : n.vproof <;> simp [hv, HSViewChangeVoteImplementation.enterBy, HSViewChangeVoteImplementation.relayEntry]
      · left; simp

      · left; simp
    · left; simp only; split_ifs <;> simp_all [HSViewChangeVoteImplementation.enterBy]
def IsLocalAtT {Nonce : Type} (tr : HSViewChangeNetwork.Transition Nonce)
    (i : Nat) : Prop :=
  match tr with | .local_ dest _ _ => dest = i | _ => False

theorem nextNode_other_t {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State)
    (tr : HSViewChangeNetwork.Transition Nonce) (i : Nat)
    (h : ¬ (EnumeratedNetwork.TransitionOk st tr ∧ IsLocalAtT tr i)) :
    (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr).nodes[i]! =
      st.nodes[i]! := by
  by_cases hok : EnumeratedNetwork.TransitionOk st tr
  · rcases tr with g | ⟨dest, ctx, l⟩
    · unfold EnumeratedNetwork.nextState
      simp only [hok, not_true_eq_false, dite_false]
      split <;> rfl
    · have hd : dest ≠ i := fun hd => h ⟨hok, hd⟩
      rw [nextState_local_eq_t crypto (addr := addr) _ st dest ctx l hok]
      by_cases hi : i < st.nodes.length
      · simp only
        rw [getElem!_pos _ i (by simpa using hi), getElem!_pos _ i hi,
            List.getElem_set_ne hd]
      · simp only
        rw [getElem!_neg _ i (by simpa using hi), getElem!_neg _ i hi]
  · unfold EnumeratedNetwork.nextState
    simp only [hok, not_false_eq_true, dite_true]
    split <;> rfl

theorem sent_pending_vote_core {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (src : NodeID) (h1 : src < st.nodes.length)
    (h2 : st.nodes[src]!.isSome) (h6 :
      let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
      (match tr with
       | .local_ dest _ _ =>
         dest < st.nodes.length ∧ st.nodes[dest]!.isSome ∧
           st.nodes[dest]!.get!.vproof.isSome ∧
           st.nodes[src]!.get!.sent ≠ st'.nodes[src]!.get!.sent
       | _ => False) ∨
      st.nodes[src]!.get!.send ≠ st'.nodes[src]!.get!.send)
    (h7 : st.sched.stable) (hD : NodesAtDir crypto addr st) :
    let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    let vproof := st'.nodes[src]!.get!.vproof.get!
    match tr with
    | .local_ dest ctx (.timeout _) =>
      st.sched.pendingm ∪ EnumeratedNetwork.transmitMessages crypto
          addr (pendingVoteTransmissions Nonce codec (crypto.directory addr) st.nodes[src]!.get!
            (ctx.getPrepareCertificate ()) vproof)
          dest st.sched.time ⊆ st'.sched.pendingm
    | .local_ dest ctx (.message lcreated lsrc lmsg lpresigs) =>
      let sigs := EnumeratedNetwork.presigsMessages lpresigs
      let mevt : EnumeratedNetwork.MessageEvent :=
        { created := lcreated,
          dest := dest,
          src := lsrc,
          msg := lmsg,
          sigs := sigs }
      (st.sched.pendingm \ {mevt}) ∪
        EnumeratedNetwork.transmitMessages crypto
          addr (pendingVoteTransmissions Nonce codec (crypto.directory addr) st.nodes[src]!.get!
            (ctx.getPrepareCertificate ()) vproof)
          dest st.sched.time ⊆ st'.sched.pendingm
    | _ => True := by
  intro st' vproof
  by_cases hok : EnumeratedNetwork.TransitionOk st tr ∧ IsLocalAtT tr src
  swap
  · exfalso
    have hsame := nextNode_other_t (addr := addr) crypto codec st tr src hok
    rcases tr with g | ⟨dest, ctx, l⟩
    · simp [hsame] at h6
    · simp only [hsame] at h6
      simp at h6
  obtain ⟨hok, hd⟩ := hok
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact hd.elim
  simp only [IsLocalAtT] at hd
  subst hd
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h2
  have heq := nextState_local_eq_t (addr := addr) crypto
    (HSViewChangeVoteImplementation.program.handle codec) st dest ctx l hok
  have hget : st.nodes[dest]!.get hok.2.1 = n := by simp [hn]
  rw [hget] at heq
  conv at heq =>
    rhs
    simp only [HSViewChangeVoteImplementation.program,
      handle_procedures_at crypto (addr := addr) codec st hD dest n hn]
  have hH := handle_sent_t Nonce codec (crypto.directory addr) n
    { sys := idProcedures crypto addr (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
        (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
      env := ∅, ctx := ctx, evt :=
        EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) }
    rfl rfl rfl
  simp only [st', vproof] at h6 ⊢
  rw [heq] at h6
  simp only at h6
  rw [List.getElem!_set_self _ _ _ h1, Option.get!_some, hn, Option.get!_some]
      at h6
  rcases hH with ⟨hs, hsent, -⟩ | ⟨-, henv⟩
  · exfalso
    rcases h6 with ⟨-, -, hv, hne⟩ | hne
    · exact hne (hsent hv).symm
    · exact hne hs.symm
  · rcases l with _ | etime | ⟨created, lsrc, lmsg, lpresigs⟩
    · trivial
    · simp only
      rw [heq]
      simp only
      rw [List.getElem!_set_self _ _ _ h1, Option.get!_some, hn,
          Option.get!_some]
      have hst : (EnumeratedNetwork.schedHandle st.sched
          (EnumeratedNetwork.Transition.local_ (Nonce := Nonce) dest ctx
          (.timeout etime))).stable = true ∧ (EnumeratedNetwork.schedHandle st.sched
          (EnumeratedNetwork.Transition.local_ (Nonce := Nonce) dest ctx
              (.timeout etime))).pendingm =
          st.sched.pendingm ∧
            (EnumeratedNetwork.schedHandle st.sched (EnumeratedNetwork.Transition.local_
          (Nonce := Nonce) dest ctx (.timeout etime))).time =
            st.sched.time := by
        simp only [EnumeratedNetwork.schedHandle]; split_ifs <;> simp [h7]
      unfold EnumeratedNetwork.schedTransmit
      simp only [hst.1, ↓reduceIte, hst.2.1, hst.2.2]
      intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact Finset.mem_union_left _ hx
      · apply Finset.mem_union_right
        obtain ⟨t, ht, hrest⟩ := (EnumeratedNetwork.mem_transmitMessages _ _ _ _ _ _).1 hx
        exact (EnumeratedNetwork.mem_transmitMessages _ _ _ _ _ _).2 ⟨t, henv ht, hrest⟩
    · simp only
      rw [heq]
      simp only
      rw [List.getElem!_set_self _ _ _ h1, Option.get!_some, hn,
          Option.get!_some]
      unfold EnumeratedNetwork.schedTransmit
      simp only [EnumeratedNetwork.schedHandle, h7, ↓reduceIte]
      intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact Finset.mem_union_left _ hx
      · apply Finset.mem_union_right
        obtain ⟨t, ht, hrest⟩ := (EnumeratedNetwork.mem_transmitMessages _ _ _ _ _ _).1 hx
        exact (EnumeratedNetwork.mem_transmitMessages _ _ _ _ _ _).2 ⟨t, henv ht, hrest⟩

theorem first_pending_mem_t
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (HSViewChangeVoteImplementation.Node LazySignature)))
    (dest src : NodeID)
    (h : (firstPendingVoteBetween codec pendingm nodes dest src).isSome) :
    (firstPendingVoteBetween codec pendingm nodes dest src).get! ∈
      pendingVotesBetween codec pendingm dest src := by
  unfold firstPendingVoteBetween at h ⊢
  simp only at h ⊢
  split_ifs at h ⊢ with h1 h2 <;> simp_all

theorem receive_delivery_step_aux {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (dest : NodeID) (src : NodeID) (duration : Nat) (base : Nat)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st)
    (h3 : dest < st.nodes.length ∧ st.nodes[dest]!.isSome)
    (h4 : src < st.nodes.length ∧ st.nodes[src]!.isSome)
    (h5 : ¬ (voterPartition st.nodes.length st.nodes[dest]!.get!.voters)[src]!)
    (h6 : match tr with
      | .local_ tdest ctx _ =>
        tdest < st.nodes.length ∧ st.nodes[tdest]!.isSome →
            ValidContext st.nodes ctx
      | _ => True)
    (h7 : (firstPendingVoteBetween codec st.sched.pendingm st.nodes
        dest src).isSome)
    (h8 :
      let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
      let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
      let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'
      Partition.and_ (AbstractHSViewChangeVote.seqHonest ast'.nodes)
          (voterPartition st'.nodes.length st'.nodes[dest]!.get!.voters) =
        Partition.and_ (AbstractHSViewChangeVote.seqHonest ast.nodes)
          (voterPartition st.nodes.length st.nodes[dest]!.get!.voters)) :
    let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    let m := receiveMeasureAtH codec st duration base dest src
    let amu := m.1
    let ctask := m.2
    let m' := receiveMeasureAtH codec st' duration base dest src
    let amu' := m'.1
    let ctask' := m'.2
    ¬ SimpleNetwork.Fair ctask st tr ∧ amu = amu' ∧ ctask = ctask' := by
  intro st' m amu ctask m' amu' ctask'
  have hsome := h7
  set e := (firstPendingVoteBetween codec st.sched.pendingm st.nodes dest
      src).get! with he
  have hmem := first_pending_mem_t codec st.sched.pendingm st.nodes dest src h7
  rw [← he] at hmem
  have hmem' := hmem
  simp only [pendingVotesBetween, Finset.mem_filter] at hmem'
  obtain ⟨hep, hes, hed, hdec⟩ := hmem'
  have hni := h2.1 dest h3
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hk, -, -⟩ := hni
  have hnot : src ∉ st.nodes[dest]!.get!.votes := by
    intro hin
    apply h5
    simp only [voterPartition]
    rw [Dafny.Seq.getElem!_gen _ _ src h4.1]
    simp only [decide_eq_true_eq, hk, Dafny.Map.mem_keys]
    exact hin
  have hnd : ∀ ctx presigs, tr =
      .local_ dest ctx (.message e.created src e.msg presigs) →
      EnumeratedNetwork.presigsMessages presigs = e.sigs → False := by
    intro ctx presigs htr hps
    subst htr
    have hvc : ValidContext st.nodes ctx := h6 h3
    have hrec := receive_pending_vote_alternate crypto (addr := addr) codec cparams st
      (.local_ dest ctx (.message e.created src e.msg presigs)) e dest src
        h1 h2.1 h2.2.2.1
      hmem trivial trivial rfl rfl rfl rfl hps hvc h3.1 h3.2 h4.1 hnot h4.2 hD
    obtain ⟨-, hsv⟩ := hrec
    have hI' := reachable_invar crypto (addr := addr) codec cparams st
      (.local_ dest ctx (.message e.created src e.msg presigs)) h1 h2 hD
    obtain ⟨hl', hds', -, -, -⟩ := nextNode_step_t crypto (addr := addr) codec st
      (.local_ dest ctx (.message e.created src e.msg presigs)) dest h3.1 h3.2
    obtain ⟨-, hss', -, -, -⟩ := nextNode_step_t crypto (addr := addr) codec st
      (.local_ dest ctx (.message e.created src e.msg presigs)) src h4.1 h4.2
    have hni' := hI'.1 dest ⟨by rw [hl']; exact h3.1, hds'⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        hk', -, -⟩ := hni'
    have h8' := congrArg (fun p : Partition.T => p[src]!) h8
    have hHl : ∀ X : HSViewChangeNetwork.State, (AbstractHSViewChangeVote.seqHonest
        (ProofBuilder.interpretStateExtra codec cparams interpretExtra
            interpretNode X).nodes).length
        = X.nodes.length := fun X => by
      rw [← AbstractHSViewChangeVote.seqHonest_spec]; exact
          interpretNodes_length_t codec cparams X
    have hHg : ∀ X : HSViewChangeNetwork.State, src < X.nodes.length →
        (AbstractHSViewChangeVote.seqHonest
        (ProofBuilder.interpretStateExtra codec cparams interpretExtra
            interpretNode X).nodes)[src]!
        = X.nodes[src]!.isSome := fun X hX => by
      simp only [ProofBuilder.interpretStateExtra]
      rw [seqHonest_interp_t, seqHonest_get_t _ _ hX]
    rw [and_get_t _ _ src (by rw [hHl]; simp [voterPartition])
      (by rw [hHl, hl']; exact h4.1),
      and_get_t _ _ src (by rw [hHl]; simp [voterPartition])
        (by rw [hHl]; exact h4.1),
      hHg _ (by rw [hl']; exact h4.1), hHg _ h4.1, hss', h4.2] at h8'
    simp only [Bool.true_and] at h8'
    apply h5
    rw [← h8']
    simp only [voterPartition]
    rw [Dafny.Seq.getElem!_gen _ _ src (by rw [hl']; exact h4.1)]
    simp only [decide_eq_true_eq, hk', Dafny.Map.mem_keys]
    exact hsv
  have hin' : e ∈ st'.sched.pendingm := by
    apply schedHandle_pending_sub crypto (addr := addr) _ st tr
    rcases tr with g | ⟨tdest, ctx, l⟩
    · exact hep
    · rcases l with _ | etime | ⟨created, lsrc, lmsg, presigs⟩
      · exact hep
      · simp only [EnumeratedNetwork.schedHandle]; split_ifs <;> exact hep
      · simp only [EnumeratedNetwork.schedHandle, Finset.mem_sdiff, Finset.mem_singleton]
        refine ⟨hep, fun heq => ?_⟩
        rw [heq] at hed hes
        simp only at hed hes
        subst hed hes
        exact hnd ctx presigs (by rw [heq]) (by rw [heq])
  have hin'' : e ∈ pendingVotesBetween codec st'.sched.pendingm dest src := by
    simp only [pendingVotesBetween, Finset.mem_filter]
    exact ⟨hin', hes, hed, hdec⟩
  have hst := firstPendingVoteBetween_stable crypto (addr := addr) codec st tr dest src
      h2.2.2.1 h1 ⟨h7, hin''⟩
  have hm : m = ((base, 0), EnumeratedNetwork.Task.messageF e) := by
    simp only [m, receiveMeasureAtH, h7, ↓reduceIte, he]
  have hm' : m' = ((base, 0), EnumeratedNetwork.Task.messageF e) := by
    have h7' : (firstPendingVoteBetween codec st'.sched.pendingm st'.nodes dest
        src).isSome := by rw [← hst]; exact h7
    simp only [m', receiveMeasureAtH, h7', ↓reduceIte, he]
    rw [hst]
  refine
      ⟨?_, by simp only [amu, amu', hm, hm'], by
               simp only [ctask, ctask', hm, hm']⟩
  simp only [ctask, hm, SimpleNetwork.Fair]
  intro hf
  have := hf hep
  rcases tr with g | ⟨tdest, ctx, l⟩
  · exact this
  · rcases l with _ | etime | ⟨created, lsrc, lmsg, presigs⟩
    · exact this
    · exact this
    · obtain ⟨h1', h2', h3', h4', h5'⟩ := this
      subst h1' h2' h3' h4'
      rw [hed, hes] at *
      exact hnd ctx presigs (by rw [hed, hes]) h5'

theorem handle_interrupt_vt {Env LazySig : Type}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (n : HSViewChangeVoteImplementation.Node LazySig)
    (rt : NodeRuntime.Input Env HSViewChangeVoteAPI.Context LazySig)
    (he : rt.evt = .interrupt) (hv : n.vproof.isSome) :
    (HSViewChangeVoteImplementation.handleHelper codec n rt).1 = n := by
  have hv' : n.vproof.isNone = false := by simpa using hv
  simp only [HSViewChangeVoteImplementation.handleHelper, he]
  split <;> simp [hv']

theorem handle_time_vt {Env LazySig : Type}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (n : HSViewChangeVoteImplementation.Node LazySig)
    (rt : NodeRuntime.Input Env HSViewChangeVoteAPI.Context LazySig)
    (hv : n.vproof.isSome) :
    (HSViewChangeVoteImplementation.handleHelper codec n rt).1.time =
      match rt.evt with
      | .timeout t => if t > n.time then t else n.time
      | _ => n.time := by
  have hv' : n.vproof.isNone = false := by simpa using hv
  obtain ⟨sys, env, ctx, evt⟩ := rt
  rcases evt with _ | etime | ⟨emsg, esigs⟩
  · rw [handle_interrupt_vt codec n _ rfl hv]
  · simp only [HSViewChangeVoteImplementation.handleHelper, hv, hv', ↓reduceIte,
      apply_ite Prod.fst,
        apply_ite (@HSViewChangeVoteImplementation.Node.time LazySig), ite_self]
  · simp only [HSViewChangeVoteImplementation.handleHelper]
    rcases codec.dec emsg with _ | ⟨pcert | ⟨src, raw, proof⟩ | proof⟩
    · rfl
    · rfl
    · simp only
      by_cases c1 : src ∈ n.votes
      · simp [c1]
      by_cases c2 : src ≥ n.params.size
      · simp [c1, c2]
      by_cases c3 : esigs.length ≠ 1
      · simp [c1, c2, c3]
      simp only [c1, c2, c3, ↓reduceIte]
      rcases codec.dec raw with _ | ⟨pcert | _ | _⟩
      · rfl
      · simp only [apply_ite Prod.fst,
          apply_ite (@HSViewChangeVoteImplementation.Node.time LazySig),
          hv', hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ite_self, HSViewChangeVoteImplementation.enterBy]
      · rfl

      · rfl
    · simp [hv']
theorem local_stepNode_t {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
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
  rw [nextState_local_eq_t crypto (addr := addr) _ st dest ctx l hok]
  simp only
  rw [List.getElem!_set_self _ _ _ hd]
  have : st.nodes[dest]!.get hok.2.1 = n := by simp [hn]
  rw [this]
  simp only [HSViewChangeVoteImplementation.program,
    handle_procedures_at crypto (addr := addr) codec st hD dest n hn]

theorem sent_same_or_pending_t {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (dest src : Nat) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st) (h3 : st.sched.stable)
    (h4 : dest < st.nodes.length)
    (h5 : src < st.nodes.length ∧ st.nodes[src]!.isSome)
    (h6 : st.nodes[src]!.get!.vproof.isSome) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    st'.nodes[src]!.get!.sent = st.nodes[src]!.get!.sent ∨
    (firstPendingVoteBetween codec st'.sched.pendingm st'.nodes dest
        src).isSome := by
  intro st'
  by_cases hs : st'.nodes[src]!.get!.sent = st.nodes[src]!.get!.sent
  · exact Or.inl hs
  right
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h5.2
  have hni := h2.1 src h5
  obtain ⟨i1, i2, i3, i4, -⟩ := hni
  simp only [hn, Option.get!_some] at i3 i4 h6 hs
  have hv : n.vproof.isSome := h6
  by_cases hok : EnumeratedNetwork.TransitionOk st tr ∧ IsLocalAtT tr src
  swap
  · exfalso; apply hs
    simp only [st', nextNode_other_t crypto (addr := addr) codec st tr src hok, hn,
        Option.get!_some]
  obtain ⟨hok, hd⟩ := hok
  rcases tr with g | ⟨tdest, ctx, l⟩
  · exact hd.elim
  simp only [IsLocalAtT] at hd
  subst hd
  have hI' :=
      reachable_invar crypto (addr := addr) codec cparams st (.local_ tdest ctx l) h1 h2 hD
  obtain ⟨hl', hs', -, -, -⟩ :=
      nextNode_step_t crypto (addr := addr) codec st (.local_ tdest ctx l) tdest h5.1 h5.2
  have hfin : ∀ ev, ev ∈ st'.sched.pendingm → ev.src = tdest → ev.dest = dest →
      (codec.dec ev.msg).isSome →
      (match codec.dec ev.msg with | some (.vote _ _ _) => True | _ => False) →
      (firstPendingVoteBetween codec st'.sched.pendingm st'.nodes dest
          tdest).isSome := by
    intro ev hev hes hed hd1 hd2
    have hc :
        (pendingVotesBetween codec st'.sched.pendingm dest tdest).card > 0 :=
      Finset.card_pos.2 ⟨ev, by simp
                                 only [pendingVotesBetween, Finset.mem_filter];
                                 exact
        ⟨hev, hes, hed, hd1, hd2⟩⟩
    exact (firstPendingVoteBetween_nonempty crypto codec cparams st'
      tdest dest h1 hI' hc (by simp only [st']; rw [hl']; exact h5.1) hs').2.2
  have hSent :=
    sent_pending_vote_core crypto (addr := addr) codec st (.local_ tdest ctx l) tdest h5.1 h5.2
    (Or.inl ⟨h5.1,
        h5.2, by rw [hn]; exact hv, by rw [hn]; exact fun h => hs h.symm⟩) h3 hD
  have hcs : dest < crypto.members.size := by
    obtain ⟨hdir, -⟩ := hD _ n (honestNode_iff_getElem!.2 hn)
    rw [show crypto.members.size = n.params.dir.dir.size by rw [hdir]; rfl,
      ← Runtime.Directory.Indexed.size_eq]
    show dest < n.params.size
    rw [i3]; exact h4
  have hpvt : ∀ g vp, (EnumeratedNetwork.Transmission.mk
      (EnumeratedNetwork.rankAddress (crypto.directory addr) dest)
      (codec.enc (HSViewChangeVoteImplementation.Message.vote n.params.id
        (codec.enc (HSViewChangeVoteImplementation.Message.rawVote
          (if n.send.isNone then unwrapCert (if g.isSome then g else
            (if vp.2.2.isSome then some (vp.2.2.get!, vp.2.1) else none))
          else unwrapCert n.send.get!)))
        vp.1))
      [codec.enc (HSViewChangeVoteImplementation.Message.rawVote
          (if n.send.isNone then unwrapCert (if g.isSome then g else
            (if vp.2.2.isSome then some (vp.2.2.get!, vp.2.1) else none))
          else unwrapCert n.send.get!))]) ∈
      pendingVoteTransmissions Nonce codec (crypto.directory addr) n g vp := by
    intro g vp
    simp only [pendingVoteTransmissions, Finset.mem_image, Finset.mem_range]
    exact ⟨dest, by rw [i3]; exact h4, rfl⟩
  rcases l with _ | etime | ⟨created, lsrc, lmsg, presigs⟩
  · exfalso; apply hs
    simp only [st']
    rw [local_stepNode_t crypto (addr := addr) codec st tdest ctx _ n h5.1 hn hok hD,
      Option.get!_some, handle_interrupt_vt codec n _ rfl hv]
  · simp only at hSent
    rw [hn, Option.get!_some] at hSent
    have hx := hpvt (ctx.getPrepareCertificate ()) (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st
      (EnumeratedNetwork.Transition.local_ tdest ctx (EnumeratedNetwork.LocalTransition.timeout
          etime))).nodes[tdest]!.get!.vproof.get!
    have hev : _ ∈ EnumeratedNetwork.transmitMessages crypto _ _ tdest st.sched.time :=
        (EnumeratedNetwork.mem_transmitMessages _ _ _ _ _ _).2
          ⟨_, hx, dest, EnumeratedNetwork.resolve_rankAddress _ hcs, rfl⟩
    have hev' := Finset.mem_union_right st.sched.pendingm hev
    replace hev' := hSent hev'
    refine hfin _ hev' rfl rfl ?_ ?_
    · simp [dec_enc h1]
    · simp [dec_enc h1]
  · simp only at hSent
    rw [hn, Option.get!_some] at hSent
    have hx := hpvt (ctx.getPrepareCertificate ()) (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st
      (EnumeratedNetwork.Transition.local_ tdest ctx
        (EnumeratedNetwork.LocalTransition.message created lsrc lmsg
        presigs))).nodes[tdest]!.get!.vproof.get!
    have hev : _ ∈ EnumeratedNetwork.transmitMessages crypto _ _ tdest st.sched.time :=
        (EnumeratedNetwork.mem_transmitMessages _ _ _ _ _ _).2
          ⟨_, hx, dest, EnumeratedNetwork.resolve_rankAddress _ hcs, rfl⟩
    have hev' := Finset.mem_union_right
      (st.sched.pendingm \ {(EnumeratedNetwork.MessageEvent.mk created tdest
      lsrc lmsg (EnumeratedNetwork.presigsMessages presigs))}) hev
    replace hev' := hSent hev'
    refine hfin _ hev' rfl rfl ?_ ?_
    · simp [dec_enc h1]
    · simp [dec_enc h1]

theorem node_time_step_t {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State)
    (tr : HSViewChangeNetwork.Transition Nonce) (i : Nat)
    (n : HSViewChangeVoteImplementation.Node LazySignature)
    (hi : i < st.nodes.length) (hn : st.nodes[i]! = some n)
    (hv : n.vproof.isSome) (hD : NodesAtDir crypto addr st) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    (∀ ctx t, tr = .local_ i ctx (.timeout t) → t ≤ st.sched.time →
      st'.nodes[i]!.get!.time = if t > n.time then t else n.time) ∧
    ((¬ ∃ ctx t, tr = .local_ i ctx (.timeout t) ∧ t ≤ st.sched.time) →
      st'.nodes[i]!.get!.time = n.time) := by
  intro st'
  refine ⟨fun ctx t htr ht => ?_, fun hno => ?_⟩
  · subst htr
    have hok : EnumeratedNetwork.TransitionOk st
        (.local_ i ctx (.timeout t) : HSViewChangeNetwork.Transition Nonce) :=
      ⟨hi, by simp [hn], ht⟩
    simp only [st']
    rw [local_stepNode_t crypto (addr := addr) codec st i ctx _ n hi hn hok hD,
      Option.get!_some, handle_time_vt codec n _ hv]
    rfl
  · by_cases hok : EnumeratedNetwork.TransitionOk st tr ∧ IsLocalAtT tr i
    · obtain ⟨hok, hd⟩ := hok
      rcases tr with g | ⟨dest, ctx, l⟩
      · exact hd.elim
      simp only [IsLocalAtT] at hd
      subst hd
      simp only [st']
      rw [local_stepNode_t crypto (addr := addr) codec st dest ctx _ n hi hn hok hD,
        Option.get!_some, handle_time_vt codec n _ hv]
      rcases l with _ | t | _
      · rfl
      · exact absurd ⟨ctx, t, rfl, hok.2.2⟩ hno
      · rfl
    · simp only [st', nextNode_other_t crypto (addr := addr) codec st tr i hok, hn,
          Option.get!_some]

theorem donet_step_t {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State)
    (tr : HSViewChangeNetwork.Transition Nonce) (i : Nat) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    (i ∈ st.sched.donet → i ∈ st'.sched.donet) ∧
    (∀ ctx t, tr = .local_ i ctx (.timeout t) → t ≤ st.sched.time →
        i ∈ st'.sched.donet) ∧
    ((¬ ∃ ctx t, tr = .local_ i ctx (.timeout t) ∧ t ≤ st.sched.time) →
      (i ∈ st'.sched.donet ↔ i ∈ st.sched.donet)) := by
  intro st'
  have hd : st'.sched.donet = (EnumeratedNetwork.schedHandle st.sched tr).donet :=
    NetworkSimplification.next_donet crypto _ _ st tr
  refine ⟨fun h =>
    ((NetworkSimplification.nextState_facts crypto _ _ st tr).2.2.2.1 i h).1,
    fun ctx t htr ht => ?_, fun hno => ?_⟩
  · rw [hd, htr]
    simp only [EnumeratedNetwork.schedHandle, ht, ↓reduceIte]
    split_ifs with hc
    · simp
    · simp only [not_or, not_not] at hc; exact hc.1
  · rw [hd]
    rcases tr with g | ⟨dest, ctx, l⟩
    · rfl
    · rcases l with _ | t | _
      · rfl
      · simp only [EnumeratedNetwork.schedHandle]
        split_ifs with h1 h2
        · rw [Dafny.Map.mem_insert]
          by_cases hdi : i = dest
          · subst hdi; exact absurd ⟨ctx, t, rfl, h1⟩ hno
          · simp [hdi]
        · rfl
        · rfl
      · rfl

theorem time_step_t {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    (¬ (tr = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length) →
      st'.sched.time = st.sched.time) ∧
    (tr = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length →
      st'.sched.time = st.sched.time + 1) := by
  intro st'
  refine ⟨(NetworkSimplification.nextState_facts crypto _ _ st tr).1, ?_⟩
  rintro ⟨rfl, hok⟩
  have h : EnumeratedNetwork.TransitionOk st
      (EnumeratedNetwork.Transition.global (Context := HSViewChangeVoteAPI.Context)
      (Nonce := Nonce) .tick) := fun _ => hok
  simp only [st']
  unfold EnumeratedNetwork.nextState
  simp only [h, not_true_eq_false, dite_false]

theorem measureAt_none_t
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (duration base dest src : Nat)
    (h1 : (firstPendingVoteBetween codec st.sched.pendingm st.nodes
        dest src).isNone) (h2 : src < st.nodes.length ∧ st.nodes[src]!.isSome) :
    receiveMeasureAtH codec st duration base dest src =
      if st.sched.time ≤ st.nodes[src]!.get!.sent + duration then
        ((base + 3, st.nodes[src]!.get!.sent + duration - st.sched.time),
            EnumeratedNetwork.Task.tickF)
      else if src ∉ st.sched.donet then
            ((base + 2, 0), EnumeratedNetwork.Task.timeoutF src)
      else if st.nodes[src]!.get!.time < st.sched.time then
        ((base + 1, if st.nodes[src]!.get!.time ≤ st.nodes[src]!.get!.sent +
          duration + 1 then
          st.nodes[src]!.get!.sent + duration +
              1 - st.nodes[src]!.get!.time else 0),
        EnumeratedNetwork.Task.timeoutF src)
      else
        ((base + 2, st.nodes[src]!.get!.time + 1 - st.sched.time),
          EnumeratedNetwork.Task.tickF) := by
  have h1' : (firstPendingVoteBetween codec st.sched.pendingm st.nodes dest
      src).isSome = false := by simpa using h1
  simp only [receiveMeasureAtH, h1', Bool.false_eq_true,
      ↓reduceIte, h2, and_self]

theorem handle_timeout_fires_t {Env LazySig : Type}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (n : HSViewChangeVoteImplementation.Node LazySig)
    (sys : NodeRuntime.Procedures Env LazySig) (env : Env)
    (ctx : HSViewChangeVoteAPI.Context)
    (etime : Nat) (hv : n.vproof.isSome)
    (hleft : ctx.left () = false)
    (hexp : (if n.send.isNone then n.start else n.sent) +
        ProtocolDefinitions.duration n.params.duration0 n.params.size
          (ctx.failures ()) < (if etime > n.time then etime else n.time)) :
    (HSViewChangeVoteImplementation.handleHelper codec n
      ⟨sys, env, ctx, .timeout etime⟩).1.sent =
      if etime > n.time then etime else n.time := by
  have hv' : n.vproof.isNone = false := by simpa using hv
  generalize ht : (if etime > n.time then etime else n.time) = time at hexp ⊢
  rcases hs : n.send with _ | s
  · rw [hs] at hexp
    simp only [Option.isNone_none, ↓reduceIte] at hexp
    have hx : ProtocolDefinitions.expired n.params.duration0 n.params.size
        (ctx.failures ()) n.start time = true := by
      simp [ProtocolDefinitions.expired, hexp]
    simp only [HSViewChangeVoteImplementation.handleHelper, hv, hv', ht,
      hleft, hs, ↓reduceIte, Bool.false_eq_true, Bool.not_false,
      Option.isNone_none, Bool.and_true,
      hx]
  · rw [hs] at hexp
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hexp
    have hx : ProtocolDefinitions.expired n.params.duration0 n.params.size
        (ctx.failures ()) n.sent time = true := by
      simp [ProtocolDefinitions.expired, hexp]
    simp only [HSViewChangeVoteImplementation.handleHelper, hv, hv', ht,
      hleft, hs, ↓reduceIte, Bool.false_eq_true, Bool.not_false,
      Option.isNone_some, Option.isSome_some, Bool.true_and, Bool.and_true,
      Bool.false_and, hx]

theorem receive_measure_step_aux {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (dest : NodeID) (src : NodeID) (duration : Nat) (base : Nat)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st) (h3 : st.sched.stable)
    (h4 : dest < st.nodes.length ∧ st.nodes[dest]!.isSome)
    (h5 : src < st.nodes.length ∧ st.nodes[src]!.isSome)
    (h6 : st.nodes[src]!.get!.vproof.isSome) (h7 :
      let snode := st.nodes[src]!.get!
      duration = ProtocolDefinitions.duration snode.params.duration0
        snode.params.size snode.params.view)
    (h8 : (firstPendingVoteBetween codec st.sched.pendingm st.nodes
        dest src).isNone)
    (hlive : ∀ ctx t, tr = .local_ src ctx (.timeout t) →
      ctx.left () = false ∧
      ctx.failures () ≤ st.nodes[src]!.get!.params.view) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    let m := receiveMeasureAtH codec st duration base dest src
    let amu := m.1
    let ctask := m.2
    let m' := receiveMeasureAtH codec st' duration base dest src
    let amu' := m'.1
    let ctask' := m'.2
    (amu'.1 < amu.1 ∨ (amu'.1 = amu.1 ∧ amu'.2 < amu.2)) ∨
    (¬ SimpleNetwork.Fair ctask st tr ∧ amu = amu' ∧ ctask = ctask') := by
  intro st' m amu ctask m' amu' ctask'
  obtain ⟨hsl, hss⟩ := h5
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hss
  have hni := h2.1 src ⟨hsl, hss⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, i13, i14, -, -, -, -, i19,
      -⟩ := hni
  simp only [hn, Option.get!_some] at i13 i14 i19 h6 h7 hlive
  have hv : n.vproof.isSome := h6
  obtain ⟨hl', hss', -, -, -⟩ := nextNode_step_t crypto (addr := addr) codec st tr src hsl hss
  have hm : m = _ :=
      measureAt_none_t codec st duration base dest src h8 ⟨hsl, hss⟩
  simp only [hn, Option.get!_some] at hm
  by_cases hp' : (firstPendingVoteBetween codec st'.sched.pendingm st'.nodes
      dest src).isSome
  · left; left
    have : m'.1.1 = base := by
      simp only [m', receiveMeasureAtH, hp', ↓reduceIte]
    show m'.1.1 < m.1.1
    rw [this, hm]; split_ifs <;> simp
  have hp'n : (firstPendingVoteBetween codec st'.sched.pendingm st'.nodes dest
      src).isNone := by simpa using hp'
  have hsent : st'.nodes[src]!.get!.sent = n.sent := by
    rcases sent_same_or_pending_t crypto (addr := addr) codec cparams st tr dest src h1 h2 hD
        h3
      h4.1 ⟨hsl, hss⟩ (by rw [hn]; exact h6) with h | h
    · rw [h, hn, Option.get!_some]
    · exact absurd h hp'
  have hfire : ∀ ctx t, tr = .local_ src ctx (.timeout t) →
      t ≤ st.sched.time → t > n.time → t > n.sent + duration → False := by
    intro ctx t htr ht htn htd
    obtain ⟨hlf, hlv⟩ := hlive ctx t htr
    subst htr
    have hok : EnumeratedNetwork.TransitionOk st
        (.local_ src ctx (.timeout t) : HSViewChangeNetwork.Transition Nonce) :=
      ⟨hsl, by simp [hn], ht⟩
    have hs2 := hsent
    simp only [st'] at hs2
    rw [local_stepNode_t crypto codec st src ctx _ n hsl hn hok hD,
      Option.get!_some] at hs2
    simp only [EnumeratedNetwork.transitionEvent] at hs2
    rw [handle_timeout_fires_t codec n _ _ ctx t hv hlf ?_] at hs2
    · simp only [htn, ↓reduceIte] at hs2
      unfold Time at *
      omega
    · have hdm := duration_mono_t n.params.duration0 n.params.size _ _ hlv
      have hse : (if n.send.isNone then n.start else n.sent) = n.sent := by
        split
        · next hsn => exact (i19 hsn).symm
        · rfl
      simp only [hse, htn, ↓reduceIte]
      rw [h7] at htd
      unfold Time at *
      omega
  have hm' : m' = _ := measureAt_none_t codec st' duration base dest src hp'n
    ⟨by rw [hl']; exact hsl, hss'⟩
  rw [hsent] at hm'
  obtain ⟨ht1, ht2⟩ := time_step_t crypto (addr := addr) codec st tr
  obtain ⟨hd1, hd2, hd3⟩ := donet_step_t crypto (addr := addr) codec st tr src
  obtain ⟨hn1, hn2⟩ := node_time_step_t crypto (addr := addr) codec st tr src n hsl hn hv hD
  have htge : st'.sched.time ≥ st.sched.time := by
    by_cases hf : tr = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length
    · rw [ht2 hf]; exact Nat.le_succ _
    · rw [ht1 hf]
  have hamu : amu = m.1 := rfl
  have hamu' : amu' = m'.1 := rfl
  have hct : ctask = m.2 := rfl
  have hct' : ctask' = m'.2 := rfl
  rw [hamu, hamu', hct, hct']
  clear hamu hamu' hct hct'
  have hst' :
    EnumeratedNetwork.nextState crypto addr (HSViewChangeVoteImplementation.program.handle codec)
    st tr = st' := rfl
  simp only [hst'] at ht1 ht2 hd1 hd2 hd3 hn1 hn2 htge
  clear_value amu amu' ctask ctask' m m' st'
  unfold Time at *
  have hloc : ∀ ctx t, tr = .local_ src ctx (.timeout t) →
      st'.sched.time = st.sched.time := by
    intro ctx t htr
    apply ht1
    rintro ⟨h, -⟩
    rw [htr] at h
    cases h
  by_cases hA : st.sched.time ≤ n.sent + duration
  · simp only [hA, ↓reduceIte] at hm
    by_cases hf : tr = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length
    · left
      rw [hm, hm', ht2 hf]
      split_ifs <;> (simp; try omega)
    · right
      rw [hm, hm', ht1 hf]
      simp only [hA, ↓reduceIte, and_self, and_true]
      intro hfair
      apply hf
      simp only [SimpleNetwork.Fair] at hfair
      obtain ⟨hfa, hfb⟩ := hfair
      rcases tr with g | _
      · rcases g <;> first | exact False.elim hfa | exact ⟨rfl, hfb⟩
      · exact hfa.elim
  · simp only [hA, ↓reduceIte] at hm
    have hA' : ¬ st'.sched.time ≤ n.sent + duration :=
        fun h => hA (le_trans htge h)
    by_cases hB : src ∉ st.sched.donet
    · simp only [hB, not_false_eq_true, ↓reduceIte] at hm
      have hnt0 : n.time = 0 := i13 hB
      by_cases hin' : src ∈ st'.sched.donet
      ·
        left
        have hx : ∃ ctx t, tr = .local_ src ctx (.timeout t) ∧
            t ≤ st.sched.time := by
          by_contra hx
          exact hB ((hd3 hx).1 hin')
        obtain ⟨ctx, t, htr, ht⟩ := hx
        have htd : t ≤ n.sent + duration := by
          by_contra hc
          unfold Time at *
          exact hfire ctx t htr ht (by omega) (by omega)
        have hT := hloc ctx t htr
        rw [hm, hm']
        rw [hn1 ctx t htr ht, hnt0]
        simp only [hA', hin', not_true_eq_false, ↓reduceIte]
        unfold Time at *
        split_ifs <;> simp_all <;> omega
      · right
        rw [hm, hm']
        simp only [hA', hin', not_false_eq_true, ↓reduceIte,
            and_self, and_true]
        intro hfair
        simp only [SimpleNetwork.Fair] at hfair
        have := hfair ⟨hsl, fun h => absurd h hB⟩
        rcases tr with g | ⟨tdest, ctx, l⟩
        · exact this
        · rcases l with _ | t | _
          · exact this
          · obtain ⟨hd, ht, -⟩ := this
            subst hd
            exact hin' (hd2 ctx t rfl ht)
          · exact this
    · simp only [hB, ↓reduceIte] at hm
      simp only [not_not] at hB
      have hnt : n.time = st.sched.donet.get! src := i14 ⟨hv, hB⟩
      have hin' := hd1 hB
      by_cases hC : n.time < st.sched.time
      · simp only [hC, ↓reduceIte] at hm
        rw [hm, hm']
        simp only [hA', hin', not_true_eq_false, ↓reduceIte]
        by_cases hf : ∃ ctx t, tr = .local_ src ctx (.timeout t) ∧
            t ≤ st.sched.time ∧ t > st.sched.donet.get! src
        · obtain ⟨ctx, t, htr, ht, htd⟩ := hf
          unfold Time at *
          have htd' : t ≤ n.sent + duration := by
            by_contra hc
            unfold Time at *
            exact hfire ctx t htr ht (by omega) (by omega)
          have hT := hloc ctx t htr
          rw [hn1 ctx t htr ht, hT]
          left
          have htn : t > n.time := by omega
          simp only [htn, ↓reduceIte]
          have hlt : t < st.sched.time := by omega
          simp only [hlt, ↓reduceIte]
          right
          refine ⟨trivial, ?_⟩
          split_ifs <;> omega
        · have hnt' : st'.nodes[src]!.get!.time = n.time := by
            by_cases hx : ∃ ctx t, tr = .local_ src ctx (.timeout t) ∧
                t ≤ st.sched.time
            · obtain ⟨ctx, t, htr, ht⟩ := hx
              rw [hn1 ctx t htr ht]
              have : ¬ t > n.time :=
                  fun h => hf ⟨ctx, t, htr, ht, by rw [← hnt]; exact h⟩
              simp [this]
            · exact hn2 hx
          rw [hnt']
          unfold Time at *
          have hC' : n.time < st'.sched.time := lt_of_lt_of_le hC htge
          simp only [hC', ↓reduceIte]
          right
          refine ⟨?_, by simp, by simp⟩
          intro hfair
          simp only [SimpleNetwork.Fair] at hfair
          have := hfair ⟨hsl, fun _ => by rw [← hnt]; exact hC⟩
          rcases tr with g | ⟨tdest, ctx, l⟩
          · exact this
          · rcases l with _ | t | _
            · exact this
            · obtain ⟨hd, ht, htd⟩ := this
              subst hd
              exact hf ⟨ctx, t, rfl, ht, htd hB⟩
            · exact this
      ·
        simp only [hC, ↓reduceIte] at hm
        have hnt' : ¬ (∃ ctx t, tr = .local_ src ctx (.timeout t) ∧
            t ≤ st.sched.time) → st'.nodes[src]!.get!.time = n.time := hn2
        by_cases hf : tr = .global .tick ∧
            EnumeratedNetwork.TickOk st.sched st.nodes.length
        · left
          have h0 : st'.nodes[src]!.get!.time = n.time := by
            apply hnt'
            rintro ⟨ctx, t, htr, -⟩
            rw [hf.1] at htr
            cases htr
          rw [hm, hm', ht2 hf, h0]
          simp only [hin', not_true_eq_false, ↓reduceIte]
          unfold Time at *
          split_ifs <;> simp <;> omega
        · right
          have h0 : st'.nodes[src]!.get!.time = n.time := by
            by_cases hx : ∃ ctx t, tr = .local_ src ctx (.timeout t) ∧
                t ≤ st.sched.time
            · obtain ⟨ctx, t, htr, ht⟩ := hx
              rw [hn1 ctx t htr ht]
              unfold Time at *
              have : ¬ t > n.time := by omega
              simp [this]
            · exact hnt' hx
          rw [hm, hm', ht1 hf, h0]
          simp only [hA, hin', hC, not_true_eq_false, ↓reduceIte, and_self,
            and_true]
          intro hfair
          apply hf
          simp only [SimpleNetwork.Fair] at hfair
          obtain ⟨hfa, hfb⟩ := hfair
          rcases tr with g | _
          · rcases g <;> first | exact False.elim hfa | exact ⟨rfl, hfb⟩
          · exact hfa.elim

theorem rma_bounds_t (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (s : HSViewChangeNetwork.State) (D base dest src : Nat)
    (h : src < s.nodes.length ∧ s.nodes[src]!.isSome) :
    base ≤ (receiveMeasureAtH codec s D base dest src).1.1 ∧
    (receiveMeasureAtH codec s D base dest src).1.1 ≤ base + 3 := by
  unfold receiveMeasureAtH
  dsimp only
  split_ifs <;> simp

private theorem ite_send_t {c : Prop} [Decidable c]
    (a b : AbstractHSViewChangeVote.Node) :
    (if c then a else b).send = if c then a.send else b.send := by split <;> rfl

private theorem ite_keep_t {A B C : Prop} [Decidable A] [Decidable B]
    [Decidable C] {α : Type} (x s : α) (h : A → ¬ C) :
      (if A then (if B then (if C then x else s) else s) else s) = s := by
  by_cases hA : A
  · simp only [hA, ↓reduceIte, h hA]; split <;> rfl
  · simp only [hA, ↓reduceIte]

theorem nextNodeLocal_send_keep_t {Private Message Nonce : Type}
    (vv : AbstractHSViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHSViewChangeVote.StateProxy Private)
    (tr : AbstractHSViewChangeVote.Transition Private Nonce)
    (h1 : ¬ AbstractHSViewChangeVote.NodeFirstSendOk sp tr)
    (h2 :
        ¬ (let vote := match tr.base, EnumeratedNetwork.transitionEvent
            crypto tr.base with
        | .local_ _ _ (.message _ _ lmsg _), .message _ sigs =>
              vv.vote lmsg sigs
        | _, _ => none
      vote.isSome ∧ vote.get!.src < sp.size ∧
        AbstractHSViewChangeVote.NodeEarlySendOk vv vote.get! sp tr)) :
    (AbstractHSViewChangeVote.nextNodeLocal vv crypto codec sp tr).send =
        sp.node.send := by
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨dest, ctx, l⟩
  · simp [AbstractHSViewChangeVote.nextNodeLocal,
      AbstractHSViewChangeVote.InterruptWakeOk, AbstractHSViewChangeVote.TimeoutOk]
  rcases l with _ | t | ⟨created, lsrc, lmsg, presigs⟩
  · simp only [AbstractHSViewChangeVote.nextNodeLocal]
    split_ifs <;> (try split) <;> simp_all [AbstractHSViewChangeVote.TimeoutOk]
  · simp only [AbstractHSViewChangeVote.nextNodeLocal,
        AbstractHSViewChangeVote.InterruptWakeOk]
    split_ifs <;> simp_all
  · simp only [AbstractHSViewChangeVote.nextNodeLocal,
      AbstractHSViewChangeVote.InterruptWakeOk,
      AbstractHSViewChangeVote.TimeoutOk, EnumeratedNetwork.transitionEvent] at h2 ⊢
    simp only [false_and, ↓reduceIte, ite_send_t, ite_self]
    exact ite_keep_t _ _ (fun hA hC => h2 ⟨hA.1, hA.2.1, hC⟩)
theorem first_none_of_send_none_t
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (pm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (HSViewChangeVoteImplementation.Node LazySignature)))
    (dest src : Nat) (h : nodes[src]!.get!.send.isNone) :
    (firstPendingVoteBetween codec pm nodes dest src).isNone := by
  unfold firstPendingVoteBetween
  dsimp only
  by_cases hc : src < nodes.length ∧ nodes[src]!.isSome = true ∧
      nodes[src]!.get!.send.isSome = true ∧
        nodes[src]!.get!.vproof.isSome = true ∧
      (pendingVotesBetween codec pm dest src).card > 0
  · exact absurd hc.2.2.1 (by simpa using h)
  · simp only [hc, ↓reduceIte, Option.isNone_none]

theorem send_measure_started_t {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (s : HSViewChangeNetwork.State) (tdest : Nat)
    (m : HSViewChangeVoteImplementation.Node LazySignature)
    (hd : tdest < s.nodes.length) (hm : s.nodes[tdest]! = some m)
    (hv : m.vproof.isSome) (hsn : m.send.isNone) :
    let D := ProtocolDefinitions.duration m.params.duration0
      m.params.size m.params.view
    let r := receiveMeasureAtH codec s D 0 tdest tdest
    measureH crypto codec cparams (.sendF tdest) s = ((r.1.1 - 1, r.1.2), r.2) ∧
      1 ≤ r.1.1 ∧ r.1.1 ≤ 3 := by
  intro D r
  have hvn : m.vproof.isNone = false := by simpa using hv
  have hmeq : measureH crypto codec cparams (.sendF tdest) s =
      ((r.1.1 - 1, r.1.2), r.2) := by
    simp only [measureH, hd, hm, Option.isSome_some, and_self, ↓reduceIte,
      Option.get!_some, hvn, Bool.false_eq_true]
    rfl
  have hr : r = _ := measureAt_none_t codec s D 0 tdest tdest
    (first_none_of_send_none_t codec _ _ tdest tdest (by rw [hm]; exact hsn))
      ⟨hd, by simp [hm]⟩
  refine ⟨hmeq, ?_⟩
  rw [hr]
  split_ifs <;> simp

theorem send_measure_started_le_t {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (s : HSViewChangeNetwork.State) (tdest : Nat)
    (m : HSViewChangeVoteImplementation.Node LazySignature)
    (hd : tdest < s.nodes.length) (hm : s.nodes[tdest]! = some m)
    (hv : m.vproof.isSome) :
    (measureH crypto codec cparams (.sendF tdest) s).1.1 ≤ 2 := by
  have hvn : m.vproof.isNone = false := by simpa using hv
  have hspec := receiveMeasureAtH_spec codec s (ProtocolDefinitions.duration
    m.params.duration0 m.params.size m.params.view) 0 tdest tdest
  simp only at hspec
  simp only [measureH, hd, hm, Option.isSome_some, and_self, ↓reduceIte,
    Option.get!_some, hvn, Bool.false_eq_true]
  omega

theorem send_measure_unstarted_t {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (s : HSViewChangeNetwork.State) (tdest : Nat)
    (m : HSViewChangeVoteImplementation.Node LazySignature)
    (hd : tdest < s.nodes.length) (hm : s.nodes[tdest]! = some m)
    (hv : m.vproof.isNone)
    (hsrc : SeqUtil.find (nodesStarted s.nodes) < s.nodes.length ∧
      s.nodes[SeqUtil.find (nodesStarted s.nodes)]!.isSome) :
    let D := ProtocolDefinitions.duration m.params.duration0
      m.params.size m.params.view
    let src := SeqUtil.find (nodesStarted s.nodes)
    measureH crypto codec cparams (.sendF tdest) s =
      receiveMeasureAtH codec s D (3 + src + src + src + src) tdest src := by
  intro D src
  simp only [measureH, hd, hm, Option.isSome_some, and_self, ↓reduceIte,
    Option.get!_some, hv, hsrc, D, src]

theorem find_started_t (nodes : List
    (Option (HSViewChangeVoteImplementation.Node LazySignature)))
    (i : Nat) (hi : i < nodes.length) (hs : nodes[i]!.isSome)
    (hv : nodes[i]!.get!.vproof.isSome) :
    SeqUtil.find (nodesStarted nodes) ≤ i ∧
    SeqUtil.find (nodesStarted nodes) < nodes.length ∧
    nodes[SeqUtil.find (nodesStarted nodes)]!.isSome ∧
    nodes[SeqUtil.find (nodesStarted nodes)]!.get!.vproof.isSome := by
  have hl : (nodesStarted nodes).length = nodes.length :=
      (nodesStarted_spec nodes).symm
  have hi' : (nodesStarted nodes)[i]'(by omega) = true := by
    simp only [nodesStarted, Dafny.Seq.getElem_gen, Fin.getElem_fin]
    rw [getElem!_pos nodes i hi] at hs hv
    simp [hs, hv]
  have hle : SeqUtil.find (nodesStarted nodes) ≤ i := by
    by_contra hc
    have := SeqUtil.find_at (nodesStarted nodes) i (by omega)
    rw [hi'] at this; exact absurd this (by simp)
  have hlt : SeqUtil.find (nodesStarted nodes) <
      (nodesStarted nodes).length := by omega
  have ht := (SeqUtil.find_spec (nodesStarted nodes)).2 hlt
  simp only [nodesStarted, Dafny.Seq.getElem_gen, Fin.getElem_fin,
      Bool.and_eq_true] at ht
  refine ⟨hle, by omega, ?_, ?_⟩
  · rw [getElem!_pos nodes _ (by omega)]; exact ht.1
  · rw [getElem!_pos nodes _ (by omega)]; exact ht.2

theorem reachable_task_send {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (atask : AbstractHSViewChangeVote.Task) (st : HSViewChangeNetwork.State)
    (tr : HSViewChangeNetwork.Transition Nonce) (h1 : Codec.Invertible codec)
    (h2 : match atask with | .sendF _ => True | _ => False) :
    ProofBuilder.ReducedConditionsTaskAt crypto addr codec cparams
      Orders.NatNat interpretExtra
      interpretNode (fun _ => interpretTransition crypto addr) measureH (InvarP crypto addr)
        HSViewChangeVoteImplementation.program
      (AbstractHSViewChangeVote.Fair (validator crypto codec) crypto codec)
      AbstractHSViewChangeVote.ContextStep atask st tr := by
  rw [task_at_iff_t]
  intro ⟨hI, hD⟩ hcs
  cases atask with
  | relayF _ => exact h2.elim
  | receiveF _ => exact h2.elim
  | sendF tdest =>
  by_cases hfair : AbstractHSViewChangeVote.Fair ((validator crypto) codec) crypto
      codec (.sendF tdest)
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
          interpretNode st)
      { base := NetworkAbstraction.filterTransition st tr,
        abs := interpretTransition crypto addr codec cparams st tr }
  · exact Or.inl hfair
  right
  obtain ⟨⟨hd, hs, hsend, hstarted, hstab, hlive⟩, hnb⟩ :=
      AbstractHSViewChangeVote.fairHelper_sendF_old hfair
  have hlv := liveStep_concrete_t crypto codec cparams st tr hI hlive
  have hctx := (AbstractHSViewChangeVote.contextStep_old _ _).1 hcs
  have hlenA := interpretNodes_length_t codec cparams st
  have hd' : tdest < st.nodes.length := by
    simpa [ProofBuilder.interpretStateExtra, hlenA] using hd
  have hget : ∀ i, i < st.nodes.length →
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
          interpretNode st).nodes[i]! =
      match st.nodes[i]! with
      | none => none
      | some n => some (interpretNode codec cparams st i n) := fun i hi =>
    interpretNodes_get_t codec cparams st i hi
  obtain ⟨n, hn⟩ : ∃ n, st.nodes[tdest]! = some n := by
    rcases h : st.nodes[tdest]! with _ | n
    · rw [hget tdest hd', h] at hs; simp at hs
    · exact ⟨n, rfl⟩
  have hastn := hget tdest hd'
  rw [hn] at hastn
  rw [hastn] at hsend
  simp only [Option.get!_some, interpretNode] at hsend
  have hst : st.sched.stable := hstab
  have hni : NodeInvar crypto codec st tdest n := by
    have := hI.1 tdest ⟨hd', by simp [hn]⟩; simpa [hn] using this
  obtain ⟨hl', hs', hpar', -, -⟩ :=
      nextNode_step_t crypto (addr := addr) codec st tr tdest hd' (by simp [hn])
  obtain ⟨n', hn', hk1, hk2⟩ :=
      NodeStep.node_keeps_n crypto (addr := addr) codec st tr tdest n hn
  have hI' := reachable_invar crypto (addr := addr) codec cparams st tr h1 hI hD
  set st' :=
    EnumeratedNetwork.nextState crypto addr (HSViewChangeVoteImplementation.program.handle codec)
    st tr
    with hst'
  rw [hn', hn, Option.get!_some, Option.get!_some] at hpar'
  have hni' : NodeInvar crypto codec st' tdest n' := by
    have := hI'.1 tdest ⟨by rw [hl']; exact hd', by rw [hn']; rfl⟩
    rw [hn', Option.get!_some] at this; exact this
  have hDur : ProtocolDefinitions.duration n'.params.duration0 n'.params.size
      n'.params.view =
      ProtocolDefinitions.duration n.params.duration0 n.params.size
        n.params.view := by
    rw [hpar']
  rcases hvn : n.vproof with _ | vp
  ·
    have hvn' : n.vproof.isNone := by simp [hvn]
    obtain ⟨i, hi, his, hiv⟩ : ∃ i, i < st.nodes.length ∧ st.nodes[i]!.isSome ∧
        st.nodes[i]!.get!.vproof.isSome := by
      obtain ⟨i, hi, his, hiv⟩ :=
          (AbstractHSViewChangeVote.existsStarted_iff _).1 hstarted
      have hi' : i < st.nodes.length := by
        simpa [ProofBuilder.interpretStateExtra, hlenA] using hi
      rw [hget i hi'] at his hiv
      rcases h : st.nodes[i]! with _ | m
      · rw [h] at his; simp at his
      · rw [h] at hiv
        exact ⟨i,
            hi', by rw [h]; rfl, by rw [h, Option.get!_some]; simpa
                                     [interpretNode] using hiv⟩
    obtain ⟨-, hsl, hss, hsv⟩ := find_started_t st.nodes i hi his hiv
    have hm := send_measure_unstarted_t crypto codec cparams st tdest n hd' hn
        hvn' ⟨hsl, hss⟩
    obtain ⟨sn, hsn⟩ := Option.isSome_iff_exists.mp hss
    obtain ⟨sn', hsn', -, hsk2⟩ :=
        NodeStep.node_keeps_n crypto (addr := addr) codec st tr _ sn hsn
    rw [← hst'] at hsn'
    have hsv' :
        st'.nodes[SeqUtil.find (nodesStarted st.nodes)]!.get!.vproof.isSome :=
        by
      rw [hsn', Option.get!_some]
      rw [hsn, Option.get!_some] at hsv
      rw [hsk2 hsv]; exact hsv
    obtain ⟨hle', hsl', hss', hsv''⟩ :=
      find_started_t st'.nodes _ (by rw [hl']; exact hsl)
      (by rw [hsn']; rfl) hsv'
    have hmge : (measureH crypto codec cparams (.sendF tdest) st).1.1 ≥
        3 + SeqUtil.find (nodesStarted st.nodes) * 4 := by
      rw [hm]
      have := (rma_bounds_t codec st
        (ProtocolDefinitions.duration n.params.duration0 n.params.size
        n.params.view) (3 + SeqUtil.find (nodesStarted st.nodes) +
        SeqUtil.find (nodesStarted st.nodes) +
          SeqUtil.find (nodesStarted st.nodes) +
        SeqUtil.find (nodesStarted st.nodes)) tdest _ ⟨hsl, hss⟩).1
      omega
    by_cases hv' : n'.vproof.isSome
    · left; left
      have := send_measure_started_le_t crypto codec cparams st' tdest n'
        (by rw [hl']; exact hd') hn' hv'
      omega
    have hvn'' : n'.vproof.isNone := by simpa using hv'
    have hm' := send_measure_unstarted_t crypto codec cparams st' tdest n'
      (by rw [hl']; exact hd') hn' hvn'' ⟨hsl', hss'⟩
    have hmle : (measureH crypto codec cparams (.sendF tdest) st').1.1 ≤
        3 + SeqUtil.find (nodesStarted st'.nodes) * 4 + 3 := by
      rw [hm']
      have := (rma_bounds_t codec st'
        (ProtocolDefinitions.duration n'.params.duration0 n'.params.size
        n'.params.view) (3 + SeqUtil.find (nodesStarted st'.nodes) +
        SeqUtil.find (nodesStarted st'.nodes) +
          SeqUtil.find (nodesStarted st'.nodes) +
        SeqUtil.find (nodesStarted st'.nodes)) tdest _ ⟨hsl', hss'⟩).2
      omega
    by_cases hlt : SeqUtil.find (nodesStarted st'.nodes) <
        SeqUtil.find (nodesStarted st.nodes)
    · left; left
      omega
    have heq : SeqUtil.find (nodesStarted st'.nodes) =
        SeqUtil.find (nodesStarted st.nodes) := by omega
    simp only
    rw [hm, hm', heq, hDur]
    set src := SeqUtil.find (nodesStarted st.nodes) with hsrc
    set D := ProtocolDefinitions.duration n.params.duration0 n.params.size
        n.params.view with hDd
    have hvotes : src ∉ n.votes := by
      intro hm0
      have h0 := hni.2.2.2.2.2.1 hvn'
      have hk : src ∈ n.votes.keys := by simpa using hm0
      rw [Dafny.Map.size_eq_card_keys, Finset.card_eq_zero] at h0
      rw [h0] at hk; simp at hk
    have hctxc : ∀ ctx l, tr = .local_ tdest ctx l →
        ValidContext st.nodes ctx := by
      intro ctx l htr
      subst htr
      simp only [filter_local_t] at hctx
      exact concrete_validContext codec cparams st ctx (hctx ⟨hd, hs⟩)
    by_cases he : (firstPendingVoteBetween codec st.sched.pendingm st.nodes
        tdest src).isSome
    swap
    ·
      have hnis : NodeInvar crypto codec st src sn := by
        have := hI.1 src ⟨hsl, hss⟩; simpa [hsn] using this
      have hdur :
          D = ProtocolDefinitions.duration sn.params.duration0 sn.params.size
          sn.params.view := by
        rw [hDd, hni.1, hni.2.1, hni.2.2.1, hnis.1, hnis.2.1, hnis.2.2.1]
      have := receive_measure_step_aux crypto (addr := addr) codec cparams st tr tdest src D
        (3 + src + src + src + src) h1 hI hD hst ⟨hd', by simp [hn]⟩ ⟨hsl, hss⟩
        hsv
        (by rw [hsn, Option.get!_some]; exact hdur) (by simpa using he)
        (fun ctx t htr => hlv _ ctx _ htr hsl hss)
      rw [← hst'] at this
      exact this
    ·
      have hmem := NodeStep.firstPendingVoteBetween_mem_n codec _ _ tdest src he
      have hin' : (firstPendingVoteBetween codec st.sched.pendingm st.nodes
          tdest src).get! ∈
          pendingVotesBetween codec st'.sched.pendingm tdest src := by
        by_contra hout
        have hshape := receive_pending_vote_shape crypto (addr := addr) codec cparams st tr _
          tdest src hI.2.2.1 hmem hout
        rcases tr with g | ⟨dest, ctx, l⟩
        · exact hshape.elim
        rcases l with _ | _ | _
        · exact hshape.elim
        · exact hshape.elim
        obtain ⟨rfl, -⟩ := hshape
        have := (receive_pending_vote crypto (addr := addr) codec cparams st _ _ tdest src h1
          hI.1 hI.2.2.1 hmem hout (hctxc ctx _ rfl) hd' (by simp [hn]) hsl
            (by rw [hn]; exact hvotes) hss hD).2.1
        rw [← hst', hn', Option.get!_some] at this
        exact hv' this
      have hsame :=
        firstPendingVoteBetween_stable crypto (addr := addr) codec st tr tdest src hI.2.2.1 h1
        ⟨he, hin'⟩
      rw [← hst'] at hsame
      have hr : ∀ s : HSViewChangeNetwork.State,
          (firstPendingVoteBetween codec s.sched.pendingm s.nodes
              tdest src).isSome →
          receiveMeasureAtH codec s D (3 + src + src + src + src) tdest src =
            ((3 + src + src + src + src, 0), EnumeratedNetwork.Task.messageF
                (firstPendingVoteBetween codec s.sched.pendingm s.nodes tdest
                src).get!) := by
        intro s hs0
        simp only [receiveMeasureAtH, hs0, ↓reduceIte]
      rw [hr st he, hr st' (by rw [← hsame]; exact he), ← hsame]
      right
      refine ⟨?_, rfl, rfl⟩
      intro hf
      simp only [SimpleNetwork.Fair] at hf
      have hm1 := hmem
      simp only [pendingVotesBetween, Finset.mem_filter] at hm1
      obtain ⟨hin0, hsrc0, hdst0, -⟩ := hm1
      have hf' := hf hin0
      rcases tr with g | ⟨dest, ctx, l⟩
      · exact hf'
      rcases l with _ | _ | ⟨created, lsrc, lmsg, presigs⟩
      · exact hf'
      · exact hf'
      obtain ⟨e1, e2, e3, e4, e5⟩ := hf'
      have hdt : dest = tdest := e1.trans hdst0
      subst hdt
      have := (receive_pending_vote_alternate crypto (addr := addr) codec cparams st
        (.local_ dest ctx (.message created lsrc lmsg presigs)) _ dest src
          h1 hI.1 hI.2.2.1
        hmem trivial trivial rfl (e3.trans hsrc0).symm e4 e2 e5
        (hctxc ctx _ rfl) hd' (by simp [hn]) hsl
          (by rw [hn]; exact hvotes) hss hD).1
      rw [← hst', hn', Option.get!_some] at this
      exact hv' this
  ·
    have hv : n.vproof.isSome := by simp [hvn]
    have hsn' : n'.send.isNone := by
      by_cases hloc : EnumeratedNetwork.TransitionOk st tr ∧ IsLocalAtT tr tdest
      · obtain ⟨hok, hat⟩ := hloc
        rcases tr with g | ⟨dest, ctx, l⟩
        · exact hat.elim
        simp only [IsLocalAtT] at hat
        subst hat
        obtain ⟨n'', hn'', heq⟩ :=
          NodeStep.dest_step_n crypto (addr := addr) codec cparams st dest ctx l n h1 hI hD hd'
            hn
        have he :
            n'' = n' := by rw [hn'] at hn''; exact (Option.some.inj hn'').symm
        subst he
        have hs := congrArg AbstractHSViewChangeVote.Node.send heq
        simp only [AbstractHSViewChangeVote.nextNode, ↓reduceIte] at hs
        rw [nextNodeLocal_send_keep_t] at hs
        · simp only [interpretNode] at hs; simp only [hs]; exact hsend
        · intro hf
          apply hnb
          simp only [filter_local_t, hastn, Option.get!_some]
          exact ⟨trivial, Or.inl hf⟩
        · intro hf
          apply hnb
          simp only [filter_local_t, hastn, Option.get!_some]
          exact ⟨trivial, Or.inr hf⟩
      · have := nextNode_other_t (addr := addr) crypto codec st tr tdest hloc
        rw [hn', hn] at this
        rw [Option.some.inj this]; exact hsend
    have hvp' : n'.vproof.isSome := by rw [hk2 hv]; exact hv
    obtain ⟨hmA, hlo, -⟩ :=
        send_measure_started_t crypto codec cparams st tdest n hd' hn hv hsend
    obtain ⟨hmA', hlo', -⟩ :=
      send_measure_started_t crypto codec cparams st' tdest n'
      (by rw [hl']; exact hd') hn' hvp' hsn'
    rw [hDur] at hmA' hlo'
    have hstep :=
      receive_measure_step_aux crypto (addr := addr) codec cparams st tr tdest tdest
      (ProtocolDefinitions.duration n.params.duration0 n.params.size
          n.params.view) 0 h1 hI hD hst
      ⟨hd', by simp [hn]⟩ ⟨hd', by simp [hn]⟩ (by rw [hn]; exact hv)
        (by rw [hn]; rfl)
      (first_none_of_send_none_t codec _ _ tdest tdest
          (by rw [hn]; exact hsend))
      (fun ctx t htr => hlv _ ctx _ htr hd' (by simp [hn]))
    simp only at hstep hmA hmA' ⊢
    rw [← hst'] at hstep
    rw [hmA, hmA']
    simp only [Prod.mk.injEq]
    rcases hstep with h | ⟨hnf, he1, he2⟩
    · left; omega
    · right
      refine ⟨hnf, ⟨by rw [he1], by rw [he1]⟩, he2⟩

theorem voterPartition_growth {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (atask : AbstractHSViewChangeVote.Task) (st : HSViewChangeNetwork.State)
    (tr : HSViewChangeNetwork.Transition Nonce) (id : NodeID)
    (h1 : id < st.nodes.length) (h2 : st.nodes[id]!.isSome) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st'
    let node := st.nodes[id]!.get!
    let node' := st'.nodes[id]!.get!
    let hpart := AbstractHSViewChangeVote.seqHonest ast.nodes
    let hpart' := AbstractHSViewChangeVote.seqHonest ast'.nodes
    let vpart := voterPartition st.nodes.length node.voters
    let vpart' := voterPartition st'.nodes.length node'.voters
    let hvpart' := Partition.and_ hpart' vpart'
    let hvpart := Partition.and_ hpart vpart
    Partition.sub_ hvpart hvpart' :=
  voterPartition_growth_aux crypto (addr := addr) codec cparams atask st tr id h1 h2

theorem receiveTarget_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (atask : AbstractHSViewChangeVote.Task) (st : HSViewChangeNetwork.State)
    (tr : HSViewChangeNetwork.Transition Nonce) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto codec cparams st)
    (h3 : match atask with
      | .sendF adest => adest < st.nodes.length ∧ st.nodes[adest]!.isSome
      | .receiveF adest => adest < st.nodes.length ∧ st.nodes[adest]!.isSome
      | .relayF adest => False) :
    let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'
    let target := receiveTarget codec cparams atask st
    let dest := target.1
    let src := target.2.1
    let base := target.2.2
    let target' := receiveTarget codec cparams atask st'
    let dest' := target'.1
    let src' := target'.2.1
    let base' := target'.2.2
    base ≠ 0 → base' + 3 < base ∨ (dest' = dest ∧ src' = src ∧ base' = base ∧
       dest < st.nodes.length ∧
       st.nodes[dest]!.isSome ∧
       dest < st'.nodes.length ∧
       st'.nodes[dest]!.isSome ∧
       Partition.and_ (AbstractHSViewChangeVote.seqHonest ast'.nodes)
           (voterPartition st'.nodes.length st'.nodes[dest]!.get!.voters) =
         Partition.and_ (AbstractHSViewChangeVote.seqHonest ast.nodes)
           (voterPartition st.nodes.length st.nodes[dest]!.get!.voters)) := by
  have _h : _ ∧ _ ∧ _ := ⟨h1, h2, h3⟩
  exact receiveTarget_step_aux crypto (addr := addr) codec cparams atask st tr

theorem receive_measure_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (dest : NodeID) (src : NodeID) (duration : Nat) (base : Nat)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st) (h3 : st.sched.stable)
    (h4 : dest < st.nodes.length ∧ st.nodes[dest]!.isSome)
    (h5 : src < st.nodes.length ∧ st.nodes[src]!.isSome)
    (h6 : st.nodes[src]!.get!.send.isSome) (h7 :
      let snode := st.nodes[src]!.get!
      duration = ProtocolDefinitions.duration snode.params.duration0
        snode.params.size snode.params.view)
    (h8 : (firstPendingVoteBetween codec st.sched.pendingm st.nodes
        dest src).isNone)
    (hlive : ∀ ctx t, tr = .local_ src ctx (.timeout t) →
      ctx.left () = false ∧
      ctx.failures () ≤ st.nodes[src]!.get!.params.view) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    let m := receiveMeasureAtH codec st duration base dest src
    let amu := m.1
    let ctask := m.2
    let m' := receiveMeasureAtH codec st' duration base dest src
    let amu' := m'.1
    let ctask' := m'.2
    (amu'.1 < amu.1 ∨ (amu'.1 = amu.1 ∧ amu'.2 < amu.2)) ∨
    (¬ SimpleNetwork.Fair ctask st tr ∧ amu = amu' ∧ ctask = ctask') := by
  have hv : st.nodes[src]!.get!.vproof.isSome := by
    have := h2.1 src h5
    exact this.2.2.2.2.2.2.2.2.1 h6
  exact receive_measure_step_aux crypto (addr := addr) codec cparams st tr dest src duration
    base h1 h2 hD h3 h4 h5 hv h7 h8 hlive

theorem receive_early_send_target {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (atask : AbstractHSViewChangeVote.Task) (st : HSViewChangeNetwork.State)
    (h1 : Invar crypto codec cparams st) (h2 :
      let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
      AbstractHSViewChangeVote.seqHonest ast.nodes ≠
        AbstractHSViewChangeVote.nodesSent ast.nodes ∧
      AbstractHSViewChangeVote.MajoritySent ast.nodes) :
    let target := receiveTarget codec cparams atask st
    let dest := target.1
    let src := target.2.1
    let base := target.2.2
    base ≠ 0 ∧
    dest < st.nodes.length ∧
    st.nodes[dest]!.isSome ∧
    src < st.nodes.length ∧
    st.nodes[src]!.isSome ∧
    st.nodes[src]!.get!.send.isSome ∧
    ¬ (voterPartition st.nodes.length st.nodes[dest]!.get!.voters)[src]! :=
  receive_early_send_target_aux crypto codec cparams atask st h1 h2

theorem receive_final_target {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (atask : AbstractHSViewChangeVote.Task) (st : HSViewChangeNetwork.State)
    (h1 : Invar crypto codec cparams st)
    (h2 : match atask with
      | .sendF adest => adest < st.nodes.length ∧ st.nodes[adest]!.isSome
      | .receiveF adest => adest < st.nodes.length ∧ st.nodes[adest]!.isSome
      | .relayF adest => False)
    (h3 : match atask with
      | .sendF adest => st.nodes[adest]!.get!.cert.isNone
      | .receiveF adest => st.nodes[adest]!.get!.cert.isNone
      | .relayF adest => False)
    (h4 :
      let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
      AbstractHSViewChangeVote.seqHonest ast.nodes =
        AbstractHSViewChangeVote.nodesSent ast.nodes) :
    let target := receiveTarget codec cparams atask st
    let dest := target.1
    let src := target.2.1
    let base := target.2.2
    base ≠ 0 ∧
    (match atask with
     | .sendF adest => dest = adest
     | .receiveF adest => dest = adest
     | .relayF adest => dest = adest) ∧
    src < st.nodes.length ∧
    st.nodes[src]!.isSome ∧
    st.nodes[src]!.get!.send.isSome ∧
    ¬ (voterPartition st.nodes.length st.nodes[dest]!.get!.voters)[src]! :=
  receive_final_target_aux crypto codec cparams atask st h1 h2 h3 h4

theorem receive_delivery_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (dest : NodeID) (src : NodeID) (duration : Nat) (base : Nat)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st)
    (h3 : dest < st.nodes.length ∧ st.nodes[dest]!.isSome)
    (h4 : src < st.nodes.length ∧ st.nodes[src]!.isSome)
    (h5 : ¬ (voterPartition st.nodes.length st.nodes[dest]!.get!.voters)[src]!)
    (h6 : match tr with
      | .local_ tdest ctx _ =>
        tdest < st.nodes.length ∧ st.nodes[tdest]!.isSome →
            ValidContext st.nodes ctx
      | _ => True)
    (h7 : (firstPendingVoteBetween codec st.sched.pendingm st.nodes
        dest src).isSome)
    (h8 :
      let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
      let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
      let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'
      Partition.and_ (AbstractHSViewChangeVote.seqHonest ast'.nodes)
          (voterPartition st'.nodes.length st'.nodes[dest]!.get!.voters) =
        Partition.and_ (AbstractHSViewChangeVote.seqHonest ast.nodes)
          (voterPartition st.nodes.length st.nodes[dest]!.get!.voters)) :
    let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    let m := receiveMeasureAtH codec st duration base dest src
    let amu := m.1
    let ctask := m.2
    let m' := receiveMeasureAtH codec st' duration base dest src
    let amu' := m'.1
    let ctask' := m'.2
    ¬ SimpleNetwork.Fair ctask st tr ∧ amu = amu' ∧ ctask = ctask' :=
  receive_delivery_step_aux crypto (addr := addr) codec cparams st tr dest src duration base
    h1 h2 hD h3 h4 h5 h6 h7 h8

theorem reachable_task_receive_at {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (atask : AbstractHSViewChangeVote.Task) (st : HSViewChangeNetwork.State)
    (tr : HSViewChangeNetwork.Transition Nonce) (h1 : Codec.Invertible codec)
    (h2 : match atask with | .receiveF _ => True | _ => False)
    (h3 : Invar crypto codec cparams st) (hD : NodesAtDir crypto addr st)
    (h4 : match atask with
      | .sendF adest => adest < st.nodes.length ∧ st.nodes[adest]!.isSome
      | .receiveF adest => adest < st.nodes.length ∧ st.nodes[adest]!.isSome
      | .relayF adest => False)
    (h5 : st.sched.stable)
    (h6 : match tr with
      | .local_ tdest ctx _ =>
        tdest < st.nodes.length ∧ st.nodes[tdest]!.isSome →
            ValidContext st.nodes ctx
      | _ => True)
    (h7 :
      let target := receiveTarget codec cparams atask st
      let dest := target.1
      let src := target.2.1
      let base := target.2.2
      base ≠ 0 ∧
      dest < st.nodes.length ∧
      st.nodes[dest]!.isSome ∧
      src < st.nodes.length ∧
      st.nodes[src]!.isSome ∧
      st.nodes[src]!.get!.send.isSome ∧
      ¬ (voterPartition st.nodes.length st.nodes[dest]!.get!.voters)[src]!)
    (hlive : ∀ i ctx l, tr = .local_ i ctx l → i < st.nodes.length →
      st.nodes[i]!.isSome →
      ctx.left () = false ∧ ctx.failures () ≤ st.nodes[i]!.get!.params.view) :
    let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    let m := measureH crypto codec cparams atask st
    let amu := m.1
    let ctask := m.2
    let m' := measureH crypto codec cparams atask st'
    let amu' := m'.1
    let ctask' := m'.2
    (amu'.1 < amu.1 ∨ (amu'.1 = amu.1 ∧ amu'.2 < amu.2)) ∨
    (¬ SimpleNetwork.Fair ctask st tr ∧ amu = amu' ∧ ctask = ctask') := by
  intro st' m amu ctask m' amu' ctask'
  cases atask with
  | relayF adest => exact absurd h2 id
  | sendF adest => exact absurd h2 id
  | receiveF adest =>
    obtain ⟨hb, hdl, hds, hsl, hss, hsend, hnv⟩ := h7
    have hv : adest < st.nodes.length ∧ st.nodes[adest]!.isSome := h4
    obtain ⟨hlen, hv1', hpar, -, -⟩ :=
        nextNode_step_t crypto (addr := addr) codec st tr adest hv.1 hv.2
    have hv' : adest < st'.nodes.length ∧ st'.nodes[adest]!.isSome :=
      ⟨by rw [hlen]; exact hv.1, hv1'⟩
    have hm := measure_receive_t crypto codec cparams st adest hv
    have hm' := measure_receive_t crypto codec cparams st' adest hv'
    simp only at hm hm'
    rw [hpar] at hm'
    simp only [hb, ↓reduceIte] at hm
    have hDur := duration_eq_t crypto codec cparams st adest
      (receiveTarget codec cparams (.receiveF adest) st).2.1 h3 hv ⟨hsl, hss⟩
    have hts := receiveTarget_step (addr := addr) crypto codec cparams (.receiveF adest)
        st tr h1 h3 hv hb
    rcases hts with hlt | ⟨e1, e2, e3, -, -, -, -, hpart⟩
    · left
      have hlt' : (receiveTarget codec cparams (.receiveF adest) st').2.2 + 3 <
          (receiveTarget codec cparams (.receiveF adest) st).2.2 := hlt
      have hge := receiveMeasureAt_ge_t codec st (ProtocolDefinitions.duration
        st.nodes[adest]!.get!.params.duration0 st.nodes[adest]!.get!.params.size
        st.nodes[adest]!.get!.params.view)
          (receiveTarget codec cparams (.receiveF adest) st).2.2
        (receiveTarget codec cparams (.receiveF adest) st).1
        (receiveTarget codec cparams (.receiveF adest) st).2.1 ⟨hsl, hss⟩
      have hamu : amu = (receiveMeasureAtH codec st _ _ _ _).1 :=
          congrArg Prod.fst hm
      rw [hamu]
      have hamu' : amu' = m'.1 := rfl
      rw [hamu', show m' = _ from hm']
      split_ifs
      · simp only; omega
      · have := receiveMeasureAtH_spec codec st' (ProtocolDefinitions.duration
          st.nodes[adest]!.get!.params.duration0
            st.nodes[adest]!.get!.params.size
          st.nodes[adest]!.get!.params.view)
          (receiveTarget codec cparams (.receiveF adest) st').2.2
          (receiveTarget codec cparams (.receiveF adest) st').1
          (receiveTarget codec cparams (.receiveF adest) st').2.1
        simp only at this
        omega
    · have e1' : (receiveTarget codec cparams (.receiveF adest) st').1 =
          (receiveTarget codec cparams (.receiveF adest) st).1 := e1
      have e2' : (receiveTarget codec cparams (.receiveF adest) st').2.1 =
          (receiveTarget codec cparams (.receiveF adest) st).2.1 := e2
      have e3' : (receiveTarget codec cparams (.receiveF adest) st').2.2 =
          (receiveTarget codec cparams (.receiveF adest) st).2.2 := e3
      rw [e3'] at hm'
      simp only [hb, ↓reduceIte, e1', e2'] at hm'
      have hmm : m = _ := hm
      have hmm' : m' = _ := hm'
      by_cases hpend : (firstPendingVoteBetween codec st.sched.pendingm st.nodes
          (receiveTarget codec cparams (.receiveF adest) st).1
          (receiveTarget codec cparams (.receiveF adest) st).2.1).isNone
      · have := receive_measure_step crypto (addr := addr) codec cparams st tr _ _ _
          (receiveTarget codec cparams (.receiveF adest) st).2.2 h1 h3 hD h5
            ⟨hdl, hds⟩ ⟨hsl, hss⟩
          hsend hDur hpend (fun ctx t htr => hlive _ ctx _ htr hsl hss)
        simp only at this
        rw [← hmm, ← hmm'] at this
        exact this
      · have := receive_delivery_step crypto (addr := addr) codec cparams st tr _ _
          (ProtocolDefinitions.duration
          st.nodes[adest]!.get!.params.duration0
            st.nodes[adest]!.get!.params.size
          st.nodes[adest]!.get!.params.view)
          (receiveTarget codec cparams (.receiveF adest) st).2.2 h1 h3 hD
            ⟨hdl, hds⟩ ⟨hsl, hss⟩ hnv h6
          (Option.ne_none_iff_isSome.mp (fun h => hpend (by rw [h]; rfl))) hpart
        simp only at this
        rw [← hmm, ← hmm'] at this
        exact Or.inr this

theorem reachable_task_receive_early_send {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (atask : AbstractHSViewChangeVote.Task) (st : HSViewChangeNetwork.State)
    (tr : HSViewChangeNetwork.Transition Nonce) (h1 : Codec.Invertible codec)
    (h2 : match atask with | .receiveF _ => True | _ => False)
    (h3 :
      let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
      AbstractHSViewChangeVote.seqHonest ast.nodes ≠
        AbstractHSViewChangeVote.nodesSent ast.nodes) :
    ProofBuilder.ReducedConditionsTaskAt crypto addr codec cparams
      Orders.NatNat interpretExtra
      interpretNode (fun _ => interpretTransition crypto addr) measureH (InvarP crypto addr)
        HSViewChangeVoteImplementation.program
      (AbstractHSViewChangeVote.Fair (validator crypto codec) crypto codec)
      AbstractHSViewChangeVote.ContextStep atask st tr := by
  rw [task_at_iff_t]
  intro ⟨hI, hD⟩ hcs
  cases atask with
  | relayF tdest => exact absurd h2 id
  | sendF tdest => exact absurd h2 id
  | receiveF tdest =>
    by_cases hfair :
        AbstractHSViewChangeVote.Fair ((validator crypto) codec) crypto codec
        (.receiveF tdest)
        (ProofBuilder.interpretStateExtra codec cparams interpretExtra
            interpretNode st)
        { base := NetworkAbstraction.filterTransition st tr,
          abs := interpretTransition crypto addr codec cparams st tr }
    · exact Or.inl hfair
    right
    obtain ⟨⟨hd, hs, -, hmaj, hstab, hlive⟩, -⟩ :=
        AbstractHSViewChangeVote.fairHelper_receiveF_old hfair
    have hctx := (AbstractHSViewChangeVote.contextStep_old _ _).1 hcs
    have hlenA := interpretNodes_length_t codec cparams st
    have hd' : tdest < st.nodes.length := by
      simpa [ProofBuilder.interpretStateExtra, hlenA] using hd
    have hsm : ∀ i, i < st.nodes.length →
        (ProofBuilder.interpretStateExtra codec cparams
          interpretExtra interpretNode
          st).nodes[i]!.isSome = st.nodes[i]!.isSome := by
      intro i hi
      simp only [ProofBuilder.interpretStateExtra]
      rw [interpretNodes_get_t codec cparams st i hi]
      rcases st.nodes[i]! <;> simp
    have hs' : st.nodes[tdest]!.isSome := by rw [← hsm tdest hd']; exact hs
    have hfin :=
        receive_early_send_target crypto codec cparams (.receiveF tdest)
        st hI ⟨h3, hmaj⟩
    refine reachable_task_receive_at crypto (addr := addr) codec cparams (.receiveF tdest) st
      tr h1 trivial hI hD ⟨hd', hs'⟩ hstab ?_ hfin
      (liveStep_concrete_t crypto codec cparams st tr hI hlive)
    rcases tr with g | ⟨dest, ctx, l⟩
    · trivial
    · rintro ⟨h1, h2⟩
      apply concrete_validContext
      rw [filter_local_t] at hctx
      simp only at hctx
      exact hctx ⟨by simpa [ProofBuilder.interpretStateExtra, hlenA] using h1,
        by rw [hsm dest h1]; exact h2⟩

theorem reachable_task {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (atask : AbstractHSViewChangeVote.Task) (st : HSViewChangeNetwork.State)
    (tr : HSViewChangeNetwork.Transition Nonce) (h : Codec.Invertible codec) :
    ProofBuilder.ReducedConditionsTaskAt crypto addr codec cparams
      Orders.NatNat interpretExtra
      interpretNode (fun _ => interpretTransition crypto addr) measureH (InvarP crypto addr)
        HSViewChangeVoteImplementation.program
      (AbstractHSViewChangeVote.Fair (validator crypto codec) crypto codec)
      AbstractHSViewChangeVote.ContextStep atask st tr := by
  rw [task_at_iff_t]
  intro ⟨hI, hD⟩ hcs
  cases atask with
  | relayF tdest =>
    have hmH : ∀ s : HSViewChangeNetwork.State,
        measureH crypto codec cparams (.relayF tdest) s = relayMeasure codec s tdest := by
      intro s
      simp only [measureH]
      split_ifs with hc
      · rfl
      · simp only [relayMeasure]
        rw [if_neg (fun h' => hc ⟨h'.1, h'.2.1⟩)]
    simp only [hmH]
    exact relay_task crypto (addr := addr) codec cparams tdest st tr h hI hD hcs
  | sendF tdest =>
    exact (task_at_iff_t crypto (addr := addr) codec cparams _ st tr).1
      (reachable_task_send crypto (addr := addr) codec cparams _ st tr h trivial) ⟨hI, hD⟩ hcs
  | receiveF tdest =>
    by_cases hsh : AbstractHSViewChangeVote.seqHonest
        (ProofBuilder.interpretStateExtra codec cparams interpretExtra
            interpretNode st).nodes ≠
        AbstractHSViewChangeVote.nodesSent
        (ProofBuilder.interpretStateExtra codec cparams interpretExtra
            interpretNode st).nodes
    · exact (task_at_iff_t crypto (addr := addr) codec cparams _ st tr).1
        (reachable_task_receive_early_send crypto (addr := addr) codec cparams _ st tr h
            trivial hsh) ⟨hI, hD⟩ hcs
    by_cases hfair :
        AbstractHSViewChangeVote.Fair ((validator crypto) codec) crypto codec
        (.receiveF tdest)
        (ProofBuilder.interpretStateExtra codec cparams interpretExtra
            interpretNode st)
        { base := NetworkAbstraction.filterTransition st tr,
          abs := interpretTransition crypto addr codec cparams st tr }
    · exact Or.inl hfair
    right
    obtain ⟨⟨hd, hs, hrecv, -, hstab, hlive⟩, -⟩ :=
        AbstractHSViewChangeVote.fairHelper_receiveF_old hfair
    have hctx := (AbstractHSViewChangeVote.contextStep_old _ _).1 hcs
    have hlenA := interpretNodes_length_t codec cparams st
    have hd' : tdest < st.nodes.length := by
      simpa [ProofBuilder.interpretStateExtra, hlenA] using hd
    have hsm : ∀ i, i < st.nodes.length →
        (ProofBuilder.interpretStateExtra codec cparams
          interpretExtra interpretNode
          st).nodes[i]!.isSome = st.nodes[i]!.isSome := by
      intro i hi
      simp only [ProofBuilder.interpretStateExtra]
      rw [interpretNodes_get_t codec cparams st i hi]
      rcases st.nodes[i]! <;> simp
    have hs' : st.nodes[tdest]!.isSome := by rw [← hsm tdest hd']; exact hs
    obtain ⟨-, hrc, -, -⟩ :=
        interpretNode_fields_t codec cparams st tdest hd' hs'
    have hcert : st.nodes[tdest]!.get!.cert.isNone := by
      rw [hrc] at hrecv; simpa using hrecv
    have hfin :=
      receive_final_target crypto codec cparams (.receiveF tdest) st hI
      ⟨hd', hs'⟩ hcert (by simpa using hsh)
    refine reachable_task_receive_at crypto (addr := addr) codec cparams (.receiveF tdest) st
      tr h trivial hI hD
      ⟨hd', hs'⟩ hstab ?_ ⟨hfin.1, by rw [hfin.2.1]; exact hd', by rw
                                                                    [hfin.2.1];
                                                                    exact hs',
        hfin.2.2⟩ (liveStep_concrete_t crypto codec cparams st tr hI hlive)
    rcases tr with g | ⟨dest, ctx, l⟩
    · trivial
    · rintro ⟨h1, h2⟩
      apply concrete_validContext
      rw [filter_local_t] at hctx
      simp only at hctx
      exact hctx ⟨by simpa [ProofBuilder.interpretStateExtra, hlenA] using h1,
        by rw [hsm dest h1]; exact h2⟩

theorem nextDeadline_eq_t {Private : Type}
    (stable pstable' : Bool) (time delay dur : Time)
    (deadline : Option Time) (maj maj' deliv' : Bool)
    (tr : AbstractHSViewChangeVote.ExtraTransition Private)
    (F1 : deliv' = true → tr.deadline = none)
    (F2 : deliv' = false → pstable' = true → maj' = true → tr.deadline.isSome)
    (F3 : tr.deadline.isSome → time ≤ tr.deadline.get! ∧
      tr.deadline.get! ≤ time + (delay + 1) + (delay + 1))
    (F4 : maj' = false → tr.deadline = none)
    (F5 : stable = true → pstable' = true → maj = true →
      deadline.isSome → tr.deadline.isSome → tr.deadline.get! ≤ deadline.get!)
    (F6 : deadline.isSome → maj = true)
    (F7 : tr.deadline.isSome → pstable' = true)
    (F8 : stable = false → deadline.isSome → tr.deadline.isSome →
      tr.deadline.get! ≤ deadline.get!) (F9 : maj = true → maj' = true) :
    AbstractHSViewChangeVote.nextDeadline stable pstable' time delay dur
      deadline maj maj' deliv' tr = tr.deadline := by
  have hva : tr.deadline.isSome →
      AbstractHSViewChangeVote.ValidAcquireDeadline time delay tr :=
    fun h => ⟨h, (F3 h).1, (F3 h).2⟩
  unfold AbstractHSViewChangeVote.nextDeadline
  dsimp only
  cases deliv'
  swap
  · simp [F1 rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hb : (stable && pstable' && maj && deadline.isSome) = true
  · simp only [hb, ↓reduceIte]
    simp only [Bool.and_eq_true] at hb
    obtain ⟨⟨⟨hs, hp⟩, hm⟩, hd⟩ := hb
    have hD := F2 rfl hp (F9 hm)
    have hle := F5 hs hp hm hd hD
    obtain ⟨d, hdd⟩ := Option.isSome_iff_exists.mp hD
    rw [hdd] at hle ⊢
    simp only [Option.isSome_some, Option.get!_some] at hle ⊢
    have := (F3 (by rw [hdd]; rfl)).1
    rw [hdd, Option.get!_some] at this
    simp [this, hle]
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  by_cases hc : (stable && pstable' && (!maj && maj')) = true
  · simp only [hc, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨hs, hp⟩, hm, hm'⟩ := hc
    have hD := F2 rfl hp hm'
    obtain ⟨d, hdd⟩ := Option.isSome_iff_exists.mp hD
    split_ifs with hx
    · rw [hdd]; rfl
    · exact absurd (hva hD) hx
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  cases maj'
  · simp [F4 rfl]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hD : tr.deadline.isSome
  · simp only [hD, ↓reduceIte, hva hD]
    obtain ⟨d, hdd⟩ := Option.isSome_iff_exists.mp hD
    rw [hdd]
    simp only [Option.get!_some]
    apply ite_eq_right_iff.mpr
    intro hx
    exfalso
    obtain ⟨hds, hlt⟩ := hx
    have hm := F6 hds
    have hp := F7 hD
    cases stable
    · have := F8 rfl hds hD
      rw [hdd, Option.get!_some] at this
      unfold Time at *
      omega
    · apply hb
      simp [hp, hm, hds]
  · simp only [hD, Bool.false_eq_true, ↓reduceIte]
theorem deadline_none_of_delivered_t
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (h : AbstractHSViewChangeVote.AllDelivered
      (ProofBuilder.interpretNodes interpretNode codec cparams st)) :
    interpretDeadline codec cparams st = none := by
  unfold interpretDeadline computeDeadline
  simp [h]

theorem deadline_is_some_t
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (h1 : ¬ AbstractHSViewChangeVote.AllDelivered
      (ProofBuilder.interpretNodes interpretNode codec cparams st))
    (h2 : ProtocolStable codec st.nodes st.sched.pendingm)
    (h3 : AbstractHSViewChangeVote.MajoritySent
      (ProofBuilder.interpretNodes interpretNode codec cparams st)) :
    (interpretDeadline codec cparams st).isSome := by
  have : (computeDeadline codec cparams st).isSome := by
    unfold computeDeadline
    dsimp only
    split_ifs <;> simp_all
  unfold interpretDeadline
  dsimp only
  split_ifs <;> simp_all

theorem deadline_some_facts_t {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (hI : Invar crypto codec cparams st)
    (h : (interpretDeadline codec cparams st).isSome) :
    ProtocolStable codec st.nodes st.sched.pendingm ∧
    AbstractHSViewChangeVote.MajoritySent
      (ProofBuilder.interpretNodes interpretNode codec cparams st) := by
  obtain ⟨hc, -⟩ := interpretDeadline_clamp codec cparams st h
  obtain ⟨hp, hcs⟩ := computeDeadline_some codec cparams st hc
  refine ⟨hp, ?_⟩
  rcases hcs with ⟨heq, -⟩ | ⟨-, hm, -⟩
  · apply honest_sent_is_majority _ _ heq
    have := supermajority_honest crypto codec cparams st hI
    simpa using this
  · exact hm

theorem sent_step_t {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce) :
    AbstractHSViewChangeVote.seqHonest
      (ProofBuilder.interpretNodes interpretNode codec cparams
      (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st tr)) =
        AbstractHSViewChangeVote.seqHonest
        (ProofBuilder.interpretNodes interpretNode codec cparams st) ∧
    Partition.sub_ (AbstractHSViewChangeVote.nodesSent
      (ProofBuilder.interpretNodes interpretNode codec cparams st))
      (AbstractHSViewChangeVote.nodesSent (ProofBuilder.interpretNodes
      interpretNode codec cparams (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st tr))) ∧
    (AbstractHSViewChangeVote.seqHonest
      (ProofBuilder.interpretNodes interpretNode codec cparams
      st) = AbstractHSViewChangeVote.nodesSent
        (ProofBuilder.interpretNodes interpretNode codec cparams st) →
      AbstractHSViewChangeVote.seqHonest
        (ProofBuilder.interpretNodes interpretNode codec cparams
        (EnumeratedNetwork.nextState crypto
            addr (HSViewChangeVoteImplementation.program.handle codec) st tr)) =
          AbstractHSViewChangeVote.nodesSent
          (ProofBuilder.interpretNodes interpretNode codec
        cparams (EnumeratedNetwork.nextState crypto
            addr (HSViewChangeVoteImplementation.program.handle codec) st tr))) := by
  have hl := NodeStep.ns_length_n (addr := addr) crypto codec st tr
  have hh : AbstractHSViewChangeVote.seqHonest (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr).nodes =
      AbstractHSViewChangeVote.seqHonest st.nodes :=
    seqHonest_next_t crypto (addr := addr) codec st tr
  have hsend : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
      st.nodes[i]!.get!.send.isSome →
      (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st
          tr).nodes[i]!.isSome ∧
        (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st
          tr).nodes[i]!.get!.send.isSome := by
    intro i _ hs hsd
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨n', hn', hk, -⟩ := NodeStep.node_keeps_n crypto (addr := addr) codec st tr i n hn
    rw [hn, Option.get!_some] at hsd
    rw [hn', Option.get!_some, hk hsd]; exact ⟨rfl, hsd⟩
  have hlenS : ∀ s : HSViewChangeNetwork.State, (AbstractHSViewChangeVote.nodesSent
      (ProofBuilder.interpretNodes interpretNode codec cparams s)).length =
        s.nodes.length := by
    intro s; simp
        [AbstractHSViewChangeVote.nodesSent, ProofBuilder.interpretNodes]
  refine ⟨by rw [seqHonest_interp, seqHonest_interp, hh], ?_, ?_⟩
  · rw [Partition.sub_iff]
    refine ⟨by rw [hlenS, hlenS, hl], fun i h1 h2 hi => ?_⟩
    have hi1 : i < st.nodes.length := by rw [hlenS] at h1; exact h1
    have hx := nodesSent_interp codec cparams st i hi1
    rw [getElem!_pos _ i h1] at hx
    rw [hx] at hi
    simp only [Bool.and_eq_true] at hi
    have := hsend i hi1 hi.1 hi.2
    have hy := nodesSent_interp codec cparams (EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr) i
        (by rw [hl]; exact hi1)
    rw [getElem!_pos _ i h2] at hy
    rw [hy, this.1, this.2]; rfl
  · intro heq
    apply List.ext_getElem
    · rw [← AbstractHSViewChangeVote.seqHonest_spec, hlenS]
      simp [ProofBuilder.interpretNodes]
    · intro i h1 h2
      have hi : i < (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st
          tr).nodes.length := by rw [hlenS] at h2; exact h2
      have hi1 : i < st.nodes.length := by rw [← hl]; exact hi
      rw [← getElem!_pos _ i h1, ← getElem!_pos _ i h2, seqHonest_interp,
        seqHonest_get _ _ hi, nodesSent_interp codec cparams
          (EnumeratedNetwork.nextState crypto
            addr (HSViewChangeVoteImplementation.program.handle codec) st tr) i hi]
      by_cases hs : (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st
          tr).nodes[i]!.isSome
      · have hs0 : st.nodes[i]!.isSome := by
          rw [← NodeStep.ns_is_some_n crypto (addr := addr) codec st tr i]; exact hs
        have := hsend i hi1 hs0 (sentOf_all_sent codec cparams st heq i hi1 hs0)
        rw [this.1, this.2]; rfl
      · simp only [Bool.not_eq_true] at hs; rw [hs]; rfl

theorem maj_mono_t {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (h : AbstractHSViewChangeVote.MajoritySent
      (ProofBuilder.interpretNodes interpretNode codec cparams st)) :
    AbstractHSViewChangeVote.MajoritySent
      (ProofBuilder.interpretNodes interpretNode codec cparams
      (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st tr)) := by
  obtain ⟨hh, hsub, -⟩ := sent_step_t crypto (addr := addr) codec cparams st tr
  have := Partition.less_eq _ _ hsub
  unfold AbstractHSViewChangeVote.MajoritySent at h ⊢
  rw [hh]
  simp only [Quorum.majority, decide_eq_true_eq] at h ⊢
  omega
theorem local_stable_t {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (d : Nat) (ctx : HSViewChangeVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) : (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st
      (.local_ d ctx l)).sched.stable = st.sched.stable := by
  unfold EnumeratedNetwork.nextState
  split
  · rcases l with _ | t | _ <;> simp [EnumeratedNetwork.schedHandle]; split_ifs <;> rfl
  · simp only [EnumeratedNetwork.schedTransmit]
    rcases
        l with _
                | t | _ <;> simp [EnumeratedNetwork.schedHandle] <;> (try split_ifs) <;> rfl

theorem unstable_no_pending_t {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State)
    (hI : Invar crypto codec cparams st) (hns : ¬ st.sched.stable) :
    st.sched.pendingm = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro e he
  exact hns (hI.2.2.1 e he).1

theorem unstable_deadline_le_t {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (d : Nat) (ctx : HSViewChangeVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (h1 : Codec.Invertible codec)
    (hI : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st) (hns : ¬ st.sched.stable)
    (hd : (interpretDeadline codec cparams st).isSome)
    (hd' : (interpretDeadline codec cparams (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st
        (.local_ d ctx l))).isSome) :
    (interpretDeadline codec cparams (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st
        (.local_ d ctx l))).get! ≤
      (interpretDeadline codec cparams st).get! := by
  have hI' := reachable_invar crypto (addr := addr) codec cparams st (.local_ d ctx l) h1 hI hD
  have hns' : ¬ (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st
      (.local_ d ctx l)).sched.stable := by rw [local_stable_t]; exact hns
  have he := unstable_no_pending_t crypto codec cparams st hI hns
  have he' := unstable_no_pending_t crypto codec cparams _ hI' hns'
  obtain ⟨m1, m2⟩ := deadline_sets_no_pending codec st he
  obtain ⟨m1', m2'⟩ := deadline_sets_no_pending codec _ he'
  obtain ⟨hc, hg⟩ := interpretDeadline_clamp codec cparams st hd
  obtain ⟨hc', hg'⟩ := interpretDeadline_clamp codec cparams _ hd'
  obtain ⟨-, hcs⟩ := computeDeadline_some codec cparams st hc
  obtain ⟨-, hcs'⟩ := computeDeadline_some codec cparams _ hc'
  have ht := (NetworkSimplification.nextState_facts crypto
    addr (HSViewChangeVoteImplementation.program.handle codec) st
      (.local_ d ctx l)).1 (by simp)
  have hdl := (NetworkSimplification.nextState_facts crypto
    addr (HSViewChangeVoteImplementation.program.handle codec) st
      (.local_ d ctx l)).2.1
  have hall := (sent_step_t (addr := addr) crypto codec cparams st (.local_ d ctx l)).2.2
  rw [hg, hg', ht]
  unfold Time at *
  rcases hcs with ⟨heq, hcv⟩ | ⟨hne, -, hcv⟩
  · rcases hcs' with ⟨heq', hcv'⟩ | ⟨hne', -, hcv'⟩
    · rw [hcv, hcv', m1, m1', hdl]
    · exact absurd (hall heq) hne'
  · rcases hcs' with ⟨heq', hcv'⟩ | ⟨hne', -, hcv'⟩
    · rw [hcv, hcv', m2, m1', hdl]; simp only [Option.get!_some]; omega
    · rw [hcv, hcv', m2, m2', hdl]
theorem deadline_congr_t
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (s1 s2 : HSViewChangeNetwork.State)
    (hn : s2.nodes = s1.nodes) (hdl : s2.sched.delay = s1.sched.delay)
    (ht : s2.sched.time = s1.sched.time)
    (hin : ProofBuilder.interpretNodes interpretNode codec cparams s2 =
      ProofBuilder.interpretNodes interpretNode codec cparams s1)
    (hp : ∀ dest src, dest < s1.nodes.length → s1.nodes[dest]!.isSome →
      pendingVotesBetween codec s2.sched.pendingm dest src =
        pendingVotesBetween codec s1.sched.pendingm dest src) :
    interpretDeadline codec cparams s2 =
      interpretDeadline codec cparams s1 := by
  have hF : ∀ dest src, dest < s1.nodes.length → s1.nodes[dest]!.isSome →
      firstPendingVoteBetween codec s2.sched.pendingm s1.nodes dest src =
        firstPendingVoteBetween codec s1.sched.pendingm s1.nodes dest src := by
    intro dest src hd hs
    unfold firstPendingVoteBetween
    rw [hp dest src hd hs]
  have hPS : ProtocolStable codec s2.nodes s2.sched.pendingm ↔
      ProtocolStable codec s1.nodes s1.sched.pendingm := by
    unfold ProtocolStable TransmissionLive
    rw [hn]
    constructor
    · intro H src dest hc
      have := H src dest hc
      rwa [hp dest src hc.2.2.1 hc.2.2.2.1] at this
    · intro H src dest hc
      rw [hp dest src hc.2.2.1 hc.2.2.2.1]
      exact H src dest hc
  have hH : honestDeadlineSet codec s2.sched.delay s2.sched.pendingm s2.nodes =
      honestDeadlineSet codec s1.sched.delay s1.sched.pendingm s1.nodes := by
    unfold honestDeadlineSet
    rw [hn]
    apply Finset.image_congr
    intro p hpm
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range,
        Set.mem_ofPred_eq] at hpm
    unfold honestCreatedBetween
    dsimp only
    rw [hF p.2 p.1 hpm.2.2.1 hpm.2.2.2.2]
  have hM : honestMajorityDeadlineSet codec s2.sched.delay
      s2.sched.pendingm s2.nodes =
      honestMajorityDeadlineSet codec s1.sched.delay
        s1.sched.pendingm s1.nodes := by
    unfold honestMajorityDeadlineSet
    rw [hn]
    apply Finset.image_congr
    intro dest hdm
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hdm
    have hF' := fun src => hF dest src hdm.2.1 hdm.2.2
    have hS :
        sourceDeadlines codec s2.sched.delay s2.sched.pendingm s1.nodes dest =
        sourceDeadlines codec s1.sched.delay s1.sched.pendingm
          s1.nodes dest := by
      unfold sourceDeadlines
      simp only [hF']
    dsimp only
    rw [hS]
  unfold interpretDeadline computeDeadline
  rw [hin, hH, hM, hdl, ht]
  simp only [hPS]
theorem deadline_other_t {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (hv : ¬ ∃ dest ctx l, tr = .local_ dest ctx l ∧ dest < st.nodes.length ∧
      st.nodes[dest]!.isSome = true)
    (htick : ¬ (tr = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length)) :
    interpretDeadline codec cparams (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr) =
      interpretDeadline codec cparams st := by
  have ht := (NetworkSimplification.nextState_facts crypto
    addr (HSViewChangeVoteImplementation.program.handle codec) st tr).1 htick
  have hdl := (NetworkSimplification.nextState_facts crypto
    addr (HSViewChangeVoteImplementation.program.handle codec) st tr).2.1
  have key : (EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st
        tr).nodes = st.nodes ∧
      (∀ i, (if i ∈ (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec)
          st tr).sched.donet then (EnumeratedNetwork.nextState crypto
            addr (HSViewChangeVoteImplementation.program.handle codec) st
                                    tr).sched.donet.get! i else 0) ≠
          (if i ∈ st.sched.donet then st.sched.donet.get! i else 0) →
        ¬ (i < st.nodes.length ∧ st.nodes[i]!.isSome)) ∧
      ∀ dest src, dest < st.nodes.length → st.nodes[dest]!.isSome →
        pendingVotesBetween codec (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st
            tr).sched.pendingm dest src =
        pendingVotesBetween codec st.sched.pendingm dest src := by
    rcases tr with g | ⟨d, ctx, l⟩
    · rcases g <;> (unfold EnumeratedNetwork.nextState; split_ifs <;> simp)
    · have hnok : ¬ EnumeratedNetwork.TransitionOk st
          (.local_ d ctx l : HSViewChangeNetwork.Transition Nonce) :=
        fun h => hv ⟨d, ctx, l, rfl, h.1, h.2.1⟩
      unfold EnumeratedNetwork.nextState
      rw [dite_eq_left_of_eq_true (eq_true hnok)]
      have hdon : ∀ i, (if i ∈ (EnumeratedNetwork.schedHandle st.sched (.local_ d ctx l :
            HSViewChangeNetwork.Transition Nonce)).donet then (EnumeratedNetwork.schedHandle
                                                              st.sched
            (.local_ d ctx l : HSViewChangeNetwork.Transition Nonce)).donet.get!
                                                              i else 0) ≠
          (if i ∈ st.sched.donet then st.sched.donet.get! i else 0) →
          ¬ (i < st.nodes.length ∧ st.nodes[i]!.isSome) := by
        intro i hne ⟨hi, his⟩
        apply hne
        apply NodeStep.schedHandle_donet_other_n
        rintro rfl; exact hv ⟨i, ctx, l, rfl, hi, his⟩
      rcases l with _ | t | ⟨created, lsrc, lmsg, presigs⟩
      · simp
      · exact ⟨rfl, hdon, fun _ _ _ _ => by
            simp only [EnumeratedNetwork.schedHandle]; split_ifs <;> rfl⟩
      · refine ⟨rfl, hdon, fun dest src hd hs => ?_⟩
        have hne : d ≠ dest := by rintro rfl; exact hv ⟨d, ctx, _, rfl, hd, hs⟩
        ext e
        simp only [EnumeratedNetwork.schedHandle, pendingVotesBetween, Finset.mem_filter,
          Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨h, h'⟩
        · rintro ⟨h, h'⟩
          refine ⟨⟨h, fun he => hne ?_⟩, h'⟩
          rw [← h'.2.1, he]
  obtain ⟨hn, hdon, hp⟩ := key
  apply deadline_congr_t codec cparams st _ hn hdl ht _ hp
  apply List.ext_getElem
  · simp [ProofBuilder.interpretNodes, hn]
  · intro i h1 h2
    have hi :
        i < st.nodes.length := by simpa [ProofBuilder.interpretNodes] using h2
    simp only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen,
        Fin.getElem_fin]
    have hni : (EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st
        tr).nodes[i]'(by rw [hn]; exact hi) = st.nodes[i] := by simp only [hn]
    rw [hni]
    rcases hx : st.nodes[i] with _ | m
    · rfl
    · simp only [Option.some.injEq]
      apply NodeStep.interpretNode_donet_n
      by_contra hne
      apply hdon i hne ⟨hi, by rw [getElem!_pos st.nodes i hi, hx]; rfl⟩
theorem deadline_tick_t {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hok : EnumeratedNetwork.TickOk st.sched st.nodes.length) :
    interpretDeadline codec cparams (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st (.global .tick)) =
      interpretDeadline codec cparams st := by
  have hs : EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st (.global .tick) =
        { st with sched := { st.sched with time := st.sched.time + 1 } } := by
    unfold EnumeratedNetwork.nextState
    rw [dite_eq_right_of_eq_false
        (eq_false (by simp [EnumeratedNetwork.TransitionOk, hok]))]
  rw [hs]
  have hc : computeDeadline codec cparams
      { st with sched := { st.sched with time := st.sched.time + 1 } } =
      computeDeadline codec cparams st := rfl
  unfold interpretDeadline
  dsimp only
  rw [hc]
  by_cases hcs : (computeDeadline codec cparams st).isSome
  · have hlt := tickOk_deadline crypto codec cparams st h1 h2 hok hcs
    obtain ⟨c, hcv⟩ := Option.isSome_iff_exists.mp hcs
    rw [hcv] at hlt ⊢
    simp only [Option.get!_some] at hlt
    simp only [Option.isSome_some, Option.get!_some, true_and]
    unfold Time at *
    split_ifs <;> first | rfl | (congr 1; omega)
  · simp only [Bool.not_eq_true] at hcs
    simp [hcs]

theorem reachable_extra_nextDeadline {Nonce : Type}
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

    AbstractHSViewChangeVote.ContextStep ast atr →
    ast'.nodes = AbstractHSViewChangeVote.nextNodes (validator crypto codec)
        crypto codec ast atr ∧
    ast'.extra.pstable = (ProofBuilder.next AbstractHSViewChangeVote.TickOk
      (AbstractHSViewChangeVote.nextBase (validator crypto codec) crypto codec)
      (AbstractHSViewChangeVote.nextNode (validator crypto codec) crypto codec)
        ast atr).extra.pstable
    →
    ast'.extra.deadline = (ProofBuilder.next AbstractHSViewChangeVote.TickOk
      (AbstractHSViewChangeVote.nextBase (validator crypto codec) crypto codec)
      (AbstractHSViewChangeVote.nextNode (validator crypto codec) crypto codec)
        ast atr).extra.deadline := by
  intro ast ftr atr st' ast' hcs ⟨hnodes, hps⟩
  have hextP : (ProofBuilder.next AbstractHSViewChangeVote.TickOk
      (AbstractHSViewChangeVote.nextBase (validator crypto codec) crypto codec)
      (AbstractHSViewChangeVote.nextNode (validator crypto codec) crypto codec)
        ast atr).extra.pstable =
      (AbstractHSViewChangeVote.nextBaseHelper (validator crypto codec) crypto
        codec ast atr).pstable := by
    rw [nextExtra_eq_e _ _ _ _ _ (fun _ hg =>
      AbstractHSViewChangeVote.nextBase_global (validator crypto codec) crypto codec _ _ hg)]
    rfl
  have hextD : (ProofBuilder.next AbstractHSViewChangeVote.TickOk
      (AbstractHSViewChangeVote.nextBase (validator crypto codec) crypto codec)
      (AbstractHSViewChangeVote.nextNode (validator crypto codec) crypto codec)
        ast atr).extra.deadline =
      (AbstractHSViewChangeVote.nextBaseHelper (validator crypto codec) crypto
        codec ast atr).deadline := by
    rw [nextExtra_eq_e _ _ _ _ _ (fun _ hg =>
      AbstractHSViewChangeVote.nextBase_global (validator crypto codec) crypto codec _ _ hg)]
    rfl
  rw [hextP] at hps
  rw [hextD]
  have hl : ast.nodes.length = st.nodes.length := by
    simp [ast, ProofBuilder.interpretStateExtra, ProofBuilder.interpretNodes]
  show interpretDeadline codec cparams st' = _
  by_cases hv : ∃ dest ctx l, tr = .local_ dest ctx l ∧ dest < st.nodes.length ∧
      st.nodes[dest]!.isSome = true
  swap
  · have hn : ∀ g, tr = .global g →
        AbstractHSViewChangeVote.nextBaseHelper (validator crypto codec) crypto
          codec ast atr = ast.extra := by
      intro g hg
      subst hg
      obtain ⟨g', hg'⟩ :=
          NodeStep.filter_global_n (C := HSViewChangeVoteAPI.Context)
          (NN := Nonce) st g
      simp only [AbstractHSViewChangeVote.nextBaseHelper_old, atr, ftr, hg']
    have hloc : ∀ d ctx l, tr = .local_ d ctx l →
        AbstractHSViewChangeVote.nextBaseHelper (validator crypto codec) crypto
          codec ast atr = ast.extra := by
      intro d ctx l hd
      subst hd
      have hn' : ¬ (d < ast.nodes.length ∧ ast.nodes[d]!.isSome = true) := by
        rintro ⟨h1', h2'⟩
        apply hv
        refine ⟨d, ctx, l, rfl, by rw [← hl]; exact h1', ?_⟩
        simp only [ast, ProofBuilder.interpretStateExtra] at h2'
        rw [NodeStep.interpretNodes_get_n codec cparams st d
            (by rw [← hl]; exact h1')] at h2'
        rcases h : st.nodes[d]! with _ | m <;> simp_all
      simp only [AbstractHSViewChangeVote.nextBaseHelper_old, atr, ftr,
        NodeStep.filter_local_n, hn', ↓reduceIte]
    have heq : AbstractHSViewChangeVote.nextBaseHelper (validator crypto codec)
        crypto codec ast atr = ast.extra := by
      rcases tr with g | ⟨d, ctx, l⟩
      · exact hn g rfl
      · exact hloc d ctx l rfl
    rw [heq]
    show _ = interpretDeadline codec cparams st
    by_cases htick : tr = .global .tick ∧
        EnumeratedNetwork.TickOk st.sched st.nodes.length
    · obtain ⟨rfl, hok⟩ := htick
      exact deadline_tick_t crypto (addr := addr) codec cparams st h1 h2 hok
    · exact deadline_other_t crypto (addr := addr) codec cparams st tr hv htick
  obtain ⟨dest, ctx, l, rfl, hd, hs⟩ := hv
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  have hav : dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true := by
    refine ⟨by rw [hl]; exact hd, ?_⟩
    simp only [ast, ProofBuilder.interpretStateExtra]
    rw [NodeStep.interpretNodes_get_n codec cparams st dest hd, hn]; rfl
  have hanode :
      ast.nodes[dest]!.get! = interpretNode codec cparams st dest n := by
    simp only [ast, ProofBuilder.interpretStateExtra]
    rw [NodeStep.interpretNodes_get_n codec cparams st dest hd, hn]; rfl
  simp only [AbstractHSViewChangeVote.nextBaseHelper_old, atr, ftr,
    NodeStep.filter_local_n, hav,
    and_self, ↓reduceIte, AbstractHSViewChangeVote.nextExtra, hanode] at hps ⊢
  rw [← hps]
  simp only [atr, ftr, NodeStep.filter_local_n] at hnodes
  rw [← hnodes]
  simp only [AbstractHSViewChangeVote.proxy, AbstractHSViewChangeVote.summarize]
  have hI' := reachable_invar crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 h2
    hD
  have htime : st'.sched.time = st.sched.time :=
    (NetworkSimplification.nextState_facts crypto
    addr (HSViewChangeVoteImplementation.program.handle codec) st
      (.local_ dest ctx l)).1 (by simp)
  have hdelay : st'.sched.delay = st.sched.delay :=
    (NetworkSimplification.nextState_facts crypto
    addr (HSViewChangeVoteImplementation.program.handle codec) st
      (.local_ dest ctx l)).2.1
  have hnodes' : ast'.nodes = ProofBuilder.interpretNodes interpretNode codec
      cparams st' := rfl
  have hnodesA :
      ast.nodes = ProofBuilder.interpretNodes interpretNode codec cparams st :=
      rfl
  have hpst' : ast'.extra.pstable =
      decide (ProtocolStable codec st'.nodes st'.sched.pendingm) := rfl
  have hdl0 : ast.extra.deadline = interpretDeadline codec cparams st := rfl
  rw [hnodes', hnodesA, hpst', hdl0]
  refine (nextDeadline_eq_t (Private := Private) _ _ _ _ _ _ _ _ _
    (interpretTransition crypto addr codec cparams st (.local_ dest ctx l)) ?F1 ?F2
      ?F3 ?F4 ?F5 ?F6 ?F7
    ?F8 ?F9).symm
  case F1 =>
    intro h
    exact deadline_none_of_delivered_t codec cparams st' (by simpa using h)
  case F2 =>
    intro h hp hm
    exact deadline_is_some_t codec cparams st' (by simpa using h)
      (by simpa using hp) (by simpa using hm)
  case F3 =>
    intro h
    have a := interpretDeadline_not_past codec cparams st' h
    have b := interpretDeadline_upper_bound crypto codec cparams st' hI' h
    show st.sched.time ≤ (interpretDeadline codec cparams st').get! ∧
      (interpretDeadline codec cparams st').get! ≤
        st.sched.time + (st.sched.delay + 1) + (st.sched.delay + 1)
    rw [htime, hdelay] at *
    unfold Time at *
    constructor <;> omega
  case F4 =>
    intro h
    have :=
        no_majority_no_deadline crypto codec cparams st' hI' (by simpa using h)
    exact Option.isNone_iff_eq_none.mp this
  case F5 =>
    intro hst _ _ hd0 hd'
    have hP := (deadline_some_facts_t crypto codec cparams st h2 hd0).1
    have hvcC := contextStep_concrete_t crypto (addr := addr) codec cparams st dest ctx l hd hs
      hcs
    exact decreasing_deadline crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 h2
      hD hI' hst hP trivial hvcC hd0 hd'
  case F6 =>
    intro hd0
    simpa using (deadline_some_facts_t crypto codec cparams st h2 hd0).2
  case F7 =>
    intro hd'
    simpa using (deadline_some_facts_t crypto codec cparams st' hI' hd').1
  case F8 =>
    intro hns hd0 hd'
    have hns' : ¬ st.sched.stable := by
      have : ast.stable = st.sched.stable := rfl
      rw [← this]; simp [hns]
    exact unstable_deadline_le_t crypto (addr := addr) codec cparams st dest ctx l h1
        h2 hD hns' hd0 hd'
  case F9 =>
    intro hm
    simpa using maj_mono_t crypto (addr := addr) codec cparams st (.local_ dest ctx l)
        (by simpa using hm)

theorem send_change_pending_t {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (dest src : Nat) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st) (h3 : st.sched.stable)
    (h4 : dest < st.nodes.length)
    (h5 : src < st.nodes.length ∧ st.nodes[src]!.isSome)
    (h6 : st.nodes[src]!.get!.send ≠ (EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st
        tr).nodes[src]!.get!.send) :
    (pendingVotesBetween codec (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr).sched.pendingm
        dest src).card > 0 := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h5.2
  have hni := h2.1 src h5
  obtain ⟨-, -, i3, -⟩ := hni
  simp only [hn, Option.get!_some] at i3
  by_cases hok : EnumeratedNetwork.TransitionOk st tr ∧ IsLocalAtT tr src
  swap
  · exfalso; apply h6
    rw [nextNode_other_t crypto (addr := addr) codec st tr src hok]
  obtain ⟨hok, hd⟩ := hok
  rcases tr with g | ⟨tdest, ctx, l⟩
  · exact hd.elim
  simp only [IsLocalAtT] at hd
  subst hd
  have hSent :=
    sent_pending_vote_core crypto (addr := addr) codec st (.local_ tdest ctx l) tdest h5.1 h5.2
    (Or.inr h6) h3 hD
  have hcs : dest < crypto.members.size := by
    obtain ⟨hdir, -⟩ := hD _ n (honestNode_iff_getElem!.2 hn)
    rw [show crypto.members.size = n.params.dir.dir.size by rw [hdir]; rfl,
      ← Runtime.Directory.Indexed.size_eq]
    show dest < n.params.size
    rw [i3]; exact h4
  have hpvt : ∀ g vp, (EnumeratedNetwork.Transmission.mk
      (EnumeratedNetwork.rankAddress (crypto.directory addr) dest)
      (codec.enc (HSViewChangeVoteImplementation.Message.vote n.params.id
        (codec.enc (HSViewChangeVoteImplementation.Message.rawVote
          (if n.send.isNone then unwrapCert (if g.isSome then g else
            (if vp.2.2.isSome then some (vp.2.2.get!, vp.2.1) else none))
          else unwrapCert n.send.get!)))
        vp.1))
      [codec.enc (HSViewChangeVoteImplementation.Message.rawVote
          (if n.send.isNone then unwrapCert (if g.isSome then g else
            (if vp.2.2.isSome then some (vp.2.2.get!, vp.2.1) else none))
          else unwrapCert n.send.get!))]) ∈
      pendingVoteTransmissions Nonce codec (crypto.directory addr) n g vp := by
    intro g vp
    simp only [pendingVoteTransmissions, Finset.mem_image, Finset.mem_range]
    exact ⟨dest, by rw [i3]; exact h4, rfl⟩
  have hfin : ∀ ev, ev ∈
      (EnumeratedNetwork.nextState crypto addr (HSViewChangeVoteImplementation.program.handle
      codec) st (.local_ tdest ctx l)).sched.pendingm → ev.src = tdest →
        ev.dest = dest →
      (codec.dec ev.msg).isSome →
      (match codec.dec ev.msg with | some (.vote _ _ _) => True | _ => False) →
      (pendingVotesBetween codec
        (EnumeratedNetwork.nextState crypto addr (HSViewChangeVoteImplementation.program.handle
        codec) st (.local_ tdest ctx l)).sched.pendingm dest
          tdest).card > 0 := by
    intro ev hev hes hed hd1 hd2
    exact Finset.card_pos.2 ⟨ev, by simp only [pendingVotesBetween,
                                     Finset.mem_filter]; exact
        ⟨hev, hes, hed, hd1, hd2⟩⟩
  rcases l with _ | etime | ⟨created, lsrc, lmsg, presigs⟩
  · exfalso; apply h6
    rw [local_stepNode_t crypto (addr := addr) codec st tdest ctx _ n h5.1 hn hok hD, hn,
      Option.get!_some, Option.get!_some]
    simp only [HSViewChangeVoteImplementation.handleHelper,
        EnumeratedNetwork.transitionEvent]
    split <;> (try split) <;> rfl
  · simp only at hSent
    rw [hn, Option.get!_some] at hSent
    have hx := hpvt (ctx.getPrepareCertificate ()) (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st
      (EnumeratedNetwork.Transition.local_ tdest ctx (EnumeratedNetwork.LocalTransition.timeout
          etime))).nodes[tdest]!.get!.vproof.get!
    have hev : _ ∈ EnumeratedNetwork.transmitMessages crypto _ _ tdest st.sched.time :=
        (EnumeratedNetwork.mem_transmitMessages _ _ _ _ _ _).2
          ⟨_, hx, dest, EnumeratedNetwork.resolve_rankAddress _ hcs, rfl⟩
    have hev' := Finset.mem_union_right st.sched.pendingm hev
    replace hev' := hSent hev'
    refine hfin _ hev' rfl rfl ?_ ?_
    · simp [dec_enc h1]
    · simp [dec_enc h1]
  · simp only at hSent
    rw [hn, Option.get!_some] at hSent
    have hx := hpvt (ctx.getPrepareCertificate ()) (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st
      (EnumeratedNetwork.Transition.local_ tdest ctx
        (EnumeratedNetwork.LocalTransition.message created lsrc lmsg
        presigs))).nodes[tdest]!.get!.vproof.get!
    have hev : _ ∈ EnumeratedNetwork.transmitMessages crypto _ _ tdest st.sched.time :=
        (EnumeratedNetwork.mem_transmitMessages _ _ _ _ _ _).2
          ⟨_, hx, dest, EnumeratedNetwork.resolve_rankAddress _ hcs, rfl⟩
    have hev' := Finset.mem_union_right
      (st.sched.pendingm \ {(EnumeratedNetwork.MessageEvent.mk created tdest
      lsrc lmsg (EnumeratedNetwork.presigsMessages presigs))}) hev
    replace hev' := hSent hev'
    refine hfin _ hev' rfl rfl ?_ ?_
    · simp [dec_enc h1]
    · simp [dec_enc h1]

theorem votes_mono_t {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (i src : Nat) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto codec cparams st) (hD : NodesAtDir crypto addr st)
    (hi : i < st.nodes.length) (hs : st.nodes[i]!.isSome)
    (hm : src ∈ st.nodes[i]!.get!.votes) : src ∈ (EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st
      tr).nodes[i]!.get!.votes := by
  have hI' := reachable_invar crypto (addr := addr) codec cparams st tr h1 h2 hD
  obtain ⟨hl', hs', -, -, hvs⟩ := nextNode_step_t crypto (addr := addr) codec st tr i hi hs
  have hk := (h2.1 i ⟨hi, hs⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk' := (hI'.1 i
      ⟨by rw [hl']; exact hi, hs'⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hm1 :
      src ∈ HSViewChangeVoteImplementation.voterIDs st.nodes[i]!.get!.voters := by
    rw [hk]; simpa using hm
  have hm2 : src ∈ HSViewChangeVoteImplementation.voterIDs
      (EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st
        tr).nodes[i]!.get!.voters := by
    rcases hvs with h | ⟨x, h⟩
    · rw [h]; exact hm1
    · rw [h, voterIDs_union]; exact Finset.mem_union_left _ hm1
  rw [hk'] at hm2; simpa using hm2
theorem perturb_of_send_change_t {Private Message Nonce : Type}
    (vv : AbstractHSViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHSViewChangeVote.StateProxy Private)
    (tr : AbstractHSViewChangeVote.Transition Private Nonce)
    (h : (AbstractHSViewChangeVote.nextNodeLocal vv crypto codec sp tr).send ≠
        sp.node.send) :
    AbstractHSViewChangeVote.PerturbProtocolStable vv crypto codec sp tr := by
  by_contra hp
  apply h
  have h1 : ¬ AbstractHSViewChangeVote.NodeFirstSendOk sp tr :=
      fun hf => hp (Or.inl hf)
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨dest, ctx, l⟩
  · simp [AbstractHSViewChangeVote.nextNodeLocal,
      AbstractHSViewChangeVote.InterruptWakeOk, AbstractHSViewChangeVote.TimeoutOk]
  rcases l with _ | t | ⟨created, lsrc, lmsg, presigs⟩
  · simp only [AbstractHSViewChangeVote.nextNodeLocal]
    split_ifs <;> (try split) <;> simp_all [AbstractHSViewChangeVote.TimeoutOk]
  · simp only [AbstractHSViewChangeVote.nextNodeLocal,
        AbstractHSViewChangeVote.InterruptWakeOk]
    split_ifs <;> simp_all
  · simp only [AbstractHSViewChangeVote.PerturbProtocolStable,
        EnumeratedNetwork.transitionEvent] at hp
    simp only [AbstractHSViewChangeVote.nextNodeLocal,
      AbstractHSViewChangeVote.InterruptWakeOk,
      AbstractHSViewChangeVote.TimeoutOk, EnumeratedNetwork.transitionEvent]
    simp only [false_and, ↓reduceIte, ite_send_t, ite_self]
    exact ite_keep_t _ _ (fun hA hC => hp (Or.inr ⟨hA.1, hA.2.2.1, hA.2.1, hC⟩))
theorem protocolStable_step_t {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st)
    (hP : ProtocolStable codec st.nodes st.sched.pendingm)
    (hvc : ∀ d ctx l, tr = .local_ d ctx l → d < st.nodes.length →
      st.nodes[d]!.isSome → ValidContext st.nodes ctx)
    (hns : ¬ st.sched.stable → ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
      st.nodes[i]!.get!.send = (EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st
          tr).nodes[i]!.get!.send) :
    ProtocolStable codec (EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr).nodes
      (EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st
        tr).sched.pendingm := by
  intro src dest ⟨hsl', hss', hdl', hds', hsend', _⟩
  have hl' := NodeStep.ns_length_n (addr := addr) crypto codec st tr
  have hss : st.nodes[src]!.isSome := by
    rw [← NodeStep.ns_is_some_n crypto (addr := addr) codec st tr src]; exact hss'
  have hds : st.nodes[dest]!.isSome := by
    rw [← NodeStep.ns_is_some_n crypto (addr := addr) codec st tr dest]; exact hds'
  have hsl : src < st.nodes.length := by rw [← hl']; exact hsl'
  have hdl : dest < st.nodes.length := by rw [← hl']; exact hdl'
  by_cases hm : src ∈ st.nodes[dest]!.get!.votes
  · right; exact votes_mono_t crypto (addr := addr) codec cparams st tr dest src
        h1 h2 hD hdl hds hm
  by_cases hsv : st.nodes[src]!.get!.send.isSome
  · have hvs := (h2.1 src ⟨hsl, hss⟩).2.2.2.2.2.2.2.2.1 hsv
    rcases hP src dest ⟨hsl, hss, hdl, hds, hsv, hvs⟩ with hc | hc
    swap
    · exact absurd hc hm
    obtain ⟨evt, hevt⟩ := Finset.card_pos.1 hc
    by_cases hin' : evt ∈ pendingVotesBetween codec (EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st
          tr).sched.pendingm dest src
    · left; exact Finset.card_pos.2 ⟨evt, hin'⟩
    right
    have hshape :=
      receive_pending_vote_shape crypto (addr := addr) codec cparams st tr evt dest
      src h2.2.2.1 hevt hin'
    rcases tr with g | ⟨d, ctx, l⟩
    · exact hshape.elim
    rcases l with _ | _ | _
    · exact hshape.elim
    · exact hshape.elim
    obtain ⟨rfl, -⟩ := hshape
    exact (receive_pending_vote crypto (addr := addr) codec cparams st _ evt dest src h1 h2.1
      h2.2.2.1 hevt hin' (hvc dest ctx _ rfl hdl hds) hdl hds hsl hm hss
      hD).2.2
  · have hch : st.nodes[src]!.get!.send ≠ (EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st
          tr).nodes[src]!.get!.send := by
      intro he; rw [he] at hsv; exact hsv hsend'
    by_cases hst : st.sched.stable
    · left
      exact send_change_pending_t crypto (addr := addr) codec cparams st tr dest src h1 h2 hD
          hst
          hdl ⟨hsl, hss⟩ hch
    · exact absurd (hns hst src hsl hss) hch
theorem protocolStable_other_t {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (hv : ¬ ∃ dest ctx l, tr = .local_ dest ctx l ∧ dest < st.nodes.length ∧
      st.nodes[dest]!.isSome = true) :
    (ProtocolStable codec (EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr).nodes
      (EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st
        tr).sched.pendingm ↔
          ProtocolStable codec st.nodes st.sched.pendingm) := by
  have key : (EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st
        tr).nodes = st.nodes ∧
      ∀ dest src, dest < st.nodes.length → st.nodes[dest]!.isSome →
        pendingVotesBetween codec (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st
            tr).sched.pendingm dest src =
        pendingVotesBetween codec st.sched.pendingm dest src := by
    rcases tr with g | ⟨d, ctx, l⟩
    · rcases g <;> (unfold EnumeratedNetwork.nextState; split_ifs <;> simp)
    · have hnok : ¬ EnumeratedNetwork.TransitionOk st
          (.local_ d ctx l : HSViewChangeNetwork.Transition Nonce) :=
        fun h => hv ⟨d, ctx, l, rfl, h.1, h.2.1⟩
      unfold EnumeratedNetwork.nextState
      rw [dite_eq_left_of_eq_true (eq_true hnok)]
      rcases l with _ | t | ⟨created, lsrc, lmsg, presigs⟩
      · simp
      · simp only [EnumeratedNetwork.schedHandle]
        refine ⟨trivial, fun _ _ _ _ => ?_⟩
        split_ifs <;> rfl
      · refine ⟨rfl, fun dest src hd hs => ?_⟩
        have hne : d ≠ dest := by rintro rfl; exact hv ⟨d, ctx, _, rfl, hd, hs⟩
        ext e
        simp only [EnumeratedNetwork.schedHandle, pendingVotesBetween, Finset.mem_filter,
          Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨h, h'⟩
        · rintro ⟨h, h'⟩
          refine ⟨⟨h, fun he => hne ?_⟩, h'⟩
          rw [← h'.2.1, he]
  obtain ⟨hn, hp⟩ := key
  unfold ProtocolStable TransmissionLive
  rw [hn]
  constructor
  · intro H src dest hc
    have := H src dest hc
    rwa [hp dest src hc.2.2.1 hc.2.2.2.1] at this
  · intro H src dest hc
    rw [hp dest src hc.2.2.1 hc.2.2.2.1]
    exact H src dest hc

theorem reachable_extra_nextProtocolStable {Nonce : Type}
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

    AbstractHSViewChangeVote.ContextStep ast atr →
    ast'.nodes = AbstractHSViewChangeVote.nextNodes (validator crypto codec)
        crypto codec ast atr
    →
    ast'.extra.pstable = (ProofBuilder.next AbstractHSViewChangeVote.TickOk
      (AbstractHSViewChangeVote.nextBase (validator crypto codec) crypto codec)
      (AbstractHSViewChangeVote.nextNode (validator crypto codec) crypto codec)
        ast atr).extra.pstable := by
  intro ast ftr atr st' ast' hcs _hnodes
  have hext : (ProofBuilder.next AbstractHSViewChangeVote.TickOk
      (AbstractHSViewChangeVote.nextBase (validator crypto codec) crypto codec)
      (AbstractHSViewChangeVote.nextNode (validator crypto codec) crypto codec)
        ast atr).extra.pstable =
      (AbstractHSViewChangeVote.nextBaseHelper (validator crypto codec) crypto
        codec ast atr).pstable := by
    rw [nextExtra_eq_e _ _ _ _ _ (fun _ hg =>
      AbstractHSViewChangeVote.nextBase_global (validator crypto codec) crypto codec _ _ hg)]
    rfl
  rw [hext]
  have hl : ast.nodes.length = st.nodes.length := by
    simp [ast, ProofBuilder.interpretStateExtra, ProofBuilder.interpretNodes]
  show decide (ProtocolStable codec st'.nodes st'.sched.pendingm) = _
  by_cases hv : ∃ dest ctx l, tr = .local_ dest ctx l ∧ dest < st.nodes.length ∧
      st.nodes[dest]!.isSome = true
  swap
  · have hn : ∀ g, tr = .global g →
        AbstractHSViewChangeVote.nextBaseHelper (validator crypto codec) crypto
          codec ast atr = ast.extra := by
      intro g hg
      subst hg
      obtain ⟨g', hg'⟩ :=
          NodeStep.filter_global_n (C := HSViewChangeVoteAPI.Context)
          (NN := Nonce) st g
      simp only [AbstractHSViewChangeVote.nextBaseHelper_old, atr, ftr, hg']
    have hloc : ∀ d ctx l, tr = .local_ d ctx l →
        AbstractHSViewChangeVote.nextBaseHelper (validator crypto codec) crypto
          codec ast atr = ast.extra := by
      intro d ctx l hd
      subst hd
      have hn' : ¬ (d < ast.nodes.length ∧ ast.nodes[d]!.isSome = true) := by
        rintro ⟨h1', h2'⟩
        apply hv
        refine ⟨d, ctx, l, rfl, by rw [← hl]; exact h1', ?_⟩
        simp only [ast, ProofBuilder.interpretStateExtra] at h2'
        rw [NodeStep.interpretNodes_get_n codec cparams st d
            (by rw [← hl]; exact h1')] at h2'
        rcases h : st.nodes[d]! with _ | m <;> simp_all
      simp only [AbstractHSViewChangeVote.nextBaseHelper_old, atr, ftr,
        NodeStep.filter_local_n, hn', ↓reduceIte]
    have heq : AbstractHSViewChangeVote.nextBaseHelper (validator crypto codec)
        crypto codec ast atr = ast.extra := by
      rcases tr with g | ⟨d, ctx, l⟩
      · exact hn g rfl
      · exact hloc d ctx l rfl
    rw [heq]
    show _ = decide (ProtocolStable codec st.nodes st.sched.pendingm)
    exact decide_eq_decide.mpr (protocolStable_other_t crypto (addr := addr) codec st tr hv)
  obtain ⟨dest, ctx, l, rfl, hd, hs⟩ := hv
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  have hav : dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true := by
    refine ⟨by rw [hl]; exact hd, ?_⟩
    simp only [ast, ProofBuilder.interpretStateExtra]
    rw [NodeStep.interpretNodes_get_n codec cparams st dest hd, hn]; rfl
  have hanode :
      ast.nodes[dest]!.get! = interpretNode codec cparams st dest n := by
    simp only [ast, ProofBuilder.interpretStateExtra]
    rw [NodeStep.interpretNodes_get_n codec cparams st dest hd, hn]; rfl
  simp only [AbstractHSViewChangeVote.nextBaseHelper_old, atr, ftr,
    NodeStep.filter_local_n, hav,
    and_self, ↓reduceIte, AbstractHSViewChangeVote.nextExtra, hanode]
  show _ = (_ || decide (ProtocolStable codec st'.nodes st'.sched.pendingm))
  by_cases hP' : ProtocolStable codec st'.nodes st'.sched.pendingm
  · simp [hP']
  simp only [hP', decide_false, Bool.or_false]
  symm
  simp only [Bool.and_eq_false_iff]
  by_contra hc
  simp only [not_or, Bool.not_eq_false] at hc
  obtain ⟨hps, hstp⟩ := hc
  apply hP'
  have hPst : ProtocolStable codec st.nodes st.sched.pendingm := by
    simpa [ast, ProofBuilder.interpretStateExtra, interpretExtra,
      AbstractHSViewChangeVote.proxy] using hps
  have hvcC := contextStep_concrete_t crypto (addr := addr) codec cparams st dest ctx l hd hs
    hcs
  refine protocolStable_step_t crypto (addr := addr) codec cparams st _ h1 h2 hD hPst
    (fun d ctx' l' he _ _ => by cases he; exact hvcC) ?_
  intro hns i hi his
  have hnp : ¬ AbstractHSViewChangeVote.PerturbProtocolStable
      (validator crypto codec) crypto codec
      (AbstractHSViewChangeVote.proxy (validator crypto codec) ast
          (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
        (interpretNode codec cparams st dest n))
      ({ base := .local_ dest ctx l,
         abs := interpretTransition crypto addr codec cparams st
           (.local_ dest ctx l) } :
        AbstractHSViewChangeVote.Transition Private Nonce) := by
    intro hpt
    have : (AbstractHSViewChangeVote.proxy (validator crypto codec) ast
          (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
        (interpretNode codec cparams st dest n)).stable = st.sched.stable := rfl
    simp only [this, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hstp
    rcases hstp with h | h
    · exact hns h
    · exact h hpt
  by_cases hok : EnumeratedNetwork.TransitionOk st
      (.local_ dest ctx l : HSViewChangeNetwork.Transition Nonce) ∧
      IsLocalAtT (.local_ dest ctx l : HSViewChangeNetwork.Transition Nonce) i
  · obtain ⟨-, hat⟩ := hok
    simp only [IsLocalAtT] at hat
    subst hat
    obtain ⟨n', hn', heq⟩ :=
        NodeStep.dest_step_n crypto (addr := addr) codec cparams st dest ctx l n h1 h2 hD hd hn
    have hs' := congrArg AbstractHSViewChangeVote.Node.send heq
    simp only [AbstractHSViewChangeVote.nextNode, ↓reduceIte] at hs'
    rw [hn, hn', Option.get!_some, Option.get!_some]
    by_contra hne
    apply hnp
    apply perturb_of_send_change_t
    rw [← hs']
    simpa [interpretNode, AbstractHSViewChangeVote.proxy] using Ne.symm hne
  · rw [nextNode_other_t crypto (addr := addr) codec st _ i hok]

theorem reachable_extra_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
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

    AbstractHSViewChangeVote.ContextStep ast atr →
    ast'.extra = (ProofBuilder.next AbstractHSViewChangeVote.TickOk
      (AbstractHSViewChangeVote.nextBase (validator crypto codec) crypto codec)
      (AbstractHSViewChangeVote.nextNode (validator crypto codec) crypto codec)
        ast atr).extra := by
  intro ast ftr atr st' ast' hcs
  have hNN : ast'.nodes = (ProofBuilder.next AbstractHSViewChangeVote.TickOk
      (AbstractHSViewChangeVote.nextBase (validator crypto codec) crypto codec)
      (AbstractHSViewChangeVote.nextNode (validator crypto codec) crypto codec)
        ast atr).nodes :=
    reachable_node_next crypto (addr := addr) codec cparams st tr h1 h2 hD
  have hnodes : ast'.nodes =
      AbstractHSViewChangeVote.nextNodes (validator crypto codec) crypto
        codec ast atr :=
    hNN.trans (abs_nodes_bridge_e crypto (addr := addr) codec cparams st tr)
  have hpc := reachable_extra_nextPrepareCertificates crypto (addr := addr) codec cparams st
      tr h1 h2 hD hnodes
  have hps :=
      reachable_extra_nextProtocolStable crypto (addr := addr) codec cparams st tr h1 h2 hD hcs
        hnodes
  have hdl := reachable_extra_nextDeadline crypto (addr := addr) codec cparams st tr h1
      h2 hD hcs ⟨hnodes, hps⟩
  have hextPar : (ProofBuilder.next AbstractHSViewChangeVote.TickOk
      (AbstractHSViewChangeVote.nextBase (validator crypto codec) crypto codec)
      (AbstractHSViewChangeVote.nextNode (validator crypto codec) crypto codec)
        ast atr).extra.params =
      (AbstractHSViewChangeVote.nextBaseHelper (validator crypto codec) crypto
        codec ast atr).params := by
    rw [nextExtra_eq_e _ _ _ _ _ (fun _ hg =>
      AbstractHSViewChangeVote.nextBase_global (validator crypto codec) crypto codec _ _ hg)]
    rfl
  have hextPriv : (ProofBuilder.next AbstractHSViewChangeVote.TickOk
      (AbstractHSViewChangeVote.nextBase (validator crypto codec) crypto codec)
      (AbstractHSViewChangeVote.nextNode (validator crypto codec) crypto codec)
        ast atr).extra.priv =
      (AbstractHSViewChangeVote.nextBaseHelper (validator crypto codec) crypto
        codec ast atr).priv := by
    rw [nextExtra_eq_e _ _ _ _ _ (fun _ hg =>
      AbstractHSViewChangeVote.nextBase_global (validator crypto codec) crypto codec _ _ hg)]
    rfl
  have hpar :
      ast'.extra.params = (ProofBuilder.next AbstractHSViewChangeVote.TickOk
      (AbstractHSViewChangeVote.nextBase (validator crypto codec) crypto codec)
      (AbstractHSViewChangeVote.nextNode (validator crypto codec) crypto codec)
        ast atr).extra.params := by
    rw [hextPar]
    have hp : ast'.extra.params = ast.extra.params :=
        params_step_e crypto (addr := addr) codec st tr
    rw [hp]
    simp only [AbstractHSViewChangeVote.nextBaseHelper_old]
    split
    · rfl
    · split_ifs <;> rfl
  have hpriv :
      ast'.extra.priv = (ProofBuilder.next AbstractHSViewChangeVote.TickOk
      (AbstractHSViewChangeVote.nextBase (validator crypto codec) crypto codec)
      (AbstractHSViewChangeVote.nextNode (validator crypto codec) crypto codec)
        ast atr).extra.priv := by
    rw [hextPriv]
    by_cases hv : ∃ dest ctx l, tr = .local_ dest ctx l ∧
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · obtain ⟨dest, ctx, l, rfl, hd, hs⟩ := hv
      have hav : dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true := by
        have hl : ast.nodes.length = st.nodes.length := by
          simp [ast, ProofBuilder.interpretStateExtra,
              ProofBuilder.interpretNodes]
        refine ⟨by rw [hl]; exact hd, ?_⟩
        simp only [ast, ProofBuilder.interpretStateExtra]
        rw [NodeStep.interpretNodes_get_n codec cparams st dest hd]
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
        rw [hn]; rfl
      simp only [AbstractHSViewChangeVote.nextBaseHelper_old, atr, ftr,
        NodeStep.filter_local_n, hav,
        and_self, ↓reduceIte, AbstractHSViewChangeVote.nextExtra,
          AbstractHSViewChangeVote.proxy,
        validator]
      have hm := priv_mono_e (addr := addr) crypto codec st (.local_ dest ctx l)
      simp only [ast, ProofBuilder.interpretStateExtra, interpretExtra,
        interpretTransition, nextPrivate]
      simp only [hm, ↓reduceIte]
      rfl
    · have hns : ∀ dest ctx l, tr = .local_ dest ctx l →
          ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :=
        fun dest ctx l h hc => hv ⟨dest, ctx, l, h, hc⟩
      obtain ⟨hn1, hn2⟩ := no_step_e crypto (addr := addr) codec st tr hns
      have : ast'.extra.priv = ast.extra.priv := by
        simp only [ast', ast, ProofBuilder.interpretStateExtra, interpretExtra]
        simp only [st'] at hn1 hn2 ⊢
        rw [hn1, hn2]
      rw [this]
      have hl : ast.nodes.length = st.nodes.length := by
        simp
            [ast, ProofBuilder.interpretStateExtra, ProofBuilder.interpretNodes]
      rcases tr with g | ⟨dest, ctx, l⟩
      · obtain ⟨g', hg'⟩ :=
          NodeStep.filter_global_n (C := HSViewChangeVoteAPI.Context)
          (NN := Nonce) st g
        simp only [AbstractHSViewChangeVote.nextBaseHelper_old, atr, ftr, hg']
      · have hnv :
            ¬ (dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true) := by
          rintro ⟨hd, hs⟩
          apply hns dest ctx l rfl
          refine ⟨by rw [← hl]; exact hd, ?_⟩
          simp only [ast, ProofBuilder.interpretStateExtra] at hs
          rw [NodeStep.interpretNodes_get_n codec cparams st dest
              (by rw [← hl]; exact hd)] at hs
          rcases hn : st.nodes[dest]! with _ | n
          · rw [hn] at hs; simp at hs
          · simp
        simp only [AbstractHSViewChangeVote.nextBaseHelper_old, atr, ftr,
          NodeStep.filter_local_n, hnv, ↓reduceIte]
  have hent := reachable_extra_entryreach crypto (addr := addr) codec cparams st tr h1 h2
    hD hnodes (reachable_invar crypto (addr := addr) codec cparams st tr h1 h2 hD).2.2.1
  revert hpc hps hdl hpar hpriv hent
  generalize ast'.extra = a
  generalize (ProofBuilder.next AbstractHSViewChangeVote.TickOk
      (AbstractHSViewChangeVote.nextBase (validator crypto codec) crypto codec)
      (AbstractHSViewChangeVote.nextNode (validator crypto codec) crypto codec)
        ast atr).extra = b
  intro e1 e2 e3 e4 e5 e6
  cases a; cases b
  simp only at e1 e2 e3 e4 e5 e6
  subst e1 e2 e3 e4 e5 e6
  rfl

end HSViewChangeRemoveNetwork
