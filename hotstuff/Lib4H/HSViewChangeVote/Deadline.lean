import Lib4H.HSViewChangeVote.Context
import Lib4H.HSViewChangeVote.ReachableNode

open Runtime (NodeID Time Signature)
open ProtocolDefinitions (ViewValue)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace HSViewChangeRemoveNetwork

theorem seqHonest_interp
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
    rcases h : st.nodes[i]'hi with _ | n <;> simp_all

theorem interpretNodes_get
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
  rcases h : st.nodes[i]'hi with _ | n <;> simp_all

theorem nodesSent_interp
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
  rcases h : st.nodes[i]'hi with _ | n <;> simp_all [interpretNode]

theorem seqHonest_get {T : Type} (nodes : List (Option T)) (i : Nat)
    (hi : i < nodes.length) :
    (AbstractHSViewChangeVote.seqHonest nodes)[i]! = nodes[i]!.isSome := by
  rw [getElem!_pos _ i
    (by simpa [AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes] using hi),
    getElem!_pos _ i hi]
  simp [AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes]

theorem max_le_of (xs : Finset Nat) (b : Nat) (h : ∀ x ∈ xs, x ≤ b) :
    Set_.max_ xs ≤ b := by
  have hM := Set_.max_spec xs
  split at hM
  · omega
  · exact h _ hM.1

theorem min_zero_of (xs : Finset Nat) (h : ∀ x ∈ xs, x = 0) :
    Set_.min_ xs = 0 := by
  have hM := Set_.min_spec xs
  split at hM
  · exact hM
  · exact h _ hM.1

theorem sourceDeadlines_get
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (delay : Time) (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (HSViewChangeVoteImplementation.Node LazySignature)))
    (dest : NodeID) (src : Nat) (hsrc : src < nodes.length) :
    (sourceDeadlines codec delay pendingm nodes dest)[src]! =
      if nodes[src]!.isSome ∧ dest < nodes.length ∧ nodes[dest]!.isSome ∧
          src ∈ nodes[dest]!.get!.votes then
        some 0
      else if nodes[src]!.isSome ∧
          (firstPendingVoteBetween codec pendingm nodes dest src).isSome then
        some
            (firstPendingVoteBetween codec pendingm nodes dest src).get!.created
      else
        none := by
  rw [getElem!_pos _ src (by simpa [sourceDeadlines] using hsrc),
      getElem!_pos nodes src hsrc]
  simp only [sourceDeadlines, Dafny.Seq.getElem_gen, Fin.getElem_fin]

theorem sourceDeadlines_length
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (delay : Time) (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (HSViewChangeVoteImplementation.Node LazySignature)))
    (dest : NodeID) : (sourceDeadlines codec delay pendingm nodes dest).length =
      nodes.length := by
  simp [sourceDeadlines]

theorem in_majorityTimeBoundSet (honest : Nat)
    (times : List (Option Time)) (x : Nat)
    (h : x ∈ majorityTimeBoundSet honest times) :
    ∃ id, id < times.length ∧ times[id]!.isSome ∧
      (majorityTimeBounds honest times)[id]! = true ∧ x = times[id]!.get! := by
  simp only [majorityTimeBoundSet, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range] at h
  obtain ⟨id, ⟨hid, -, hb, hs⟩, rfl⟩ := h
  exact ⟨id, by simpa [majorityTimeBounds] using hid, hs, hb, rfl⟩

theorem firstPendingVoteBetween_no_pending
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message) (nodes : List
        (Option (HSViewChangeVoteImplementation.Node LazySignature)))
    (dest src : NodeID) :
    (firstPendingVoteBetween codec ∅ nodes dest src).isNone := by
  simp [firstPendingVoteBetween, pendingVotesBetween]

theorem supermajority_honest {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (h : Invar crypto codec cparams st) :
    let nodes := ProofBuilder.interpretNodes interpretNode codec cparams st
    Quorum.supermajority nodes.length
      (Partition.count (AbstractHSViewChangeVote.seqHonest nodes)) := by
  intro nodes
  have h4 := h.2.2.2
  simp only [nodes, seqHonest_interp]
  simpa [ProofBuilder.interpretNodes] using h4

theorem schedHandle_pending_sub {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (tr : EnumeratedNetwork.Transition Context Nonce) :
    (EnumeratedNetwork.schedHandle st.sched tr).pendingm ⊆
      (EnumeratedNetwork.nextState crypto addr handle st tr).sched.pendingm := by
  have := NetworkSimplification.next_sched crypto addr handle st tr
  simp only [EnumeratedNetwork.next] at this
  rcases this with h1 | ⟨buf, src, h1⟩ | ⟨h2, h1⟩ | ⟨h2, _, h1⟩
  · rw [h1]
  · rw [h1]
    unfold EnumeratedNetwork.schedTransmit
    split
    · exact Finset.subset_union_left
    · exact subset_refl _
  · subst h2; rw [h1]; simp [EnumeratedNetwork.schedHandle]
  · subst h2; rw [h1]; simp [EnumeratedNetwork.schedHandle]

theorem receive_pending_vote_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h2 : evt ∈ pendingVotesBetween codec st.sched.pendingm id src) (h3 :
      let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
      evt ∉ pendingVotesBetween codec st'.sched.pendingm id src) :
    ∃ ctx presigs, tr =
      .local_ id ctx (.message evt.created src evt.msg presigs) ∧
      EnumeratedNetwork.presigsMessages presigs = evt.sigs := by
  simp only [pendingVotesBetween, Finset.mem_filter] at h2 h3
  obtain ⟨hin, hsrc, hdest, hp⟩ := h2
  have hout : evt ∉ (EnumeratedNetwork.schedHandle st.sched tr).pendingm := fun h =>
    h3 ⟨schedHandle_pending_sub crypto (addr := addr) _ st tr h, hsrc, hdest, hp⟩
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact absurd (by simpa [EnumeratedNetwork.schedHandle] using hin) hout
  · rcases l with _ | time | ⟨created, lsrc, msg, presigs⟩
    · exact absurd (by simpa [EnumeratedNetwork.schedHandle] using hin) hout
    · refine absurd ?_ hout
      simp only [EnumeratedNetwork.schedHandle]
      split_ifs <;> exact hin
    · simp only [EnumeratedNetwork.schedHandle, Finset.mem_sdiff,
        Finset.mem_singleton, not_and, not_not] at hout
      have := hout hin
      subst this
      simp only at hsrc hdest
      subst hsrc hdest
      exact ⟨ctx, presigs, rfl, rfl⟩

theorem receive_pending_vote_shape {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h1 : PendingMessagesInvar codec st)
    (h2 : evt ∈ pendingVotesBetween codec st.sched.pendingm id src) (h3 :
      let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
      evt ∉ pendingVotesBetween codec st'.sched.pendingm id src) :
    match tr with
    | .local_ dest _ (.message _ lsrc _ _) => id = dest ∧ src = lsrc
    | _ => False := by
  obtain ⟨ctx, presigs, rfl, -⟩ :=
      receive_pending_vote_step crypto (addr := addr) codec st tr evt id src h2 h3
  exact ⟨rfl, rfl⟩

theorem nextState_local_eq {Node Context Nonce : Type}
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

theorem dec_enc {T : Type} [DecidableEq T] {codec : Codec.Bytes T}
    (h : Codec.Invertible codec)
    (x : T) : codec.dec (codec.enc x) = some x := by
  simpa [Codec.invertibleFor] using h x

private theorem ite_mono_d {α : Type} (P : α → Prop) (c : Prop)
    [Decidable c] (a b : α) (ha : P a) (hb : P b) : P (if c then a else b) := by
  split <;> assumption

private theorem ite_some_d {β : Type} (o : Option β) (x : β) :
    (if o.isSome = true then o else some x).isSome = true := by
  split <;> simp_all

theorem receive_pending_vote_alternate_aux {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec) (h2 : NodesInvar crypto codec st)
    (h3 : PendingMessagesInvar codec st)
    (h4 : evt ∈ pendingVotesBetween codec st.sched.pendingm id src)
    (h5 : match tr with | .local_ .. => True | _ => False)
    (h6 : match tr with | .local_ _ _ (.message ..) => True | _ => False)
    (h7 : match tr with | .local_ dest _ _ => id = dest | _ => True)
    (h8 : match tr with | .local_ _ _ (.message _ lsrc _ _) => src =
                         lsrc | _ => True)
    (h9 : match tr with | .local_ _ _ (.message _ _ lmsg _) => lmsg =
                         evt.msg | _ => True)
    (h10 : match tr with
      | .local_ _ _ (.message lcreated _ _ _) => lcreated = evt.created
      | _ => True)
    (h11 : match tr with
      | .local_ _ _ (.message _ _ _ lpresigs) =>
          EnumeratedNetwork.presigsMessages lpresigs = evt.sigs
      | _ => True)
    (h12 : match tr with | .local_ _ ctx _ => ValidContext st.nodes
                          ctx | _ => True)
    (h13 : id < st.nodes.length)
    (h14 : st.nodes[id]!.isSome)
    (h15 : src < st.nodes.length)
    (h16 : src ∉ st.nodes[id]!.get!.votes)
    (h17 : st.nodes[src]!.isSome) (hD : NodesAtDir crypto addr st) :
    let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    let node' := st'.nodes[id]!.get!
    node'.vproof.isSome ∧
    src ∈ node'.votes := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h5.elim
  rcases l with _ | _ | ⟨created, lsrc, msg, presigs⟩
  · exact h6.elim
  · exact h6.elim
  simp only at h7 h8 h9 h10 h11 h12
  subst h7 h8 h9
  have h4' := h4
  simp only [pendingVotesBetween, Finset.mem_filter] at h4'
  obtain ⟨hin, hesrc, hedest, -, hisv⟩ := h4'
  obtain ⟨-, -, -, hinv⟩ := h3 evt hin
  rw [hesrc] at hinv
  obtain ⟨-, hvp, hrest⟩ := hinv ⟨h15, h17⟩
  obtain ⟨-, hsend, hmsg, hsigs⟩ := hrest.resolve_right (fun ⟨he, _⟩ => by
    rw [he, dec_enc h1] at hisv; exact hisv)
  have hok : EnumeratedNetwork.TransitionOk st
      (EnumeratedNetwork.Transition.local_ (Nonce := Nonce) id ctx
          (.message created src evt.msg presigs)) :=
    ⟨h13, h14, trivial⟩
  rw [nextState_local_eq crypto (addr := addr) _ st id ctx _ hok]
  simp only
  rw [getElem!_pos _ id (by simpa using h13), List.getElem_set_self,
      Option.get!_some]
  have hnd : st.nodes[id]!.get hok.2.1 = st.nodes[id]!.get! := by
    rw [Option.get_eq_get!]
  rw [hnd]
  simp only [HSViewChangeVoteImplementation.program]
  rw [handle_procedures_at crypto (addr := addr) codec st hD id _
    (by cases h : st.nodes[id]! <;> simp_all)]
  have hinvid := h2 id ⟨h13, h14⟩
  have hinvsrc := h2 src ⟨h15, h17⟩
  have hctx := h12 src ⟨h15, h17⟩
  generalize hnode : st.nodes[id]!.get! = node at h16 hinvid
  generalize hsn : st.nodes[src]!.get! = sn at hsend hvp hmsg hsigs hinvsrc hctx
  have hdec :
      codec.dec evt.msg = some (.vote src (codec.enc (rawVote sn.send.get!))
      sn.vproof.get!.1) := by rw [hmsg, dec_enc h1]
  have hdecraw : codec.dec (codec.enc (rawVote sn.send.get!)) =
      some (.rawVote (unwrapCert sn.send.get!)) := by rw [dec_enc h1]; rfl
  have hplen : presigs.length = 1 := by
    have := EnumeratedNetwork.presigsMessages_spec presigs
    rw [h11, hsigs] at this
    simp at this
    omega
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hplen
  have hp0 : p.1 = codec.enc (rawVote sn.send.get!) := by
    simpa [EnumeratedNetwork.presigsMessages, Dafny.Seq.gen, hsigs] using h11
  simp only [HSViewChangeVoteImplementation.handleHelper,
    EnumeratedNetwork.transitionEvent, hdec, hdecraw]
  have hsize : ¬ src ≥ node.params.size := by
    rw [hinvid.2.2.1]; unfold NodeID at *; omega
  have hsm : EnumeratedNetwork.signMessages crypto [p] src =
      [crypto.sig (src, p.1, p.2)] := by
    simp [EnumeratedNetwork.signMessages, Dafny.Seq.gen]
  obtain ⟨-, -, -, -, -, -, -, hsigned, -⟩ := hinvsrc
  have hsigned := hsigned hsend
  have hver :
      EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed src
      (codec.enc (rawVote sn.send.get!)) (crypto.sig (src, p.1, p.2)) () =
        true := by
    simp only [EnumeratedNetwork.verify, decide_eq_true_eq]
    exact ⟨⟨p.2, by rw [hp0]⟩, fun _ => hsigned⟩
  have hok3 : (if node.vproof.isSome = true then RuntimeLibrary.futureTrue
      else ctx.checkViewProof sn.vproof.get!.1) () = true := by
    split
    · rfl
    · exact hctx.1 hvp
  have hok2 : (!(!(unwrapCert sn.send.get!).isSome ||
      ((if (unwrapCert sn.send.get!).isSome = true then
        ctx.checkPrepareCertificate (unwrapCert sn.send.get!).get!
        else RuntimeLibrary.futureNone) ()).isSome)) = false := by
    simp only [unwrapCert]
    by_cases hh : sn.send.get!.isSome = true
    · simp [hh, hctx.2 ⟨hsend, hh⟩]
    · simp [hh]
  simp only [h16, hsize, hsm, ↓reduceIte, List.length_singleton, ne_eq,
    not_true_eq_false, idProcedures]
  rw [getElem!_pos _ 0 (by simp)]
  simp only [List.getElem_singleton, hver, Bool.true_and, hok3,
    hok2, ↓reduceIte, Bool.false_eq_true]
  let P : HSViewChangeVoteImplementation.Node LazySignature ×
      Buffer → Prop := fun r => r.1.vproof.isSome ∧ src ∈ r.1.votes
  show P _
  repeat' apply ite_mono_d P
  all_goals exact ⟨ite_some_d _ _, by simp only [Dafny.Map.mem_insert, true_or]⟩

theorem receive_pending_vote {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec) (h2 : NodesInvar crypto codec st)
    (h3 : PendingMessagesInvar codec st)
    (h4 : evt ∈ pendingVotesBetween codec st.sched.pendingm id src) (h5 :
      let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
      evt ∉ pendingVotesBetween codec st'.sched.pendingm id src)
    (h6 : match tr with | .local_ _ ctx _ => ValidContext st.nodes
                         ctx | _ => True)
    (h7 : id < st.nodes.length)
    (h8 : st.nodes[id]!.isSome)
    (h9 : src < st.nodes.length)
    (h10 : src ∉ st.nodes[id]!.get!.votes)
    (h11 : st.nodes[src]!.isSome) (hD : NodesAtDir crypto addr st) :
    (match tr with
     | .local_ dest _ (.message _ lsrc _ _) => id = dest ∧ src = lsrc
     | _ => False) ∧

    (let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
     let node' := st'.nodes[id]!.get!
     node'.vproof.isSome ∧
     src ∈ node'.votes) := by
  obtain ⟨ctx, presigs, rfl, hps⟩ :=
      receive_pending_vote_step crypto (addr := addr) codec st tr evt id src h4 h5
  exact ⟨⟨rfl, rfl⟩, receive_pending_vote_alternate_aux crypto (addr := addr) codec cparams st
    _ evt id src h1 h2 h3 h4
    trivial trivial rfl rfl rfl rfl hps h6 h7 h8 h9 h10 h11 hD⟩

theorem receive_pending_vote_alternate {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec) (h2 : NodesInvar crypto codec st)
    (h3 : PendingMessagesInvar codec st)
    (h4 : evt ∈ pendingVotesBetween codec st.sched.pendingm id src)
    (h5 : match tr with | .local_ .. => True | _ => False)
    (h6 : match tr with | .local_ _ _ (.message ..) => True | _ => False)
    (h7 : match tr with | .local_ dest _ _ => id = dest | _ => True)
    (h8 : match tr with | .local_ _ _ (.message _ lsrc _ _) => src =
                         lsrc | _ => True)
    (h9 : match tr with | .local_ _ _ (.message _ _ lmsg _) => lmsg =
                         evt.msg | _ => True)
    (h10 : match tr with
      | .local_ _ _ (.message lcreated _ _ _) => lcreated = evt.created
      | _ => True)
    (h11 : match tr with
      | .local_ _ _ (.message _ _ _ lpresigs) =>
          EnumeratedNetwork.presigsMessages lpresigs = evt.sigs
      | _ => True)
    (h12 : match tr with | .local_ _ ctx _ => ValidContext st.nodes
                          ctx | _ => True)
    (h13 : id < st.nodes.length)
    (h14 : st.nodes[id]!.isSome)
    (h15 : src < st.nodes.length)
    (h16 : src ∉ st.nodes[id]!.get!.votes)
    (h17 : st.nodes[src]!.isSome) (hD : NodesAtDir crypto addr st) :
    let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    let node' := st'.nodes[id]!.get!
    node'.vproof.isSome ∧
    src ∈ node'.votes :=
  receive_pending_vote_alternate_aux crypto (addr := addr) codec cparams st tr evt id src h1
    h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 hD

theorem handle_monotone_message
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (node : HSViewChangeVoteImplementation.Node LazySignature)
    (sys : NodeRuntime.Procedures Buffer LazySignature) (env : Buffer)
    (ctx : HSViewChangeVoteAPI.Context) (emsg : Runtime.Message)
    (esigs : List Signature)
    (res : HSViewChangeVoteImplementation.Node LazySignature × Buffer)
    (hres : HSViewChangeVoteImplementation.handleHelper codec node
      ⟨sys, env, ctx, .message emsg esigs⟩ = res) :
    res.1.params = node.params ∧ (node.send.isSome → res.1.send.isSome) ∧
    (node.vproof.isSome → res.1.vproof.isSome) ∧
      (∀ k, k ∈ node.votes → k ∈ res.1.votes) := by
  unfold HSViewChangeVoteImplementation.handleHelper at hres
  dsimp only at hres
  split at hres
  · subst hres; exact ⟨rfl, id, id, fun _ h => h⟩
  split at hres
  · subst hres; exact ⟨rfl, id, id, fun _ h => h⟩
  rename_i src raw proof hdec
  by_cases c1 : src ∈ node.votes
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c1)] at hres
    subst hres; exact ⟨rfl, id, id, fun _ h => h⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c1)] at hres
  by_cases c2 : src ≥ node.params.size
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c2)] at hres
    subst hres; exact ⟨rfl, id, id, fun _ h => h⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c2)] at hres
  by_cases c3 : esigs.length ≠ 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c3)] at hres
    subst hres; exact ⟨rfl, id, id, fun _ h => h⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c3)] at hres
  split at hres
  next pcert hraw =>
    generalize (sys.verify src raw esigs[0]! () &&
      (if node.vproof.isSome = true then RuntimeLibrary.futureTrue
        else ctx.checkViewProof proof) ()) = b1 at hres
    cases b1
    · rw [ite_eq_right_of_eq_false _ _ (by simp)] at hres
      subst hres; exact ⟨rfl, id, id, fun _ h => h⟩
    rw [ite_eq_left_of_eq_true _ _ (by simp)] at hres
    generalize (!(!pcert.isSome || ((if pcert.isSome = true then ctx.checkPrepareCertificate
      pcert.get! else RuntimeLibrary.futureNone) ()).isSome)) = b2 at hres
    cases b2
    · simp only [Bool.false_eq_true, ↓reduceIte] at hres
      generalize (Quorum.superminority node.params.size
        (node.voters ++
          [(src, ({ raw := raw, pcert := pcert, sig := esigs[0]! } :
          HSViewChangeVoteImplementation.Record))]).length &&
          node.send.isNone) = b3 at hres
      cases b3
      · simp only [Bool.false_eq_true, ↓reduceIte] at hres
        subst hres
        exact ⟨rfl, id, fun h => by (simp only [HSViewChangeVoteImplementation.enterBy]; split <;> simp_all),
          fun k hk => (Dafny.Map.mem_insert _ _ _ _).2 (Or.inr hk)⟩
      · simp only [↓reduceIte] at hres
        subst hres
        exact ⟨rfl, fun _ => rfl, fun h => by (simp only [HSViewChangeVoteImplementation.enterBy]; split <;> simp_all),
          fun k hk => (Dafny.Map.mem_insert _ _ _ _).2 (Or.inr hk)⟩
    · simp only [↓reduceIte] at hres
      subst hres
      exact ⟨rfl, id, fun h => by (simp only [HSViewChangeVoteImplementation.enterBy]; split <;> simp_all), fun _ h => h⟩
  all_goals first
    | (subst hres; exact ⟨rfl, id, id, fun _ h => h⟩)
    | (repeat' (split at hres)
       all_goals first
         | (subst hres; exact ⟨rfl, id, id, fun _ h => h⟩)
         | (subst hres; refine ⟨rfl, id, fun h => ?_, fun _ h => h⟩
            simp only [HSViewChangeVoteImplementation.enterBy]; split <;> simp_all))

theorem handle_monotone_aux
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (node : HSViewChangeVoteImplementation.Node LazySignature)
    (rt : NodeRuntime.Input Buffer HSViewChangeVoteAPI.Context LazySignature)
    (res : HSViewChangeVoteImplementation.Node LazySignature × Buffer)
    (hres : HSViewChangeVoteImplementation.handleHelper codec node rt = res) :
    res.1.params = node.params ∧ (node.send.isSome → res.1.send.isSome) ∧
    (node.vproof.isSome → res.1.vproof.isSome) ∧
      (∀ k, k ∈ node.votes → k ∈ res.1.votes) := by
  obtain ⟨sys, env, ctx, evt⟩ := rt
  rcases evt with _ | etime | ⟨emsg, esigs⟩
  · unfold HSViewChangeVoteImplementation.handleHelper at hres
    dsimp only at hres
    split at hres
    · split_ifs at hres <;> subst hres
      · exact ⟨rfl, id, fun _ => rfl, fun _ h => h⟩
      · exact ⟨rfl, id, fun _ => rfl, fun _ h => h⟩
      · exact ⟨rfl, id, id, fun _ h => h⟩
    · subst hres; exact ⟨rfl, id, id, fun _ h => h⟩
  · unfold HSViewChangeVoteImplementation.handleHelper at hres
    dsimp only at hres
    subst hres
    let P : HSViewChangeVoteImplementation.Node LazySignature × Buffer → Prop :=
      fun r => r.1.params = node.params ∧ (node.send.isSome → r.1.send.isSome) ∧
        (node.vproof.isSome → r.1.vproof.isSome) ∧
          (∀ k, k ∈ node.votes → k ∈ r.1.votes)
    show P _
    repeat' apply ite_mono_d P
    all_goals exact
        ⟨rfl, fun h => by first | exact h | rfl, fun h => h, fun _ h => h⟩
  · exact handle_monotone_message codec node sys env ctx emsg esigs res hres

theorem nextNode_monotone {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (i : Nat) (hi : i < st.nodes.length) (hs : st.nodes[i]!.isSome) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    i < st'.nodes.length ∧ st'.nodes[i]!.isSome ∧
    st'.nodes[i]!.get!.params = st.nodes[i]!.get!.params ∧
    (st.nodes[i]!.get!.send.isSome → st'.nodes[i]!.get!.send.isSome) ∧
    (st.nodes[i]!.get!.vproof.isSome → st'.nodes[i]!.get!.vproof.isSome) ∧
    (∀ k, k ∈ st.nodes[i]!.get!.votes → k ∈ st'.nodes[i]!.get!.votes) := by
  intro st'
  have hlen : st'.nodes.length = st.nodes.length :=
    (NetworkSimplification.nextState_facts crypto _ _ st tr).2.2.1
  by_cases hok : EnumeratedNetwork.TransitionOk st tr
  · rcases tr with g | ⟨dest, ctx, l⟩
    · have : st'.nodes = st.nodes := by
        simp only [st']
        unfold EnumeratedNetwork.nextState
        simp only [hok, not_true_eq_false, dite_false]
        split <;> rfl
      rw [this]
      exact ⟨hi, hs, rfl, id, id, fun _ h => h⟩
    · have heq := nextState_local_eq (addr := addr) crypto
        (HSViewChangeVoteImplementation.program.handle codec) st dest ctx l hok
      simp only [st'] at hlen ⊢
      rw [heq] at hlen ⊢
      dsimp only at hlen ⊢
      refine ⟨by rw [hlen]; exact hi, ?_⟩
      by_cases hd : i = dest
      · subst hd
        rw [getElem!_pos _ i (by simpa using hi), List.getElem_set_self,
            Option.get!_some]
        refine ⟨rfl, ?_⟩
        have hnd : st.nodes[i]!.get hok.2.1 =
            st.nodes[i]!.get! := by rw [Option.get_eq_get!]
        rw [hnd]
        exact handle_monotone_aux codec _ _ _ rfl
      · have : ∀ x, (st.nodes.set dest x)[i]! = st.nodes[i]! := by
          intro x
          rw [getElem!_pos _ i (by simpa using hi), getElem!_pos _ i hi,
            List.getElem_set_ne (Ne.symm hd)]
        rw [this]
        exact ⟨hs, rfl, id, id, fun _ h => h⟩
  · have : st'.nodes = st.nodes := by
      simp only [st']
      unfold EnumeratedNetwork.nextState
      simp only [hok, not_false_eq_true, dite_true]
      split <;> rfl
    rw [this]
    exact ⟨hi, hs, rfl, id, id, fun _ h => h⟩

theorem next_is_some {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State)
    (tr : HSViewChangeNetwork.Transition Nonce) (i : Nat) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    st'.nodes.length = st.nodes.length ∧
      st'.nodes[i]!.isSome = st.nodes[i]!.isSome := by
  intro st'
  have hm := ProofBuilder.nextState_map_isSome crypto
    addr (HSViewChangeVoteImplementation.program.handle codec) st tr
  have hlen : st'.nodes.length = st.nodes.length := by
    simpa using congrArg List.length hm
  refine ⟨hlen, ?_⟩
  by_cases hi : i < st.nodes.length
  · have := congrArg (fun l => l[i]?) hm
    simp only [List.getElem?_map] at this
    have hi' : i < st'.nodes.length := by rw [hlen]; exact hi
    rw [getElem!_pos _ i hi', getElem!_pos _ i hi]
    rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at this
    simpa using this
  · rw [getElem!_neg _ i (by rw [hlen]; exact hi), getElem!_neg _ i hi]

theorem le_max_of (xs : Finset Nat) (x : Nat) (h : x ∈ xs) :
    x ≤ Set_.max_ xs := by
  have hM := Set_.max_spec xs
  split at hM
  · rename_i h0; simp_all
  · simp only [Set_.boundedMore, decide_eq_true_eq] at hM
    exact hM.2 x h

theorem min_le_of (xs : Finset Nat) (x : Nat) (h : x ∈ xs) :
    Set_.min_ xs ≤ x := by
  have hM := Set_.min_spec xs
  split at hM
  · rename_i h0; simp_all
  · simp only [Set_.boundedLess, decide_eq_true_eq] at hM
    exact hM.2 x h

theorem firstPendingVoteBetween_mem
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

theorem honestCreatedBetween_eq
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (delay : Time) (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (HSViewChangeVoteImplementation.Node LazySignature)))
    (dest src : NodeID) :
    honestCreatedBetween codec delay pendingm nodes dest src =
      if dest < nodes.length ∧ nodes[dest]!.isSome ∧ src ∈ nodes[dest]!.get!.votes then 0
      else if
                                                                                         (firstPendingVoteBetween codec pendingm nodes dest src).isSome then
        (firstPendingVoteBetween codec pendingm nodes dest src).get!.created
      else 0 := rfl

theorem firstPendingVoteBetween_nonempty_aux {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (src : NodeID)
    (dest : NodeID) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto codec cparams st)
    (h3 : (pendingVotesBetween codec st.sched.pendingm dest src).card > 0)
    (h4 : src < st.nodes.length) (h5 : st.nodes[src]!.isSome) :
    st.nodes[src]!.get!.vproof.isSome ∧ st.nodes[src]!.get!.send.isSome ∧
    (firstPendingVoteBetween codec st.sched.pendingm st.nodes dest
        src).isSome := by
  have hpm : PendingMessagesInvar codec st := h2.2.2.1
  set pending := pendingVotesBetween codec st.sched.pendingm dest src with hpend
  have hcm : (messageEventCreatedSet pending).card > 0 := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp h3
    exact Finset.card_pos.mpr ⟨e.created, Finset.mem_image_of_mem _ he⟩
  have hmin := Set_.min_mem _ hcm
  simp only [messageEventCreatedSet, Finset.mem_image] at hmin
  obtain ⟨mevt, hmevt, hcr⟩ := hmin
  have hm2 := hmevt
  simp only [hpend, pendingVotesBetween, Finset.mem_filter] at hm2
  obtain ⟨hin, hsrc, hdest, -, hisv⟩ := hm2
  obtain ⟨-, -, -, hinv⟩ := hpm mevt hin
  rw [hsrc] at hinv
  obtain ⟨-, hvp, hrest⟩ := hinv ⟨h4, h5⟩
  obtain ⟨-, hsend, hmsg, hsigs⟩ := hrest.resolve_right (fun ⟨he, _⟩ => by
    rw [he, dec_enc h1] at hisv; exact hisv)
  refine ⟨hvp, hsend, ?_⟩
  unfold firstPendingVoteBetween
  rw [← hpend]
  have he :
      EnumeratedNetwork.MessageEvent.mk (Set_.min_ (messageEventCreatedSet pending)) dest
      src
      (codec.enc (HSViewChangeVoteImplementation.Message.vote src
        (codec.enc (rawVote st.nodes[src]!.get!.send.get!))
          st.nodes[src]!.get!.vproof.get!.1))
      [codec.enc (rawVote st.nodes[src]!.get!.send.get!)] = mevt := by
    obtain ⟨c, d, s, m, g⟩ := mevt
    simp only at hcr hsrc hdest hmsg hsigs
    subst hsrc hdest hmsg hsigs hcr
    rfl
  simp only [h4, h5, hsend, hvp, h3, and_self, ↓reduceIte, he, hmevt,
      Option.isSome_some]

theorem first_pending_vote_kept {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (dest src : NodeID) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto codec cparams st) (hD : NodesAtDir crypto addr st)
    (h5 : ProtocolStable codec st.nodes st.sched.pendingm)
    (h8 : ∀ d ctx l, tr = .local_ d ctx l → ValidContext st.nodes ctx)
    (hd : dest < st.nodes.length) (hnd : st.nodes[dest]!.isSome)
    (hs : src < st.nodes.length) (hns : st.nodes[src]!.isSome)
    (hsend : st.nodes[src]!.get!.send.isSome)
    (hnv : src ∉ st.nodes[dest]!.get!.votes) (hnv' :
      let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
      src ∉ st'.nodes[dest]!.get!.votes) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    (firstPendingVoteBetween codec st.sched.pendingm st.nodes dest src).isSome ∧
    firstPendingVoteBetween codec st.sched.pendingm st.nodes dest src =
      firstPendingVoteBetween codec st'.sched.pendingm st'.nodes dest src := by
  intro st'
  have hNI : NodesInvar crypto codec st := h2.1
  have hPM : PendingMessagesInvar codec st := h2.2.2.1
  have hinv := hNI src ⟨hs, hns⟩
  have hvp : st.nodes[src]!.get!.vproof.isSome := hinv.2.2.2.2.2.2.2.2.1 hsend
  have hlive := h5 src dest ⟨hs, hns, hd, hnd, hsend, hvp⟩
  have hcard :
      (pendingVotesBetween codec st.sched.pendingm dest src).card > 0 := by
    rcases hlive with h | h
    · exact h
    · exact absurd h hnv
  have hne :=
    (firstPendingVoteBetween_nonempty_aux crypto codec cparams st src dest h1
    h2 hcard hs hns).2.2
  refine ⟨hne, ?_⟩
  have hmem := firstPendingVoteBetween_mem codec _ _ _ _ hne
  have hmem' :
      (firstPendingVoteBetween codec st.sched.pendingm st.nodes dest src).get! ∈
      pendingVotesBetween codec st'.sched.pendingm dest src := by
    by_contra hc
    rcases tr with g | ⟨d, ctx, l⟩
    · exact hnv' (receive_pending_vote crypto (addr := addr) codec cparams st _ _ dest src h1
        hNI hPM hmem hc trivial hd hnd hs hnv hns hD).2.2
    · exact hnv' (receive_pending_vote crypto (addr := addr) codec cparams st _ _ dest src h1
        hNI hPM hmem hc (h8 d ctx l rfl) hd hnd hs hnv hns hD).2.2
  exact firstPendingVoteBetween_stable crypto (addr := addr) codec st tr dest src hPM
      h1 ⟨hne, hmem'⟩

theorem sentOf_all_sent
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (h :
      let nodes := ProofBuilder.interpretNodes interpretNode codec cparams st
      AbstractHSViewChangeVote.seqHonest nodes =
        AbstractHSViewChangeVote.nodesSent nodes)
    (i : Nat) (hi : i < st.nodes.length) (hs : st.nodes[i]!.isSome) :
    st.nodes[i]!.get!.send.isSome := by
  have := congrArg (fun l => l[i]!) h
  rw [seqHonest_interp, seqHonest_get _ _ hi, nodesSent_interp _ _ _ _ hi, hs]
      at this
  simpa using this.symm

theorem decreasing_honestDeadlineSet {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st)
    (h3 : Invar crypto codec cparams (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st tr))
    (h4 : st.sched.stable)
    (h5 : ProtocolStable codec st.nodes st.sched.pendingm) (h6 :
      let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
      ProtocolStable codec st'.nodes st'.sched.pendingm)
    (h7 : match tr with | .local_ .. => True | _ => False)
    (h8 : match tr with | .local_ _ ctx _ => ValidContext st.nodes
                         ctx | _ => True)
    (h9 :
      let nodes := ProofBuilder.interpretNodes interpretNode codec cparams st
      AbstractHSViewChangeVote.seqHonest nodes =
        AbstractHSViewChangeVote.nodesSent nodes) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    let dset :=
      honestDeadlineSet codec st.sched.delay st.sched.pendingm st.nodes
    let dset' :=
      honestDeadlineSet codec st'.sched.delay st'.sched.pendingm st'.nodes
    Set_.max_ dset' ≤ Set_.max_ dset := by
  intro st' dset dset'
  apply max_le_of
  intro x hx
  obtain ⟨src, dest, hs', hd', hns', hnd', rfl⟩ :=
    in_honestDeadlineSet codec _ _ _ x hx
  have hlen := (next_is_some (addr := addr) crypto codec st tr 0).1
  have hs : src < st.nodes.length := by rw [← hlen]; exact hs'
  have hd : dest < st.nodes.length := by rw [← hlen]; exact hd'
  have hns : st.nodes[src]!.isSome := by
    rw [← (next_is_some crypto (addr := addr) codec st tr src).2]; exact hns'
  have hnd : st.nodes[dest]!.isSome := by
    rw [← (next_is_some crypto (addr := addr) codec st tr dest).2]; exact hnd'
  have hmem : honestCreatedBetween codec st.sched.delay st.sched.pendingm
      st.nodes dest src ∈ dset := by
    simp only [dset, honestDeadlineSet, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range]
    exact ⟨(src, dest), ⟨⟨hs, hd⟩, hs, hd, hns, hnd⟩, rfl⟩
  refine le_trans ?_ (le_max_of _ _ hmem)
  have hmono := nextNode_monotone (addr := addr) crypto codec st tr dest hd hnd
  have h8' : ∀ d ctx l, tr = .local_ d ctx l → ValidContext st.nodes ctx := by
    intro d ctx l htr; subst htr; exact h8
  rw [honestCreatedBetween_eq, honestCreatedBetween_eq]
  simp only [st'] at hd' hnd' ⊢
  by_cases hv : src ∈ st.nodes[dest]!.get!.votes
  · have hv' := hmono.2.2.2.2.2 src hv
    simp only [hd', hnd', hv', and_self, ↓reduceIte]
    exact Nat.zero_le _
  by_cases hv' : src ∈ st'.nodes[dest]!.get!.votes
  · simp only [st'] at hv'
    simp only [hd', hnd', hv', and_self, ↓reduceIte]
    exact Nat.zero_le _
  have hsend := sentOf_all_sent codec cparams st h9 src hs hns
  obtain ⟨he, heq⟩ :=
    first_pending_vote_kept crypto (addr := addr) codec cparams st tr dest src h1 h2 hD h5 h8'
      hd
    hnd hs hns hsend hv hv'
  simp only [st'] at hv' heq
  simp only [hv, hv', and_false, ↓reduceIte, ← heq, he, le_refl]

theorem firstPendingVoteBetween_sender
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option (HSViewChangeVoteImplementation.Node LazySignature)))
    (dest src : NodeID)
    (h : (firstPendingVoteBetween codec pendingm nodes dest src).isSome) :
    src < nodes.length ∧ nodes[src]!.isSome ∧ nodes[src]!.get!.send.isSome := by
  unfold firstPendingVoteBetween at h
  dsimp only at h
  split_ifs at h with h1
  · exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
  all_goals simp at h

theorem source_deadline_step_le {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (id qid : NodeID) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto codec cparams st) (hD : NodesAtDir crypto addr st)
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h5 : ProtocolStable codec st.nodes st.sched.pendingm)
    (h8 : ∀ d ctx l, tr = .local_ d ctx l → ValidContext st.nodes ctx)
    (hq : qid < st.nodes.length)
    (hs : (sourceDeadlines codec st.sched.delay st.sched.pendingm st.nodes
        id)[qid]!.isSome) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    (sourceDeadlines codec st'.sched.delay st'.sched.pendingm st'.nodes
        id)[qid]!.isSome ∧
    (sourceDeadlines codec st'.sched.delay st'.sched.pendingm st'.nodes
      id)[qid]!.get! ≤
      (sourceDeadlines codec st.sched.delay st.sched.pendingm st.nodes
          id)[qid]!.get! := by
  intro st'
  have hlen := (next_is_some (addr := addr) crypto codec st tr 0).1
  have hq' : qid < st'.nodes.length := by rw [hlen]; exact hq
  have hid' : id < st'.nodes.length := by rw [hlen]; exact h4.1
  have hnid' : st'.nodes[id]!.isSome := by
    rw [(next_is_some crypto (addr := addr) codec st tr id).2]; exact h4.2
  have hnq := (next_is_some (addr := addr) crypto codec st tr qid).2
  have hmono := nextNode_monotone (addr := addr) crypto codec st tr id h4.1 h4.2
  rw [sourceDeadlines_get _ _ _ _ _ _ hq] at hs ⊢
  rw [sourceDeadlines_get _ _ _ _ _ _ hq']
  simp only [st'] at hnq hid' hnid' ⊢
  rw [hnq]
  by_cases hv : qid ∈ st.nodes[id]!.get!.votes
  · have hv' := hmono.2.2.2.2.2 qid hv
    by_cases hqs : st.nodes[qid]!.isSome
    · simp only [hqs, hid', hnid', hv', and_self, ↓reduceIte,
        Option.isSome_some, Option.get!_some, true_and]
      exact Nat.zero_le _
    · simp only [hqs, false_and, ↓reduceIte, Option.isSome_none,
          Bool.false_eq_true] at hs
  · have hns : st.nodes[qid]!.isSome ∧
        (firstPendingVoteBetween codec st.sched.pendingm st.nodes id
            qid).isSome := by
      by_contra hc
      simp only [hv, and_false, ↓reduceIte, hc, Option.isSome_none,
          Bool.false_eq_true] at hs
    obtain ⟨-, -, hsend⟩ := firstPendingVoteBetween_sender codec _ _ _ _ hns.2
    by_cases hv' : qid ∈ st'.nodes[id]!.get!.votes
    · simp only [st'] at hv'
      simp only [hns.1, hid', hnid', hv', and_self, ↓reduceIte,
        Option.isSome_some, Option.get!_some, true_and]
      exact Nat.zero_le _
    obtain ⟨he, heq⟩ :=
      first_pending_vote_kept crypto (addr := addr) codec cparams st tr id qid h1 h2 hD h5 h8
        h4.1
      h4.2 hq hns.1 hsend hv hv'
    simp only [st'] at hv' heq
    simp only [hns.1, hv, hv', and_false, ↓reduceIte, ← heq, he, true_and,
      Option.isSome_some, Option.get!_some, le_refl]

theorem bounded_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (id : NodeID) (bound : Time) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st) (h3 : Invar crypto codec cparams
      (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st tr))
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h5 : ProtocolStable codec st.nodes st.sched.pendingm) (h6 :
      let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
      ProtocolStable codec st'.nodes st'.sched.pendingm)
    (h7 : match tr with | .local_ .. => True | _ => False)
    (h8 : match tr with | .local_ _ ctx _ => ValidContext st.nodes
                         ctx | _ => True) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    let stimes :=
      sourceDeadlines codec st.sched.delay st.sched.pendingm st.nodes id
    let stimes' :=
      sourceDeadlines codec st'.sched.delay st'.sched.pendingm st'.nodes id
    Partition.sub_ (boundedTime stimes bound) (boundedTime stimes' bound) := by
  intro st' stimes stimes'
  have h8' : ∀ d ctx l, tr = .local_ d ctx l → ValidContext st.nodes ctx := by
    intro d ctx l htr; subst htr; exact h8
  have hlen := (next_is_some (addr := addr) crypto codec st tr 0).1
  rw [Partition.sub_iff]
  have hl : stimes.length = st.nodes.length := sourceDeadlines_length _ _ _ _ _
  have hl' : stimes'.length = st.nodes.length := by
    rw [← hlen]; exact sourceDeadlines_length _ _ _ _ _
  refine ⟨by simp [boundedTime, hl, hl'], ?_⟩
  intro i hi hi' hb
  simp only [boundedTime, Dafny.Seq.length_gen] at hi hi'
  simp only [boundedTime, Dafny.Seq.getElem_gen, Fin.getElem_fin,
    Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
  rw [← getElem!_pos stimes i hi] at hb
  rw [← getElem!_pos stimes' i hi']
  obtain ⟨hs1, hs2⟩ :=
    source_deadline_step_le crypto (addr := addr) codec cparams st tr id i h1 h2 hD h4 h5 h8'
    (by rw [← hl]; exact hi) hb.1
  exact ⟨hs1, le_trans hs2 hb.2⟩

theorem seqHonest_eq_nodesSent_of
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State)
    (h : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome →
        st.nodes[i]!.get!.send.isSome) :
    let nodes := ProofBuilder.interpretNodes interpretNode codec cparams st
    AbstractHSViewChangeVote.seqHonest nodes =
      AbstractHSViewChangeVote.nodesSent nodes := by
  intro nodes
  have hl1 : (AbstractHSViewChangeVote.seqHonest nodes).length =
      st.nodes.length := by
    simp [nodes, AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes,
        ProofBuilder.interpretNodes]
  have hl2 : (AbstractHSViewChangeVote.nodesSent nodes).length =
      st.nodes.length := by
    simp [nodes, AbstractHSViewChangeVote.nodesSent, ProofBuilder.interpretNodes]
  apply List.ext_getElem (by rw [hl1, hl2])
  intro i hi1 hi2
  rw [← getElem!_pos _ i hi1, ← getElem!_pos _ i hi2]
  have hi : i < st.nodes.length := by rw [← hl1]; exact hi1
  simp only [nodes]
  rw [seqHonest_interp, seqHonest_get _ _ hi, nodesSent_interp _ _ _ _ hi]
  by_cases hs : st.nodes[i]!.isSome
  · simp only [hs, h i hi hs, Bool.and_self]
  · simp only [Bool.not_eq_true] at hs
    simp only [hs, Bool.false_and]

theorem source_deadlineOf_sent {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (id qid : NodeID)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (h5 : ProtocolStable codec st.nodes st.sched.pendingm)
    (hid : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (hq : qid < st.nodes.length) (hqs : st.nodes[qid]!.isSome)
    (hsend : st.nodes[qid]!.get!.send.isSome) :
    (sourceDeadlines codec st.sched.delay st.sched.pendingm st.nodes
        id)[qid]!.isSome := by
  have hvp : st.nodes[qid]!.get!.vproof.isSome :=
    (h2.1 qid ⟨hq, hqs⟩).2.2.2.2.2.2.2.2.1 hsend
  have hlive := h5 qid id ⟨hq, hqs, hid.1, hid.2, hsend, hvp⟩
  rw [sourceDeadlines_get _ _ _ _ _ _ hq]
  by_cases hv : qid ∈ st.nodes[id]!.get!.votes
  · simp only [hqs, hid.1, hid.2, hv, and_self, ↓reduceIte, Option.isSome_some]
  · have hcard :
        (pendingVotesBetween codec st.sched.pendingm id qid).card > 0 := by
      rcases hlive with h | h
      · exact h
      · exact absurd h hv
    have hne := (firstPendingVoteBetween_nonempty_aux crypto codec cparams st
      qid id h1 h2 hcard hq hqs).2.2
    simp only [hqs, hv, and_false, ↓reduceIte, hne, and_self,
        Option.isSome_some]

theorem count_pos_mem (part : Partition.T) (h : Partition.count part > 0) :
    ∃ i, i < part.length ∧ part[i]! = true := by
  rw [count_eq_card] at h
  obtain ⟨i, hi⟩ := Finset.card_pos.mp h
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  exact ⟨i, hi⟩

theorem majorityTimeBoundSet_nonempty {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (id : NodeID)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome)
    (h4 : ProtocolStable codec st.nodes st.sched.pendingm) (h5 :
      let nodes := ProofBuilder.interpretNodes interpretNode codec cparams st
      AbstractHSViewChangeVote.MajoritySent nodes) :
    let stimes :=
      sourceDeadlines codec st.sched.delay st.sched.pendingm st.nodes id
    let bset := majorityTimeBoundSet
      (Partition.count (AbstractHSViewChangeVote.seqHonest st.nodes)) stimes
    bset.card ≠ 0 := by
  intro stimes bset
  set nodes :=
      ProofBuilder.interpretNodes interpretNode codec cparams st with hnodes
  set hpart := AbstractHSViewChangeVote.seqHonest st.nodes with hhpart
  set spart := AbstractHSViewChangeVote.nodesSent nodes with hspart
  have hsl : stimes.length = st.nodes.length := sourceDeadlines_length _ _ _ _ _
  have hspl : spart.length = st.nodes.length := by
    simp [hspart, hnodes, AbstractHSViewChangeVote.nodesSent,
        ProofBuilder.interpretNodes]
  have hsent : ∀ q, q < st.nodes.length → spart[q]! = true →
      st.nodes[q]!.isSome ∧ st.nodes[q]!.get!.send.isSome := by
    intro q hq hsq
    rw [hspart, hnodes, nodesSent_interp _ _ _ _ hq] at hsq
    simpa using hsq
  simp only [AbstractHSViewChangeVote.MajoritySent] at h5
  replace h5 :
      Quorum.majority (Partition.count hpart) (Partition.count spart) := by
    rw [hhpart, hspart, ← seqHonest_interp codec cparams st]; exact h5
  have hspos : Partition.count spart > 0 := by
    simp only [Quorum.majority, decide_eq_true_eq] at h5; omega
  obtain ⟨sid, hsid, hssid⟩ := count_pos_mem spart hspos
  rw [hspl] at hsid
  obtain ⟨hsids, hsidsend⟩ := hsent sid hsid hssid
  have hst := source_deadlineOf_sent crypto codec cparams st id sid h1 h2 h4 h3
      hsid hsids hsidsend
  set T := ((Finset.range st.nodes.length).filter (fun q =>
    stimes[q]!.isSome ∧
        hpart[q]! = true)).image (fun q => stimes[q]!.get!) with hT
  have hsome : T.card ≠ 0 := by
    rw [Finset.card_ne_zero]
    refine ⟨stimes[sid]!.get!, ?_⟩
    simp only [hT, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    refine ⟨sid, ⟨hsid, hst, ?_⟩, rfl⟩
    rw [hhpart, seqHonest_get _ _ hsid]; exact hsids
  have hmax := Set_.max_spec T
  simp only [hsome, ↓reduceIte] at hmax
  obtain ⟨hmm, hbm⟩ := hmax
  have hmm' := hmm
  simp only [hT, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hmm'
  obtain ⟨mmid, ⟨hmml, hmms, -⟩, hmmv⟩ := hmm'
  have hmml' : mmid < stimes.length := by rw [hsl]; exact hmml
  have hsub : Partition.sub_ spart (boundedTime stimes stimes[mmid]!.get!) := by
    rw [Partition.sub_iff]
    refine ⟨by simp [boundedTime, hsl, hspl], ?_⟩
    intro q hq1 hq2 hq
    rw [← getElem!_pos _ q hq1] at hq
    have hq' : q < st.nodes.length := by rw [← hspl]; exact hq1
    obtain ⟨hqs, hqsend⟩ := hsent q hq' hq
    have hqt := source_deadlineOf_sent crypto codec cparams st id q h1 h2 h4
        h3 hq' hqs hqsend
    simp only [boundedTime, Dafny.Seq.getElem_gen, Fin.getElem_fin,
      Bool.and_eq_true, decide_eq_true_eq]
    rw [← getElem!_pos stimes q (by rw [hsl]; exact hq')]
    refine ⟨hqt, ?_⟩
    rw [hmmv]
    simp only [Set_.boundedMore, decide_eq_true_eq] at hbm
    apply hbm
    simp only [hT, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    refine ⟨q, ⟨hq', hqt, ?_⟩, rfl⟩
    rw [hhpart, seqHonest_get _ _ hq']; exact hqs
  have hle := Partition.less_eq _ _ hsub
  have hmaj : Quorum.majority (Partition.count hpart)
      (Partition.count (boundedTime stimes stimes[mmid]!.get!)) := by
    simp only [Quorum.majority, decide_eq_true_eq] at h5 ⊢; omega
  rw [Finset.card_ne_zero]
  refine ⟨stimes[mmid]!.get!, ?_⟩
  simp only [bset, majorityTimeBoundSet, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range]
  have hml :
      mmid < (majorityTimeBounds (Partition.count hpart) stimes).length := by
    simpa [majorityTimeBounds] using hmml'
  refine ⟨mmid, ⟨hml, hml, ?_, hmms⟩, rfl⟩
  rw [getElem!_pos _ mmid hml]
  simp only [majorityTimeBounds, Dafny.Seq.getElem_gen, Fin.getElem_fin,
      Bool.and_eq_true]
  rw [← getElem!_pos stimes mmid hmml']
  exact ⟨hmms, hmaj⟩

theorem boundedTime_get (times : List (Option Time))
    (b : Time) (q : Nat) (hq : q < times.length) : (boundedTime times b)[q]! =
      (times[q]!.isSome && decide (times[q]!.get! ≤ b)) := by
  rw [getElem!_pos _ q (by simpa [boundedTime] using hq),
      getElem!_pos times q hq]
  simp only [boundedTime, Dafny.Seq.getElem_gen, Fin.getElem_fin]

theorem majority_bound_le (honest : Nat) (times : List (Option Time)) (b : Time)
    (h : Quorum.majority honest (Partition.count (boundedTime times b))) :
    Set_.min_ (majorityTimeBoundSet honest times) ≤ b := by
  have hpos : Partition.count (boundedTime times b) > 0 := by
    simp only [Quorum.majority, decide_eq_true_eq] at h; omega
  obtain ⟨i, hi, hbi⟩ := count_pos_mem _ hpos
  have hi' : i < times.length := by simpa [boundedTime] using hi
  set T := ((Finset.range times.length).filter (fun q =>
    (boundedTime times b)[q]! = true)).image (fun q => times[q]!.get!) with hT
  have hsome : T.card ≠ 0 := by
    rw [Finset.card_ne_zero]
    exact ⟨_, Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi', hbi⟩)⟩
  have hmax := Set_.max_spec T
  simp only [hsome, ↓reduceIte] at hmax
  obtain ⟨hmm, hbm⟩ := hmax
  simp only [Set_.boundedMore, decide_eq_true_eq] at hbm
  have hmm' := hmm
  simp only [hT, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hmm'
  obtain ⟨mid, ⟨hmid, hbmid⟩, hmv⟩ := hmm'
  rw [boundedTime_get _ _ _ hmid] at hbmid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbmid
  have hsub : Partition.sub_ (boundedTime times b)
      (boundedTime times times[mid]!.get!) := by
    rw [Partition.sub_iff]
    refine ⟨by simp [boundedTime], ?_⟩
    intro q hq1 hq2 hq
    have hq' : q < times.length := by simpa [boundedTime] using hq1
    rw [← getElem!_pos _ q hq1] at hq
    rw [← getElem!_pos _ q hq2, boundedTime_get _ _ _ hq']
    have hqT : times[q]!.get! ∈ T := Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq', hq⟩)
    rw [boundedTime_get _ _ _ hq'] at hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq ⊢
    exact ⟨hq.1, by rw [hmv]; exact hbm _ hqT⟩
  have hle := Partition.less_eq _ _ hsub
  have hmaj : Quorum.majority honest
      (Partition.count (boundedTime times times[mid]!.get!)) := by
    simp only [Quorum.majority, decide_eq_true_eq] at h ⊢; omega
  have hin : times[mid]!.get! ∈ majorityTimeBoundSet honest times := by
    simp only [majorityTimeBoundSet, Finset.mem_image, Finset.mem_filter,
        Finset.mem_range]
    have hml : mid < (majorityTimeBounds honest times).length := by
      simpa [majorityTimeBounds] using hmid
    refine ⟨mid, ⟨hml, hml, ?_, hbmid.1⟩, rfl⟩
    rw [getElem!_pos _ mid hml]
    simp only [majorityTimeBounds, Dafny.Seq.getElem_gen, Fin.getElem_fin,
        Bool.and_eq_true]
    rw [← getElem!_pos times mid hmid]
    exact ⟨hbmid.1, hmaj⟩
  exact le_trans (min_le_of _ _ hin) hbmid.2

theorem seqHonest_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce) :
    AbstractHSViewChangeVote.seqHonest (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st tr).nodes =
      AbstractHSViewChangeVote.seqHonest st.nodes := by
  have hlen := (next_is_some (addr := addr) crypto codec st tr 0).1
  apply List.ext_getElem
      (by simp [AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes, hlen])
  intro i hi1 hi2
  have hi : i < st.nodes.length := by
    simpa [AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes] using hi2
  rw [← getElem!_pos _ i hi1, ← getElem!_pos _ i hi2, seqHonest_get _ _
    (by rw [hlen]; exact hi),
    seqHonest_get _ _ hi, (next_is_some crypto (addr := addr) codec st tr i).2]

theorem majorityTimeBounds_get (honest : Nat)
    (times : List (Option Time)) (q : Nat) (hq : q < times.length) :
    (majorityTimeBounds honest times)[q]! = (times[q]!.isSome &&
      Quorum.majority honest
        (Partition.count (boundedTime times times[q]!.get!))) := by
  rw [getElem!_pos _ q (by simpa [majorityTimeBounds] using hq),
      getElem!_pos times q hq]
  simp only [majorityTimeBounds, Dafny.Seq.getElem_gen, Fin.getElem_fin]

theorem decreasing_honestMajorityDeadlineSet {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st)
    (h3 : Invar crypto codec cparams (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st tr))
    (h4 : st.sched.stable)
    (h5 : ProtocolStable codec st.nodes st.sched.pendingm) (h6 :
      let st' := EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr
      ProtocolStable codec st'.nodes st'.sched.pendingm)
    (h7 : match tr with | .local_ .. => True | _ => False)
    (h8 : match tr with | .local_ _ ctx _ => ValidContext st.nodes
                         ctx | _ => True)
    (h9 :
      let nodes := ProofBuilder.interpretNodes interpretNode codec cparams st
      AbstractHSViewChangeVote.MajoritySent nodes)
    (h10 :
      let nodes := ProofBuilder.interpretNodes interpretNode codec cparams st
      AbstractHSViewChangeVote.seqHonest nodes ≠
        AbstractHSViewChangeVote.nodesSent nodes) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    let dset :=
      honestMajorityDeadlineSet codec st.sched.delay st.sched.pendingm st.nodes
    let dset' := honestMajorityDeadlineSet codec st'.sched.delay
      st'.sched.pendingm st'.nodes
    Set_.max_ dset' ≤ Set_.max_ dset := by
  intro st' dset dset'
  have h8' : ∀ d ctx l, tr = .local_ d ctx l → ValidContext st.nodes ctx := by
    intro d ctx l htr; subst htr; exact h8
  apply max_le_of
  intro x hx
  obtain ⟨dest, hd', hnd', rfl⟩ := in_honestMajorityDeadlineSet codec _ _ _ x hx
  have hlen := (next_is_some (addr := addr) crypto codec st tr 0).1
  have hd : dest < st.nodes.length := by rw [← hlen]; exact hd'
  have hnd : st.nodes[dest]!.isSome := by
    rw [← (next_is_some crypto (addr := addr) codec st tr dest).2]; exact hnd'
  simp only [st']
  rw [seqHonest_next]
  set H := Partition.count (AbstractHSViewChangeVote.seqHonest st.nodes) with hH
  have hmem : leastMajorityBound H
      (sourceDeadlines codec st.sched.delay st.sched.pendingm st.nodes dest) ∈
        dset := by
    simp only [dset, honestMajorityDeadlineSet, Finset.mem_image,
      Finset.mem_filter, Finset.mem_range]
    exact ⟨dest, ⟨hd, hd, hnd⟩, rfl⟩
  refine le_trans ?_ (le_max_of _ _ hmem)
  set stimes := sourceDeadlines codec st.sched.delay st.sched.pendingm
      st.nodes dest with hst
  have hne := majorityTimeBoundSet_nonempty crypto codec cparams st dest h1 h2
      ⟨hd, hnd⟩ h5 h9
  have hmin := Set_.min_mem _ (Nat.pos_of_ne_zero hne)
  obtain ⟨bid, hbid, hbs, hbb, hbv⟩ := in_majorityTimeBoundSet _ _ _ hmin
  rw [majorityTimeBounds_get _ _ _ hbid] at hbb
  simp only [Bool.and_eq_true] at hbb
  have hsub := bounded_step crypto (addr := addr) codec cparams st tr dest stimes[bid]!.get! h1
    h2 hD h3 ⟨hd, hnd⟩ h5 h6 h7 h8
  have hle := Partition.less_eq _ _ hsub
  apply majority_bound_le
  rw [leastMajorityBound, hbv]
  simp only [← hst] at hle hbb ⊢
  simp only [Quorum.majority, decide_eq_true_eq] at hbb ⊢
  omega

theorem concrete_validContext
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (ctx : HSViewChangeVoteAPI.Context) (h :
      let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
      AbstractHSViewChangeVote.ValidContext ast.nodes ctx.checkPrepareCertificate
        ctx.checkViewProof) :
    ValidContext st.nodes ctx := by
  have h := (AbstractHSViewChangeVote.validContext_iff _ _ _).1 h
  intro id ⟨hid, hs⟩
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  have hg := interpretNodes_get codec cparams st id hid
  rw [hn] at hg
  have := h id ⟨by simpa [ProofBuilder.interpretStateExtra,
    ProofBuilder.interpretNodes] using hid, by
      simp only [ProofBuilder.interpretStateExtra]; rw [hg]; rfl⟩
  simp only [ProofBuilder.interpretStateExtra] at this
  rw [hg] at this
  simp only [Option.get!_some, AbstractHSViewChangeVote.ValidContextAt,
      interpretNode] at this
  rw [hn]
  simp only [ValidContextAt, Option.get!_some]
  exact ⟨this.1, fun h2 => by rw [this.2 h2]; rfl⟩

theorem firstPendingVoteBetween_nonempty {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (src : NodeID)
    (dest : NodeID) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto codec cparams st)
    (h3 : (pendingVotesBetween codec st.sched.pendingm dest src).card > 0)
    (h4 : src < st.nodes.length) (h5 : st.nodes[src]!.isSome) :
    st.nodes[src]!.get!.vproof.isSome ∧ st.nodes[src]!.get!.send.isSome ∧
    (firstPendingVoteBetween codec st.sched.pendingm st.nodes
        dest src).isSome :=
  firstPendingVoteBetween_nonempty_aux crypto codec cparams st src
    dest h1 h2 h3 h4 h5

def WholePartitionReceived (part : Partition.T) (votes : Dafny.Map NodeID
      (HSViewChangeVoteImplementation.Record × ViewValue)) : Prop :=
  ∀ sid : NodeID, sid < part.length ∧ part[sid]! = true → sid ∈ votes

noncomputable def NodeReceivedWholeBoundedPartitionFromSource {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (id : NodeID) (src : NodeID)
    (bound : Time) : Prop :=
  let honest := AbstractHSViewChangeVote.seqHonest st.nodes
  let stimes :=
    sourceDeadlines codec st.sched.delay st.sched.pendingm st.nodes id
  let bbounds := boundedTime stimes bound
  let bounds := majorityTimeBounds (Partition.count honest) stimes
  src < bounds.length ∧
  bounds[src]! = true ∧
  stimes[src]!.isSome ∧
  stimes[src]!.get! = bound ∧
  id < st.nodes.length ∧
  st.nodes[id]!.isSome
  →
  WholePartitionReceived bbounds st.nodes[id]!.get!.votes ∧
  Quorum.majority (Partition.count honest) (Partition.count bbounds)

noncomputable def NodeReceivedWholeBoundedPartitionFromSources {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (id : NodeID) (bound : Time) : Prop :=
  ∀ src : NodeID,
    NodeReceivedWholeBoundedPartitionFromSource crypto codec cparams
      st id src bound

noncomputable def NodeReceivedWholeBoundedPartition {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (id : NodeID) : Prop :=
  let honest := AbstractHSViewChangeVote.seqHonest st.nodes
  let stimes :=
    sourceDeadlines codec st.sched.delay st.sched.pendingm st.nodes id
  let bset := majorityTimeBoundSet (Partition.count honest) stimes
  let mmtime := Set_.min_ bset

  id < st.nodes.length ∧
  st.nodes[id]!.isSome ∧
  bset.card > 0
  →
  NodeReceivedWholeBoundedPartitionFromSources crypto codec cparams st id mmtime

noncomputable def AllNodesReceivedWholeBoundedPartitions {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) : Prop :=
  ∀ id : NodeID, NodeReceivedWholeBoundedPartition crypto codec cparams st id

theorem partitions_received_sent_for {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (id : NodeID)
    (h1 : Invar crypto codec cparams st)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome) (h3 :
      let honest := AbstractHSViewChangeVote.seqHonest st.nodes
      let stimes :=
        sourceDeadlines codec st.sched.delay st.sched.pendingm st.nodes id
      let bset := majorityTimeBoundSet (Partition.count honest) stimes
      bset.card > 0)
    (h4 : ProtocolStable codec st.nodes st.sched.pendingm)
    (h5 :
      let nodes := ProofBuilder.interpretNodes interpretNode codec cparams st
      AbstractHSViewChangeVote.MajoritySent nodes)
    (h6 : NodeReceivedWholeBoundedPartition crypto codec cparams st id) :
    st.nodes[id]!.get!.send.isSome := by
  obtain ⟨-, -, hsize, -, -, -, -, -, -, hsendiff, -, -, -, -, -, -, -, -, -,
      -, hcoll⟩ := h1.1 id h2
  obtain ⟨hkeys, hcount, -⟩ := hcoll
  have hsm := h1.2.2.2
  set stimes := sourceDeadlines codec st.sched.delay st.sched.pendingm
      st.nodes id with hst
  set H := Partition.count (AbstractHSViewChangeVote.seqHonest st.nodes) with hH
  have hmin := Set_.min_mem _ h3
  obtain ⟨src, hsrc, hss, hsb, hsv⟩ := in_majorityTimeBoundSet _ _ _ hmin
  have hfrom := h6 ⟨h2.1, h2.2, h3⟩ src
  obtain ⟨hwhole, hmaj⟩ := hfrom ⟨by simpa [majorityTimeBounds] using hsrc,
                                      hsb, hss, hsv.symm,
    h2.1, h2.2⟩
  have hsl : stimes.length = st.nodes.length := sourceDeadlines_length _ _ _ _ _
  set vpart :=
      voterPartition st.nodes.length st.nodes[id]!.get!.voters with hvpart
  have hsub : Partition.sub_
      (boundedTime stimes (Set_.min_ (majorityTimeBoundSet H stimes)))
      vpart := by
    rw [Partition.sub_iff]
    refine ⟨by simp [boundedTime, hvpart, voterPartition, hsl], ?_⟩
    intro q hq1 hq2 hq
    rw [← getElem!_pos _ q hq1] at hq
    have hv := hwhole q ⟨hq1, hq⟩
    have hq' :
        q < st.nodes.length := by simpa [hvpart, voterPartition] using hq2
    rw [← getElem!_pos _ q hq2, hvpart, voterPartition,
        Dafny.Seq.getElem!_gen _ _ q hq']
    simp only [decide_eq_true_eq]
    rw [hkeys, Dafny.Map.mem_keys]
    exact hv
  have hle := Partition.less_eq _ _ hsub
  rw [hcount] at hle
  have hsup : Quorum.superminority st.nodes[id]!.get!.params.size
      st.nodes[id]!.get!.voters.length := by
    rw [hsize]
    have hHle : H ≤ st.nodes.length := by
      have := Partition.count_spec (AbstractHSViewChangeVote.seqHonest st.nodes)
      rwa [← AbstractHSViewChangeVote.seqHonest_spec] at this
    simp only [← hst, ← hH] at hmaj hsm
    simp only [Quorum.majority, Quorum.superminority, Quorum.supermajority,
      decide_eq_true_eq] at hmaj hsm ⊢
    omega
  exact hsendiff.2 hsup

theorem partitions_received_sent {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto codec cparams st)
    (h3 : ProtocolStable codec st.nodes st.sched.pendingm) (h4 :
      let nodes := ProofBuilder.interpretNodes interpretNode codec cparams st
      AbstractHSViewChangeVote.MajoritySent nodes)
    (h5 : AllNodesReceivedWholeBoundedPartitions crypto codec cparams st) :
    let nodes := ProofBuilder.interpretNodes interpretNode codec cparams st
    AbstractHSViewChangeVote.seqHonest nodes =
      AbstractHSViewChangeVote.nodesSent nodes := by
  apply seqHonest_eq_nodesSent_of
  intro i hi hs
  have hne := majorityTimeBoundSet_nonempty crypto codec cparams st i h1
      h2 ⟨hi, hs⟩ h3 h4
  exact partitions_received_sent_for crypto codec cparams st i h2 ⟨hi, hs⟩
    (Nat.pos_of_ne_zero hne) h3 h4 (h5 i)

theorem computeDeadline_some
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State)
    (h : (computeDeadline codec cparams st).isSome) :
    let nodes := ProofBuilder.interpretNodes interpretNode codec cparams st
    ProtocolStable codec st.nodes st.sched.pendingm ∧
    ((AbstractHSViewChangeVote.seqHonest nodes =
      AbstractHSViewChangeVote.nodesSent nodes ∧
      computeDeadline codec cparams st = some (Set_.max_
          (honestDeadlineSet codec st.sched.delay st.sched.pendingm st.nodes) +
          st.sched.delay + 1)) ∨
     (AbstractHSViewChangeVote.seqHonest nodes ≠
      AbstractHSViewChangeVote.nodesSent nodes ∧
      AbstractHSViewChangeVote.MajoritySent nodes ∧
      computeDeadline codec cparams st = some (Set_.max_
          (honestMajorityDeadlineSet codec st.sched.delay st.sched.pendingm
          st.nodes) + st.sched.delay + st.sched.delay + 2))) := by
  intro nodes
  unfold computeDeadline at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with c1 c2 c3
  · simp at h
  · exact ⟨c2.1, Or.inl ⟨c2.2, rfl⟩⟩
  · refine ⟨c3.1, Or.inr ⟨fun he => c2 ⟨c3.1, he⟩, c3.2, rfl⟩⟩
  · simp at h

theorem interpretDeadline_clamp
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State)
    (h : (interpretDeadline codec cparams st).isSome) :
    (computeDeadline codec cparams st).isSome ∧
    (interpretDeadline codec cparams st).get! =
      max (computeDeadline codec cparams st).get! st.sched.time := by
  unfold interpretDeadline at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with c
  · refine ⟨c.1, ?_⟩
    simp only [Option.get!_some]
    unfold Time at *
    omega
  · refine ⟨h, ?_⟩
    simp only [not_and, not_le] at c
    have := c h
    unfold Time at *
    omega

theorem time_within_majority_deadline {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto codec cparams st)
    (h3 : ProtocolStable codec st.nodes st.sched.pendingm) (h4 :
      let nodes := ProofBuilder.interpretNodes interpretNode codec cparams st
      AbstractHSViewChangeVote.MajoritySent nodes)
    (h5 :
      let nodes := ProofBuilder.interpretNodes interpretNode codec cparams st
      AbstractHSViewChangeVote.seqHonest nodes ≠
        AbstractHSViewChangeVote.nodesSent nodes) :
    st.sched.time ≤ Set_.max_ (honestMajorityDeadlineSet codec st.sched.delay
        st.sched.pendingm st.nodes) + st.sched.delay + 1 := by
  have hall :
      ¬ AllNodesReceivedWholeBoundedPartitions crypto codec cparams st :=
    fun ha =>
      h5 (partitions_received_sent crypto codec cparams st h1 h2 h3 h4 ha)
  simp only [AllNodesReceivedWholeBoundedPartitions,
    NodeReceivedWholeBoundedPartition,
    NodeReceivedWholeBoundedPartitionFromSources,
      NodeReceivedWholeBoundedPartitionFromSource,
    not_forall] at hall
  obtain ⟨dest, ⟨hd, hnd, hcard⟩, src, ⟨hsl, hsb, hss, hsv, -, -⟩, hnot⟩ := hall
  set H := Partition.count (AbstractHSViewChangeVote.seqHonest st.nodes) with hH
  set stimes := sourceDeadlines codec st.sched.delay st.sched.pendingm
      st.nodes dest with hst
  set mm := Set_.min_ (majorityTimeBoundSet H stimes) with hmm
  have hsrc : src < stimes.length := by simpa [majorityTimeBounds] using hsl
  rw [majorityTimeBounds_get _ _ _ hsrc] at hsb
  simp only [Bool.and_eq_true] at hsb
  rw [hsv] at hsb
  have hwhole : ¬ WholePartitionReceived (boundedTime stimes mm)
      st.nodes[dest]!.get!.votes := fun hw => hnot ⟨hw, hsb.2⟩
  simp only [WholePartitionReceived, not_forall] at hwhole
  obtain ⟨sid, ⟨hsidl, hsidb⟩, hsidv⟩ := hwhole
  have hsl' : stimes.length = st.nodes.length :=
      sourceDeadlines_length _ _ _ _ _
  have hsid : sid < st.nodes.length := by
    rw [← hsl']; simpa [boundedTime] using hsidl
  rw [boundedTime_get _ _ _ (by rw [hsl']; exact hsid)] at hsidb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsidb
  obtain ⟨hsome, hle⟩ := hsidb
  rw [hst, sourceDeadlines_get _ _ _ _ _ _ hsid] at hsome hle
  simp only [hsidv, and_false, ↓reduceIte] at hsome hle
  have hfp : (firstPendingVoteBetween codec st.sched.pendingm st.nodes dest
      sid).isSome := by
    by_contra hc
    simp only [hc, and_false, ↓reduceIte, Option.isSome_none,
        Bool.false_eq_true] at hsome
  have hns : st.nodes[sid]!.isSome :=
      (firstPendingVoteBetween_sender codec _ _ _ _ hfp).2.1
  simp only [hns, hfp, and_self, ↓reduceIte, Option.get!_some] at hle
  have hmemp := firstPendingVoteBetween_mem codec _ _ _ _ hfp
  simp only [pendingVotesBetween, Finset.mem_filter] at hmemp
  obtain ⟨hin, -, hed, -⟩ := hmemp
  obtain ⟨-, -, htime, -⟩ := h2.2.2.1 _ hin
  have ht := htime (by rw [hed]; exact hd)
  have hmmin : mm ∈ honestMajorityDeadlineSet codec st.sched.delay
      st.sched.pendingm st.nodes := by
    simp only [honestMajorityDeadlineSet, Finset.mem_image, Finset.mem_filter,
        Finset.mem_range]
    exact ⟨dest, ⟨hd, hd, hnd⟩, rfl⟩
  have hmax := le_max_of _ _ hmmin
  unfold Time at *
  omega

theorem decreasing_deadline {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (tr : HSViewChangeNetwork.Transition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto codec cparams st)
    (hD : NodesAtDir crypto addr st)
    (h3 : Invar crypto codec cparams (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st tr))
    (h4 : st.sched.stable)
    (h5 : ProtocolStable codec st.nodes st.sched.pendingm)
    (h6 : match tr with | .local_ .. => True | _ => False)
    (h7 : match tr with | .local_ _ ctx _ => ValidContext st.nodes
                         ctx | _ => True)
    (h8 : (interpretDeadline codec cparams st).isSome)
    (h9 : (interpretDeadline codec cparams (EnumeratedNetwork.nextState crypto
        addr (HSViewChangeVoteImplementation.program.handle codec) st tr)).isSome) :
    let st' := EnumeratedNetwork.nextState crypto
      addr (HSViewChangeVoteImplementation.program.handle codec) st tr
    (interpretDeadline codec cparams st').get! ≤
      (interpretDeadline codec cparams st).get! := by
  intro st'
  have hloc : ∃ d ctx l, tr = .local_ d ctx l := by
    rcases tr with g | ⟨d, ctx, l⟩
    · exact (h6 : False).elim
    · exact ⟨d, ctx, l, rfl⟩
  have hfacts := NetworkSimplification.nextState_facts crypto
    addr (HSViewChangeVoteImplementation.program.handle codec) st tr
  have htime : st'.sched.time = st.sched.time := by
    apply hfacts.1
    rintro ⟨htr, -⟩
    obtain ⟨d, ctx, l, rfl⟩ := hloc
    cases htr
  have hdelay : st'.sched.delay = st.sched.delay := hfacts.2.1
  obtain ⟨hc, hDc⟩ := interpretDeadline_clamp codec cparams st h8
  obtain ⟨hc', hDc'⟩ := interpretDeadline_clamp codec cparams st' h9
  simp only [st'] at hDc' hc' htime hdelay ⊢
  rw [hDc, hDc', htime]
  suffices hsuff : (computeDeadline codec cparams
      (EnumeratedNetwork.nextState crypto
          addr (HSViewChangeVoteImplementation.program.handle codec) st tr)).get! ≤
      max (computeDeadline codec cparams st).get! st.sched.time by
    exact max_le hsuff (le_max_right _ _)
  obtain ⟨-, hcs⟩ := computeDeadline_some codec cparams st hc
  obtain ⟨hps', hcs'⟩ := computeDeadline_some codec cparams _ hc'
  have hkeep :
      (let nodes := ProofBuilder.interpretNodes interpretNode codec cparams st
       AbstractHSViewChangeVote.seqHonest nodes =
         AbstractHSViewChangeVote.nodesSent nodes) →
      (let nodes := ProofBuilder.interpretNodes interpretNode codec cparams
         (EnumeratedNetwork.nextState crypto
             addr (HSViewChangeVoteImplementation.program.handle codec) st tr)
       AbstractHSViewChangeVote.seqHonest nodes =
         AbstractHSViewChangeVote.nodesSent nodes) := by
    intro hall
    apply seqHonest_eq_nodesSent_of
    intro i hi' hs'
    have hlen := (next_is_some (addr := addr) crypto codec st tr i)
    have hi : i < st.nodes.length := by rw [← hlen.1]; exact hi'
    have hs : st.nodes[i]!.isSome := by rw [← hlen.2]; exact hs'
    exact (nextNode_monotone crypto (addr := addr) codec st tr i hi hs).2.2.2.1
      (sentOf_all_sent codec cparams st hall i hi hs)
  refine le_trans ?_ (le_max_left _ _)
  rcases hcs with ⟨heq, hcv⟩ | ⟨hne, hmaj, hcv⟩
  · rcases hcs' with ⟨heq', hcv'⟩ | ⟨hne', -, -⟩
    · rw [hcv, hcv']
      simp only [Option.get!_some]
      have := decreasing_honestDeadlineSet crypto (addr := addr) codec cparams st _ h1
        h2 hD h3 h4 h5 hps' (by obtain ⟨d, ctx, l, rfl⟩ := hloc; trivial)
        (by obtain ⟨d, ctx, l, rfl⟩ := hloc; exact h7) heq
      simp only at this
      rw [hdelay] at this ⊢
      unfold Time at *
      omega
    · exact absurd (hkeep heq) hne'
  · rcases hcs' with ⟨heq', hcv'⟩ | ⟨hne', -, hcv'⟩
    · rw [hcv, hcv']
      simp only [Option.get!_some]
      have hub : Set_.max_ (honestDeadlineSet codec
          (EnumeratedNetwork.nextState crypto
            addr (HSViewChangeVoteImplementation.program.handle codec) st
            tr).sched.delay
          (EnumeratedNetwork.nextState crypto
            addr (HSViewChangeVoteImplementation.program.handle codec) st
            tr).sched.pendingm
          (EnumeratedNetwork.nextState crypto
            addr (HSViewChangeVoteImplementation.program.handle codec) st
            tr).nodes) ≤ st.sched.time := by
        apply max_le_of
        intro x hx
        rw [← htime]
        exact honestDeadlineSet_upper_bound crypto codec cparams _ x h3 hx
      have hw := time_within_majority_deadline crypto codec cparams st
          h1 h2 h5 hmaj hne
      rw [hdelay] at hub ⊢
      unfold Time at *
      omega
    · rw [hcv, hcv']
      simp only [Option.get!_some]
      have := decreasing_honestMajorityDeadlineSet crypto (addr := addr) codec cparams st _ h1
        h2 hD h3 h4 h5 hps' (by obtain ⟨d, ctx, l, rfl⟩ := hloc; trivial)
        (by obtain ⟨d, ctx, l, rfl⟩ := hloc; exact h7) hmaj hne
      simp only at this
      rw [hdelay] at this ⊢
      unfold Time at *
      omega

theorem tickOk_deadline {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (params : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto codec params st)
    (h3 : EnumeratedNetwork.TickOk st.sched st.nodes.length)
    (h4 : (computeDeadline codec params st).isSome) :
    st.sched.time < (computeDeadline codec params st).get! := by
  obtain ⟨hps, hcs⟩ := computeDeadline_some codec params st h4
  rcases hcs with ⟨heq, hcv⟩ | ⟨hne, hmaj, hcv⟩
  · rw [hcv, Option.get!_some]
    have hnall : ¬ AbstractHSViewChangeVote.AllDelivered
        (ProofBuilder.interpretNodes interpretNode codec params st) := by
      intro hall
      have : computeDeadline codec params st = none := by
        unfold computeDeadline; dsimp only; simp only [hall, ↓reduceIte]
      rw [this] at h4; simp at h4
    simp only [AbstractHSViewChangeVote.allDelivered_iff, not_forall] at hnall
    obtain ⟨id, ⟨hidl, hids⟩, hrecv⟩ := hnall
    have hid : id <
        st.nodes.length := by simpa [ProofBuilder.interpretNodes] using hidl
    rw [interpretNodes_get _ _ _ _ hid] at hids hrecv
    rcases hn : st.nodes[id]! with _ | n
    · rw [hn] at hids; simp at hids
    rw [hn] at hrecv
    simp only [Option.get!_some, interpretNode, Bool.not_eq_true,
      Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hrecv
    have hns : st.nodes[id]!.isSome := by rw [hn]; rfl
    obtain ⟨-, -, hsize, -, -, -, hnosup, -, -, -, -, -, -, -, -, -, -, -, -,
        -, hcoll⟩ := h2.1 id ⟨hid, hns⟩
    obtain ⟨hkeys, hcount, -⟩ := hcoll
    rw [hn, Option.get!_some] at hsize hnosup hkeys hcount
    have hnosup := hnosup (by rw [hrecv]; rfl)
    simp only [NodeNoSupermajority, hsize] at hnosup
    have hsrc : ∃ src, src < st.nodes.length ∧ st.nodes[src]!.isSome ∧
        src ∉ n.votes := by
      by_contra hcon
      push Not at hcon
      have hsub : Partition.sub_ (AbstractHSViewChangeVote.seqHonest st.nodes)
          (voterPartition st.nodes.length n.voters) := by
        rw [Partition.sub_iff]
        refine
            ⟨by simp [AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes,
                 voterPartition], ?_⟩
        intro q hq1 hq2 hq
        have hq' : q < st.nodes.length := by
          simpa [AbstractHSViewChangeVote.seqHonest, EnumeratedNetwork.honestNodes]
            using hq1
        rw [← getElem!_pos _ q hq1, seqHonest_get _ _ hq'] at hq
        rw [← getElem!_pos _ q hq2, voterPartition,
            Dafny.Seq.getElem!_gen _ _ q hq']
        simp only [decide_eq_true_eq]
        rw [hkeys, Dafny.Map.mem_keys]
        exact hcon q hq' hq
      have hle := Partition.less_eq _ _ hsub
      rw [hcount] at hle
      have hsm := h2.2.2.2
      simp only [Quorum.supermajority, decide_eq_true_eq] at hsm hnosup
      omega
    obtain ⟨src, hsrcl, hsrcs, hsrcv⟩ := hsrc
    have hsend := sentOf_all_sent codec params st heq src hsrcl hsrcs
    have hvp : st.nodes[src]!.get!.vproof.isSome :=
      (h2.1 src ⟨hsrcl, hsrcs⟩).2.2.2.2.2.2.2.2.1 hsend
    have hlive := hps src id ⟨hsrcl, hsrcs, hid, hns, hsend, hvp⟩
    rw [hn, Option.get!_some] at hlive
    have hcard :
        (pendingVotesBetween codec st.sched.pendingm id src).card > 0 := by
      rcases hlive with h | h
      · exact h
      · exact absurd h hsrcv
    have hfp := (firstPendingVoteBetween_nonempty crypto codec params st src id
      h1 h2 hcard hsrcl hsrcs).2.2
    have hmemp := firstPendingVoteBetween_mem codec _ _ _ _ hfp
    simp only [pendingVotesBetween, Finset.mem_filter] at hmemp
    obtain ⟨hin, -, hed, -⟩ := hmemp
    have ht := h3.1 _ ⟨hin, by rw [hed]; exact hid⟩
    have hmem : honestCreatedBetween codec st.sched.delay st.sched.pendingm
        st.nodes id src ∈
        honestDeadlineSet codec st.sched.delay st.sched.pendingm st.nodes := by
      simp only [honestDeadlineSet, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range]
      exact ⟨(src, id), ⟨⟨hsrcl, hid⟩, hsrcl, hid, hsrcs, hns⟩, rfl⟩
    have hmax := le_max_of _ _ hmem
    rw [honestCreatedBetween_eq] at hmax
    rw [hn, Option.get!_some] at hmax
    simp only [hsrcv, and_false, ↓reduceIte, hfp] at hmax
    unfold Time at *
    omega
  · rw [hcv, Option.get!_some]
    have hw :=
        time_within_majority_deadline crypto codec params st h1 h2 hps hmaj hne
    unfold Time at *
    omega

theorem deadline_sets_no_pending
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (st : HSViewChangeNetwork.State) (h : st.sched.pendingm = ∅) : Set_.max_
      (honestDeadlineSet codec st.sched.delay st.sched.pendingm st.nodes) = 0 ∧
    Set_.max_ (honestMajorityDeadlineSet codec st.sched.delay st.sched.pendingm
        st.nodes) = 0 := by
  rw [h]
  constructor
  · apply Nat.le_zero.mp
    apply max_le_of
    intro x hx
    simp only [honestDeadlineSet, Finset.mem_image] at hx
    obtain ⟨p, -, rfl⟩ := hx
    have := firstPendingVoteBetween_no_pending codec st.nodes p.2 p.1
    simp only [Option.isNone_iff_eq_none] at this
    simp only [honestCreatedBetween, this]
    split_ifs <;> simp_all
  · apply Nat.le_zero.mp
    apply max_le_of
    intro x hx
    simp only [honestMajorityDeadlineSet, Finset.mem_image] at hx
    obtain ⟨dest, -, rfl⟩ := hx
    apply Nat.le_of_eq
    apply min_zero_of
    intro y hy
    obtain ⟨id, hid, hs, -, rfl⟩ := in_majorityTimeBoundSet _ _ _ hy
    rw [sourceDeadlines_length] at hid
    rw [sourceDeadlines_get _ _ _ _ _ _ hid] at hs ⊢
    have := firstPendingVoteBetween_no_pending codec st.nodes dest id
    simp only [Option.isNone_iff_eq_none] at this
    simp only [this] at hs ⊢
    split_ifs at hs ⊢ <;> simp_all

theorem honest_sent_is_majority
    (nodes : List (Option AbstractHSViewChangeVote.Node))
    (h1 : Quorum.supermajority nodes.length
      (Partition.count (AbstractHSViewChangeVote.seqHonest nodes)))
    (h2 : AbstractHSViewChangeVote.seqHonest nodes =
        AbstractHSViewChangeVote.nodesSent nodes) :
    AbstractHSViewChangeVote.MajoritySent nodes := by
  unfold AbstractHSViewChangeVote.MajoritySent
  rw [← h2]
  simp only [Quorum.supermajority, Quorum.majority, decide_eq_true_eq] at h1 ⊢
  omega

theorem no_majority_no_deadline {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (h : Invar crypto codec cparams st) :
    let nodes := ProofBuilder.interpretNodes interpretNode codec cparams st
    ¬ AbstractHSViewChangeVote.MajoritySent nodes →
      (interpretDeadline codec cparams st).isNone := by
  intro nodes hm
  have hs := supermajority_honest crypto codec cparams st h
  have hc : computeDeadline codec cparams st = none := by
    unfold computeDeadline
    dsimp only
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (honest_sent_is_majority _ hs h2.2) hm
    · exact absurd h3.2 hm
    · rfl
  simp [interpretDeadline, hc]

theorem interpretDeadline_upper_bound {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message)
    (cparams : List (Option HSViewChangeVoteAPI.Parameters))
    (st : HSViewChangeNetwork.State) (h : Invar crypto codec cparams st) :
    let d := interpretDeadline codec cparams st
    d.isSome → d.get! ≤ st.sched.time + st.sched.delay +
      st.sched.delay + 2 := by
  intro d hd
  have h1 : Set_.max_
      (honestDeadlineSet codec st.sched.delay st.sched.pendingm st.nodes) ≤
      st.sched.time :=
    max_le_of _ _
      (fun x hx => honestDeadlineSet_upper_bound crypto codec cparams st x h hx)
  have h2 : Set_.max_ (honestMajorityDeadlineSet codec st.sched.delay
      st.sched.pendingm st.nodes) ≤ st.sched.time := max_le_of _ _
      (fun x hx => honestMajorityDeadlineSet_upper_bound crypto codec
        cparams st x h hx)
  simp only [d, interpretDeadline] at hd ⊢
  split_ifs with hc
  · simp only [Option.get!_some]
    unfold Time at *
    omega
  · simp only [hc, ↓reduceIte] at hd
    unfold computeDeadline at hd ⊢
    dsimp only at hd ⊢
    unfold Time at *
    split_ifs at hd ⊢ <;>
                  first | (simp only [Option.get!_some]; omega) | simp at hd

theorem voteNewCertificateEquivalent_ok
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message) :
    AbstractHSViewChangeVote.VoteNewCertificateEquivalent
      (HSViewChangeRemoveNetwork.voteNewCertificate codec) := by
  intro check check' priv id src msg sigs h
  simp only [AbstractHSViewChangeVote.CheckPrepareCertificateEquivalence,
    AbstractHSViewChangeVote.CheckPrepareCertificateEquivalenceAt] at h
  simp only [HSViewChangeRemoveNetwork.voteNewCertificate,
      voteNewCertificateHelper, h]

theorem addPrepareCertificateEquivalent_ok {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message) :
    AbstractHSViewChangeVote.AddPrepareCertificateEquivalent
      (AddPrepareCertificate crypto codec) := by
  intro priv id msg sigs checkp checkp' checkv checkv' ⟨hp, hv⟩
  simp only [AbstractHSViewChangeVote.CheckPrepareCertificateEquivalence,
    AbstractHSViewChangeVote.CheckPrepareCertificateEquivalenceAt] at hp
  simp only [AbstractHSViewChangeVote.CheckViewProofEquivalence,
    AbstractHSViewChangeVote.CheckViewProofEquivalenceAt] at hv
  simp only [AddPrepareCertificate, hp, hv]

theorem privateViewProofCheckMonotonic_ok {Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes HSViewChangeVoteImplementation.Message) :
    AbstractHSViewChangeVote.PrivateViewProofCheckMonotonic
      (validator crypto codec).vcertx := by
  intro e e' priv vproof hm hs
  have key : ∀ cert, ExtractPrepareCertificateAllVotersOk crypto priv e cert →
      ExtractPrepareCertificateAllVotersOk crypto priv e' cert := by
    intro cert h idx hidx
    obtain ⟨a, b, c⟩ := h idx hidx
    refine ⟨a, b, fun hp => ?_⟩
    have := hm _ (c hp)
    rw [this]
    exact c hp
  simp only [validator, extractPrepareCertificate] at hs ⊢
  unfold extractPrepareCertificateHelper at hs ⊢
  dsimp only at hs ⊢
  split_ifs at hs ⊢ <;> simp_all

end HSViewChangeRemoveNetwork
