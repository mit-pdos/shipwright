import Lib4H.RelayedVote.Invar
import Framework.Link.ParamsProof

open Runtime (NodeID Time Signature Future)
open NodeRuntime (Verifier)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace RelayedRemoveNetwork

section VerifyBelowSize
open RelayedVoteImplementation

theorem verifyCertificate_verify_lt (codec : Codec.Bytes Message)
    (v v' : Verifier) (size : NodeID) (cert : Certificate)
    (hv : ∀ s d sig, s < size → v s d sig = v' s d sig) :
    verifyCertificate codec v size cert =
      verifyCertificate codec v' size cert := by
  by_cases hc : checkCertificateVoterIDs size cert.voters = true
  · have hlt := (certCheckVoterIDsIff size cert.voters).1 hc
    have : asyncVerifyCertificateSigs codec v cert =
        asyncVerifyCertificateSigs codec v' cert := by
      simp only [asyncVerifyCertificateSigs]
      congr 1; funext i
      have := hlt i i.2
      rw [getElem!_pos cert.voters i.1 i.2] at this
      exact hv _ _ _ this
    simp only [verifyCertificate, this]
  · simp only [Bool.not_eq_true] at hc
    simp only [verifyCertificate, hc, Bool.not_false, ↓reduceIte, ite_self]

theorem processNewVoteHelper_verify_lt {LazySig : Type}
    (chk : RelayedVoteAPI.CheckViewProofQ) (codec : Codec.Bytes Message)
    (node : Node LazySig) (v v' : Verifier) (evt : Runtime.Event)
    (hv : ∀ s d sig, s < node.params.size → v s d sig = v' s d sig) :
    processNewVoteHelper chk codec node v evt =
      processNewVoteHelper chk codec node v' evt := by
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rfl
  · rfl
  · rcases hm : codec.dec emsg with _ |
        (_ | ⟨src, data, proof⟩ | _ | ⟨vd, vs, proof⟩)
    · simp only [processNewVoteHelper, hm]
    · simp only [processNewVoteHelper, hm]
    · by_cases hs : src < node.params.size
      · simp only [processNewVoteHelper, hm, hv src data esigs[0]! hs]
      · have hs' : src ≥ node.params.size := Nat.le_of_not_lt hs
        simp only [processNewVoteHelper, hm, hs', ↓reduceIte, ite_self]
    all_goals simp only [processNewVoteHelper, hm]

theorem processNewVoteHelper2_verify_lt {LazySig : Type}
    (unseal_ : PreprepareAPI.UnsealQ) (codec : Codec.Bytes Message)
    (node : Node LazySig) (v v' : Verifier) (evt : Runtime.Event)
    (hv : ∀ s d sig, s < node.params.size → v s d sig = v' s d sig)
    (hl : leader node < node.params.size) :
    processNewVoteHelper2 unseal_ codec node v evt =
      processNewVoteHelper2 unseal_ codec node v' evt := by
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rfl
  · rfl
  · rcases hm : codec.dec emsg with _ |
        (_ | ⟨src, data, proof⟩ | _ | ⟨vd, vs, proof⟩)
    · simp only [processNewVoteHelper2, hm]
    · simp only [processNewVoteHelper2, hm]
    · by_cases hs : src < node.params.size
      · simp only [processNewVoteHelper2, hm, hv src data esigs[0]! hs]
      · have hs' : src ≥ node.params.size := Nat.le_of_not_lt hs
        simp only [processNewVoteHelper2, hm, hs', ↓reduceIte, ite_self]
    · simp only [processNewVoteHelper2, hm]
    · simp only [processNewVoteHelper2, hm, certificateFromLeader,
        hv (leader node) emsg esigs[0]! hl,
        verifyCertificate_verify_lt codec v v' _ _ hv] <;> rfl

theorem processNewCertificate_verify_lt {LazySig : Type}
    (chk : RelayedVoteAPI.CheckViewProofQ) (codec : Codec.Bytes Message)
    (node : Node LazySig) (v v' : Verifier)
    (emsg : Runtime.Message) (esigs : List Signature)
    (votedata : Runtime.Message)
    (voters : List (NodeID × Signature)) (proof : Option ViewProof)
    (hv : ∀ s d sig, s < node.params.size → v s d sig = v' s d sig)
    (hl : leader node < node.params.size) :
    processNewCertificate chk codec node v emsg esigs votedata voters proof =
      processNewCertificate chk codec node v' emsg esigs votedata voters
        proof := by
  simp only [processNewCertificate, certificateFromLeader,
    hv (leader node) emsg esigs[0]! hl,
    verifyCertificate_verify_lt codec v v' _ _ hv] <;> rfl

theorem interfaceHelper_nodeVerify {Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (node : Node LazySignature) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope)
    (sign : Runtime.Signer LazySignature)
    (evt : Runtime.Event) (hn : node.params.size ≤ honest.length)
    (hl : leader node < node.params.size) :
    interfaceHelper codec node
        { sys := { sign := sign,
                   verify := EnumeratedNetwork.nodeVerify crypto honest signed,
                   hash := crypto.hash },
          evt := evt } =
      interfaceHelper codec node
        { sys := { sign := sign,
                   verify := EnumeratedNetwork.verify crypto honest signed,
                   hash := crypto.hash },
          evt := evt } := by
  have hv : ∀ s d sig, s < node.params.size →
      EnumeratedNetwork.nodeVerify crypto honest signed s d sig =
        EnumeratedNetwork.verify crypto honest signed s d sig :=
    fun s d sig hs => by
      rw [EnumeratedNetwork.nodeVerify_of_lt crypto honest signed
        (Nat.lt_of_lt_of_le hs hn)]
  have hc : checkCertificate codec node
      { sys := { sign := sign,
                 verify := EnumeratedNetwork.nodeVerify crypto honest signed,
                 hash := crypto.hash },
        evt := evt } =
      checkCertificate codec node
        { sys := { sign := sign,
                   verify := EnumeratedNetwork.verify crypto honest signed,
                   hash := crypto.hash },
          evt := evt } := by
    funext cert
    simp only [checkCertificate, checkCertificateHelper,
      verifyCertificate_verify_lt codec _ _ _ _ hv]
  have hs : checkSendableMessage codec node
      { sys := { sign := sign,
                 verify := EnumeratedNetwork.nodeVerify crypto honest signed,
                 hash := crypto.hash },
        evt := evt } =
      checkSendableMessage codec node
        { sys := { sign := sign,
                   verify := EnumeratedNetwork.verify crypto honest signed,
                   hash := crypto.hash },
          evt := evt } := by
    funext chk
    simp only [checkSendableMessage, checkSendableVote, processNewVote,
      processNewVoteHelper_verify_lt _ codec node _ _ _ hv,
      processNewCertificate_verify_lt _ codec node _ _ _ _ _ _ _ hv hl]
    rfl
  simp only [interfaceHelper, hc, hs, checkEnterView,
    processNewVoteHelper2_verify_lt _ codec node _ _ _ hv hl]

end VerifyBelowSize

theorem countAppend (a b : Partition.T) :
    Partition.count (a ++ b) = Partition.count a + Partition.count b := by
  induction a with
  | nil => simp [Partition.count_nil]
  | cons x a ih => simp only [List.cons_append, Partition.count_cons, ih]; omega

theorem countGenMem (n : Nat) (S : Finset Nat) :
    Partition.count (Dafny.Seq.gen n (fun i : Fin n => decide (i.val ∈ S))) =
      ((Finset.range n).filter (· ∈ S)).card := by
  induction n with
  | zero => simp [Dafny.Seq.gen, Partition.count_nil]
  | succ n ih =>
    simp only [Dafny.Seq.gen] at ih ⊢
    rw [List.ofFn_succ_last, countAppend]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Finset.range_add_one, Finset.filter_insert]
    by_cases hn : n ∈ S
    · simp only [hn, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp)]
      simp [Partition.count_cons, Partition.count_nil]
    · simp only [hn, ↓reduceIte]
      simp [Partition.count_cons, Partition.count_nil]

theorem voterPartitionCount (size : Nat) (voters : List (NodeID × Signature)) :
    Partition.count (voterPartition size voters) = ((Finset.range size).filter
          (· ∈ RelayedVoteImplementation.voterIDs voters)).card :=
  countGenMem size _

theorem checkCertificateVoterIDsIff (size : NodeID)
    (voters : List (NodeID × Signature)) :
    RelayedVoteImplementation.checkCertificateVoterIDs size voters = true ↔
      ∀ i : Nat, i < voters.length → voters[i]!.1 < size := by
  induction voters with
  | nil => simp [RelayedVoteImplementation.checkCertificateVoterIDs]
  | cons v vs ih =>
    rw [RelayedVoteImplementation.checkCertificateVoterIDs]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero,
      List.drop_succ_cons, List.drop_zero, Bool.and_eq_true,
        decide_eq_true_eq, ih]
    constructor
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ j => simpa using h j (by omega)
    · intro h
      exact
          ⟨by simpa using h 0 (by omega),
               fun j hj => by simpa using h (j + 1) (by omega)⟩

abbrev SNode := RelayedVoteImplementation.Node LazySignature

theorem stepsHandleActive {Env : Type}
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Env RelayedVoteAPI.Context LazySignature)
    (hr : rt.ctx.retire () = false) :
    RelayedVoteImplementation.handleHelper codec node rt =
      RelayedVoteImplementation.handleActive codec node rt := by
  simp [RelayedVoteImplementation.handleHelper, hr]

theorem stepsNextStateLocal {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler SNode RelayedVoteAPI.Context Nonce)
    (st : EnumeratedNetwork.State SNode) (dest : Nat)
        (ctx : RelayedVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
        (hok : EnumeratedNetwork.TransitionOk st
      (EnumeratedNetwork.Transition.local_ dest ctx l :
          EnumeratedNetwork.Transition
          RelayedVoteAPI.Context Nonce)) :
    EnumeratedNetwork.nextState crypto addr handle st (.local_ dest ctx l) =
      let evt := EnumeratedNetwork.transitionEvent crypto
        (EnumeratedNetwork.Transition.local_ dest ctx l :
            EnumeratedNetwork.Transition
            RelayedVoteAPI.Context Nonce)
      let time := if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0
      let procs := EnumeratedNetwork.procedures crypto
          (EnumeratedNetwork.honestNodes st.nodes)
                                                                               st.sched.signed time
      let input : Runtime.Input Buffer RelayedVoteAPI.Context LazySignature :=
        { sys := procs, env := ∅, ctx := ctx, evt := evt }
      let r := handle st.nodes[dest]!.get! input
      { st with
        sched := EnumeratedNetwork.schedTransmit crypto addr
            (EnumeratedNetwork.schedHandle st.sched
                (.local_ dest ctx l)) r.2 dest,
        nodes := st.nodes.set dest (some r.1) } := by
  rw [EnumeratedNetwork.nextState]
  split
  · contradiction
  simp only [Option.get_eq_get!]

theorem stepsAtNodes {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (st : EnumeratedNetwork.State SNode) (node : SNode) (time : Time)
    (env : Buffer) (ctx : RelayedVoteAPI.Context) (evt : Runtime.Event)
    (hdir : node.params.dir.dir = (crypto.directory addr))
    (hsz : node.params.size = st.nodes.length) :
    Runtime.Input.atNodes node.params.dir
      ({ sys := EnumeratedNetwork.procedures crypto
           (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed time,
         env := env, ctx := ctx, evt := evt } :
        Runtime.Input Buffer RelayedVoteAPI.Context LazySignature) =
      { sys := EnumeratedNetwork.nodeProcedures crypto node.params.dir
          (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed time,
        env := env, ctx := ctx, evt := evt } := by
  simp only [Runtime.Input.atNodes]
  rw [EnumeratedNetwork.procedures_atNodes crypto _ _ _ _ hdir.symm (by
    rw [show node.params.dir.size = st.nodes.length from hsz]
    simp [EnumeratedNetwork.honestNodes])]

theorem nodeInvar_dir {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    {codec : Codec.Bytes RelayedVoteImplementation.Message}
    {st : EnumeratedNetwork.State SNode} {id : NodeID} {node : SNode}
    (h : NodeInvar crypto addr codec st id node) :
    node.params.dir.dir = (crypto.directory addr) :=
  h.2.2.2.2.2.2.2.2.2.2.1

theorem nodeInvar_leader {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    {codec : Codec.Bytes RelayedVoteImplementation.Message}
    {st : EnumeratedNetwork.State SNode} {id : NodeID} {node : SNode}
    (h : NodeInvar crypto addr codec st id node) :
    RelayedVoteImplementation.leader node < node.params.dir.size :=
  ProtocolDefinitions.leader_lt _ _ _ h.2.2.2.2.2.2.2.2.2.2.2.1

theorem stepsSchedTransmitPending {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members} (sched : EnumeratedNetwork.Schedule)
    (buf : Buffer) (src : Nat) :
    sched.pendingm ⊆
      (EnumeratedNetwork.schedTransmit crypto addr sched buf src).pendingm := by
  unfold EnumeratedNetwork.schedTransmit
  split <;> simp

theorem stepsNextStateCases {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler SNode RelayedVoteAPI.Context Nonce)
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :
    let st' := EnumeratedNetwork.nextState crypto addr handle st tr
    (st' = st ∨ st' =
        { st with sched := EnumeratedNetwork.schedHandle st.sched tr } ∨
      st' = { st with sched := { st.sched with stable := true } } ∨
      st' = { st with sched := { st.sched with time := st.sched.time + 1 } } ∨
      ∃ dest ctx l,
          tr = .local_ dest ctx l ∧ EnumeratedNetwork.TransitionOk st tr ∧
        st' = EnumeratedNetwork.nextState crypto addr handle st
            (.local_ dest ctx l)) := by
  intro st'
  by_cases hok : EnumeratedNetwork.TransitionOk st tr
  · cases tr with
    | global g =>
      cases g
      · right; right; left
        simp only [st', EnumeratedNetwork.nextState]; split
        · contradiction
        · rfl
      · right; right; right; left
        simp only [st', EnumeratedNetwork.nextState]; split
        · contradiction
        · rfl
      · left
        simp only [st', EnumeratedNetwork.nextState]; split
        · contradiction
        · rfl
    | local_ dest ctx l =>
       exact Or.inr (Or.inr (Or.inr (Or.inr ⟨dest, ctx, l, rfl, hok, rfl⟩)))
  · simp only
      [st', EnumeratedNetwork.nextState, hok, not_false_eq_true, ↓reduceDIte]
    split
    · right; left; rfl
    · right; left; rfl
    · left; rfl

theorem stepsNodesLength {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler SNode RelayedVoteAPI.Context Nonce)
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :
    (EnumeratedNetwork.nextState crypto addr handle st tr).nodes.length =
        st.nodes.length := by
  rcases stepsNextStateCases crypto (addr := addr) handle st
      tr with h | h | h | h | ⟨dest, ctx, l, rfl, hok, h⟩
  all_goals rw [h]
  rw [stepsNextStateLocal crypto (addr := addr) handle st dest ctx l hok]
  simp

theorem stepsPendingRemoved {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler SNode RelayedVoteAPI.Context Nonce)
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (e : EnumeratedNetwork.MessageEvent) (h1 : e ∈ st.sched.pendingm)
    (h2 : e ∉
        (EnumeratedNetwork.nextState crypto addr handle st tr).sched.pendingm) :
    match tr with
    | .local_ dest _ (.message created src msg presigs) =>
      e = { created := created, dest := dest, src := src, msg := msg,
            sigs := EnumeratedNetwork.presigsMessages presigs }
    | _ => False := by
  have key : e ∉ (EnumeratedNetwork.schedHandle st.sched tr).pendingm := by
    rcases stepsNextStateCases crypto (addr := addr) handle st
        tr with h | h | h | h | ⟨dest, ctx, l, rfl, hok, h⟩
    · rw [h] at h2; exact absurd h1 h2
    · rw [h] at h2; exact h2
    · rw [h] at h2; exact absurd h1 h2
    · rw [h] at h2; exact absurd h1 h2
    · rw [h, stepsNextStateLocal crypto (addr := addr) handle st dest ctx l hok] at h2
      exact fun hm => h2 (stepsSchedTransmitPending _ _ _ _ hm)
  unfold EnumeratedNetwork.schedHandle at key
  split at key
  · simp only [Finset.mem_sdiff, Finset.mem_singleton, not_and, not_not] at key
    exact key h1
  · split at key <;> (try split at key) <;> exact absurd h1 key
  next h3 h4 => exfalso; exact key h1

theorem stepsHandleVoteAccept {Env : Type}
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Env RelayedVoteAPI.Context LazySignature)
    (emsg : Runtime.Message) (esigs : List LazySignature)
    (src : NodeID) (data : Runtime.Message) (proof : Option ViewProof)
    (val : ViewValue)
    (hevt : rt.evt = .message emsg esigs) (hr : rt.ctx.retire () = false)
    (hdec : codec.dec emsg = some (.vote src data proof))
    (hnv : src ∉ node.votes) (hsz : src < node.params.size)
    (hlen : esigs.length = 1) (hvp : node.vproof.isSome = true)
    (hdata : codec.dec data = some (.rawVote val))
    (hok : rt.sys.verify src data esigs[0]! () = true)
    (hnc : node.cert.isSome = false)
    (hlead : RelayedVoteImplementation.isLeader node = true) :
    let vlist := if hd : data ∈ node.voters then node.voters.get data hd else []
    (RelayedVoteImplementation.handleHelper codec node rt).1.voters =
      node.voters.insert data (vlist ++ [(src, esigs[0]!)]) ∧
    (RelayedVoteImplementation.handleHelper codec node rt).1.votes =
      node.votes.insert src (data, esigs[0]!) := by
  rw [stepsHandleActive codec node rt hr]
  intro vlist
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at hevt hok
  subst hevt
  have hsz' : ¬ src ≥ node.params.size := Nat.not_le.mpr hsz
  simp only [RelayedVoteImplementation.handleActive, hdec, hnv, hsz', hlen,
    hvp, hdata, hok, hnc, hlead, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  have hvn : node.vproof.isNone = false := by cases h : node.vproof <;> simp_all
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, hvn, Bool.false_and,
    Bool.false_eq_true, RuntimeLibrary.futureTrue, Bool.and_self]
  split <;> split <;> simp_all [vlist]

theorem stepsSetGet {T : Type} [Inhabited T] (l : List (Option T)) (i : Nat)
    (x : T) (h : i < l.length) : (l.set i (some x))[i]!.get! = x := by
  rw [getElem!_pos _ i (by simpa using h)]
  simp

theorem stepsDiteGet {K V : Type} [DecidableEq K]
    (m : Dafny.Map K (List V)) (k : K) {_ : Decidable (k ∈ m)} :
    (if h : k ∈ m then m.get k h else []) = (m.get? k).getD [] := by
  split
  · rename_i h; rw [Dafny.Map.get_eq_get? m k h]; rfl
  · rename_i h; rw [(Dafny.Map.get?_eq_none_iff m k).2 h]; rfl

theorem stepsInv (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (h : Codec.Invertible codec) (m : RelayedVoteImplementation.Message) :
    codec.dec (codec.enc m) = some m := by
  simpa [Codec.invertibleFor] using h m

theorem stepsVoterPartitionAt (n : Nat)
    (voters : List (NodeID × Signature)) (i : Nat) (h : i < n) :
    (voterPartition n voters)[i]! =
      decide (i ∈ RelayedVoteImplementation.voterIDs voters) := by
  rw [getElem!_pos _ i (by simp [voterPartition]; exact h)]
  simp [voterPartition]

theorem stepsVoterIDsAppend (voters : List (NodeID × Signature))
    (src : NodeID) (sig : Signature) :
    src ∈ RelayedVoteImplementation.voterIDs (voters ++ [(src, sig)]) := by
  simp only [RelayedVoteImplementation.voterIDs, Dafny.Set.mem_ofFn]
  refine ⟨voters.length, by simp, ?_⟩
  rw [getElem!_pos _ _ (by simp)]
  simp

theorem stepsSeqHonestAt {T : Type} (nodes : List (Option T)) (i : Nat)
    (h : i < nodes.length) :
    (AbstractRelayedVote.seqHonest nodes)[i]! = nodes[i]!.isSome := by
  rw [getElem!_pos _ i
      (by simp [AbstractRelayedVote.seqHonest,
          EnumeratedNetwork.honestNodes]; exact h)]
  simp [AbstractRelayedVote.seqHonest, EnumeratedNetwork.honestNodes,
      getElem!_pos nodes i h]

theorem stepsNhvpartAt (hpart vpart : Partition.T)
    (h : hpart.length = vpart.length) (i : Nat) (hi : i < hpart.length) :
    i < (Partition.compl_ (Partition.and_ hpart vpart) hpart).length ∧
    (Partition.compl_ (Partition.and_ hpart vpart) hpart)[i]! =
      (!(hpart[i]! && vpart[i]!) && hpart[i]!) := by
  have hs : Partition.sub_ (Partition.and_ hpart vpart) hpart = true :=
    (Partition.and_sub hpart vpart h).1
  rw [Partition.compl_eq hs, Partition.and_eq h]
  have hv : i < vpart.length := by omega
  refine ⟨by simp [h]; omega, ?_⟩
  rw [getElem!_pos _ i (by simp [h]; omega), getElem!_pos hpart i hi,
    getElem!_pos vpart i (by omega)]
  simp

theorem stepsIsLeaderIff {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (id : NodeID) (node : SNode)
    (h : NodeInvar crypto addr codec st id node) :
    RelayedVoteImplementation.isLeader node = true ↔
      id = interpretLeader st.nodes := by
  obtain ⟨hp, hsz, hid, -⟩ := h
  have h0 : node.params.leader0 = (interpretParams st.nodes).leader0 :=
    congrArg RelayedVoteAPI.PublicParameters.leader0 hp
  have hv : node.params.view = (interpretParams st.nodes).view :=
    congrArg RelayedVoteAPI.PublicParameters.view hp
  simp only [RelayedVoteImplementation.isLeader,
    RelayedVoteImplementation.leader, RelayedVoteAPI.leader, interpretLeader,
    AbstractRelayedVote.leaderOf, beq_iff_eq, hid, hsz, h0, hv]

theorem stepsLeaderEq {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (id : NodeID) (node : SNode)
    (h : NodeInvar crypto addr codec st id node) :
    RelayedVoteImplementation.leader node = interpretLeader st.nodes := by
  obtain ⟨hp, hsz, hid, -⟩ := h
  have h0 : node.params.leader0 = (interpretParams st.nodes).leader0 :=
    congrArg RelayedVoteAPI.PublicParameters.leader0 hp
  have hv : node.params.view = (interpretParams st.nodes).view :=
    congrArg RelayedVoteAPI.PublicParameters.view hp
  simp only [RelayedVoteImplementation.leader, RelayedVoteAPI.leader,
    interpretLeader, AbstractRelayedVote.leaderOf, hsz, h0, hv]

theorem stepsCertFromLeaderOfSpec {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (id : NodeID) (node : SNode)
    (h : NodeInvar crypto addr codec st id node)
    (msg : Runtime.Message) (sigs : List Signature)
    (hl : AbstractRelayedVote.IsLeader (interpretParams st.nodes) st.nodes.length id ∨
      (validator crypto codec).fromLeader (interpretPrivate st)
        (AbstractRelayedVote.leaderOf (interpretParams st.nodes) st.nodes.length)
        msg sigs) :
    RelayedVoteImplementation.certificateFromLeader node
      (EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed) msg sigs = true := by
  have hL := stepsLeaderEq crypto codec st id node h
  have hlt : RelayedVoteImplementation.leader node < node.params.dir.size :=
    nodeInvar_leader h
  have hsz : node.params.dir.size = st.nodes.length := by
    exact h.2.1
  simp only [RelayedVoteImplementation.certificateFromLeader, Bool.or_eq_true]
  rcases hl with hl | ⟨h1, h2⟩
  · left
    exact (stepsIsLeaderIff crypto codec st id node h).2 hl
  · right
    have hlt' : interpretLeader st.nodes <
        (EnumeratedNetwork.honestNodes st.nodes).length := by
      have hlen' : (EnumeratedNetwork.honestNodes st.nodes).length =
          st.nodes.length := by simp [EnumeratedNetwork.honestNodes]
      rw [hlen', ← hL, ← hsz]; exact hlt
    simp only [Bool.and_eq_true, beq_iff_eq, h1, true_and, hL]
    rw [EnumeratedNetwork.nodeVerify_of_lt crypto _ _ hlt']
    exact h2

theorem stepsSpecOfCertFromLeader {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (id : NodeID) (node : SNode)
    (h : NodeInvar crypto addr codec st id node) (verify : Verifier)
    (hv : ∀ d sig u, verify (RelayedVoteImplementation.leader node) d sig u =
      EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed (RelayedVoteImplementation.leader node) d sig u)
    (msg : Runtime.Message) (sigs : List Signature)
    (hfl : RelayedVoteImplementation.certificateFromLeader node verify msg sigs =
      true) :
    AbstractRelayedVote.IsLeader (interpretParams st.nodes) st.nodes.length id ∨
      (validator crypto codec).fromLeader (interpretPrivate st)
        (AbstractRelayedVote.leaderOf (interpretParams st.nodes) st.nodes.length)
        msg sigs := by
  have hL := stepsLeaderEq crypto codec st id node h
  simp only [RelayedVoteImplementation.certificateFromLeader, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, hv] at hfl
  rcases hfl with hl | ⟨h1, h2⟩
  · exact Or.inl ((stepsIsLeaderIff crypto codec st id node h).1 hl)
  · right
    rw [hL] at h2
    exact ⟨h1, h2⟩

theorem stepsReceivePendingVoteCore {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec)
    (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = id | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st)
    (hpv : PendingVotesInvar codec st)
    (h5 : evt ∈ pendingVotesBetween codec st.sched.pendingm id src)
    (h6 : match tr with
      | .local_ dest _ (.message created lsrc msg presigs) =>
        id = dest ∧
        src = lsrc ∧
        msg = evt.msg ∧
        created = evt.created ∧
        EnumeratedNetwork.presigsMessages presigs = evt.sigs
      | _ => False)

    (h7 : id < st.nodes.length)
    (h8 : st.nodes[id]!.isSome = true)
    (h9 : st.nodes[id]!.get!.vproof.isSome = true)
    (h10 : src < st.nodes.length)
    (h11 : st.nodes[src]!.isSome = true)
    (h12 : st.nodes[src]!.get!.send.isSome = true)
    (h13 : src ∉ st.nodes[id]!.get!.votes)
    (h14 : st.nodes[id]!.get!.cert.isSome = false)
    (hlead : id = interpretLeader st.nodes) :
    match tr with
    | .local_ dest _ (.message _ lsrc _ _) =>
      let st' := EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr
      let node' := st'.nodes[dest]!.get!
      let data := codec.enc (.rawVote st.nodes[lsrc]!.get!.send.get!)
      let hpart := AbstractRelayedVote.seqHonest st.nodes
      let voters' :=
          if h : data ∈ node'.voters then node'.voters.get data h else []
      let vpart' := voterPartition st'.nodes.length voters'
      let hvpart' := Partition.and_ hpart vpart'
      let nhvpart' := Partition.compl_ hvpart' hpart
      lsrc < nhvpart'.length ∧ ¬ nhvpart'[lsrc]! = true
    | _ => False := by
  match tr, hret, h6 with
  | .local_ dest ctx (.message created lsrc msg presigs), hret,
      ⟨hid, hsrc, hmsg, hcr, hps⟩ =>
  subst hid hsrc hmsg hcr
  have hr : ctx.retire () = false := by
    cases hc : ctx.retire ()
    · rfl
    · exact absurd ⟨⟨hc, trivial⟩, rfl⟩ hret
  simp only [pendingVotesBetween, Finset.mem_filter] at h5
  obtain ⟨hin, hes, hed, hdec, hvote⟩ := h5
  have hsrcinv := h2 src ⟨h10, h11⟩
  have hidinv := h2 id ⟨h7, h8⟩
  obtain ⟨-, hmsgeq, hsigs⟩ := hpv evt ⟨hin, by rw [hes]; exact h10, by rw
                                                                         [hes];
                                                                         exact
                                                                         h11,
    by rw [hed]; exact h7, by rw [hed]; exact h8, hdec⟩ hvote
  rw [hes] at hmsgeq hsigs
  set data := codec.enc (.rawVote st.nodes[src]!.get!.send.get!) with hdata
  obtain ⟨proof, hdecm⟩ : ∃ proof, codec.dec evt.msg =
      some (.vote src data proof) := by
    rcases hmsgeq with h | ⟨-, h⟩
    · exact ⟨none, by rw [h]; exact stepsInv codec h1 _⟩
    · exact ⟨_, by rw [h]; exact stepsInv codec h1 _⟩
  have hdecd : codec.dec data = some (.rawVote st.nodes[src]!.get!.send.get!) :=
    stepsInv codec h1 _
  have hok : EnumeratedNetwork.TransitionOk st
      (EnumeratedNetwork.Transition.local_ id ctx
      (.message evt.created src evt.msg presigs) :
        EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :=
            ⟨h7, h8, trivial⟩
  rw [stepsNextStateLocal crypto (addr := addr) _ st id ctx _ hok]
  simp only [List.length_set]
  set node := st.nodes[id]!.get! with hnode
  have hp1 : presigs.length = 1 := by
    rw [← EnumeratedNetwork.presigsMessages_spec, hps, hsigs]; rfl
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hp1
  have hp0 : p.1 = data := by
    simpa [EnumeratedNetwork.presigsMessages, Dafny.Seq.gen, hsigs] using hps
  have hsm : EnumeratedNetwork.signMessages crypto [p] src =
      [crypto.sig (src, data, p.2)] := by
    simp [EnumeratedNetwork.signMessages, Dafny.Seq.gen, hp0]
  rw [stepsSetGet _ _ _ h7]
  rw [stepsDiteGet]
  simp only [RelayedVoteImplementation.program,
      RelayedVoteImplementation.handle]
  rw [stepsAtNodes crypto (addr := addr) st node _ _ _ _ (nodeInvar_dir hidinv) hidinv.2.1]
  have hnv : src ∉ node.votes := h13
  have hsz : src < node.params.size := by rw [hidinv.2.1]; exact h10
  have hvp : node.vproof.isSome = true := h9
  rw
    [(stepsHandleVoteAccept codec node _ evt.msg _ src data proof _ rfl hr hdecm
    hnv hsz rfl hvp hdecd ?_ h14
    ((stepsIsLeaderIff crypto (addr := addr) codec st id node hidinv).2 hlead)).1]
  · rw [← hdata, Dafny.Map.get?_insert, Option.getD_some]
    have hl : (AbstractRelayedVote.seqHonest st.nodes).length =
        (voterPartition st.nodes.length
          ((if hd : data ∈ node.voters then node.voters.get data hd else []) ++
            [(src, (EnumeratedNetwork.signMessages crypto
                [p] src)[0]!)])).length := by
      simp [AbstractRelayedVote.seqHonest, EnumeratedNetwork.honestNodes,
          voterPartition]
    have hsl : src < (AbstractRelayedVote.seqHonest st.nodes).length := by
      simpa [AbstractRelayedVote.seqHonest,
          EnumeratedNetwork.honestNodes] using h10
    obtain ⟨hlt, heq⟩ := stepsNhvpartAt _ _ hl src hsl
    refine ⟨hlt, ?_⟩
    rw [heq, stepsSeqHonestAt _ _ h10, stepsVoterPartitionAt _ _ _ h10, h11]
    simp [stepsVoterIDsAppend]
  · have henv := hsrcinv.2.2.2.2.2.1 h12
    simp only [EnumeratedNetwork.nodeProcedures,
      EnumeratedNetwork.nodeVerify_eq_true_iff, EnumeratedNetwork.verify, hsm,
      decide_eq_true_eq]
    refine ⟨by simpa [EnumeratedNetwork.honestNodes] using h10, ⟨p.2, ?_⟩,
      fun _ => henv⟩
    simp

theorem receive_pending_vote {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec)
    (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = id | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st)
    (hpv : PendingVotesInvar codec st)
    (h4 : SendProofInvar st.nodes)
    (h5 : evt ∈ pendingVotesBetween codec st.sched.pendingm id src)
    (h6 :
      let st' := EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr
      evt ∉ pendingVotesBetween codec st'.sched.pendingm id src)

    (h7 : id < st.nodes.length)
    (h8 : st.nodes[id]!.isSome = true)
    (h9 : st.nodes[id]!.get!.vproof.isSome = true)
    (h10 : src < st.nodes.length)
    (h11 : st.nodes[src]!.isSome = true)
    (h12 : st.nodes[src]!.get!.send.isSome = true)
    (h13 : src ∉ st.nodes[id]!.get!.votes)
    (h14 : st.nodes[id]!.get!.cert.isSome = false)
    (hlead : id = interpretLeader st.nodes) :
    match tr with
    | .local_ dest _ (.message _ lsrc _ _) =>
      id = dest ∧
      src = lsrc ∧

      (let st' := EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr
      let node' := st'.nodes[dest]!.get!
      let data := codec.enc (.rawVote st.nodes[lsrc]!.get!.send.get!)
      let hpart := AbstractRelayedVote.seqHonest st.nodes
      let voters' :=
          if h : data ∈ node'.voters then node'.voters.get data h else []
      let vpart' := voterPartition st'.nodes.length voters'
      let hvpart' := Partition.and_ hpart vpart'
      let nhvpart' := Partition.compl_ hvpart' hpart
      lsrc < nhvpart'.length ∧ ¬ nhvpart'[lsrc]! = true)
    | _ => False := by
  have h5' := h5
  simp only [pendingVotesBetween, Finset.mem_filter] at h5' h6
  obtain ⟨hin, hes, hed, hdec, hvote⟩ := h5'
  have hout : evt ∉ (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st
        tr).sched.pendingm :=
    fun h => h6 ⟨h, hes, hed, hdec, hvote⟩
  have hrem := stepsPendingRemoved crypto (addr := addr) _ st tr evt hin hout
  have halt := stepsReceivePendingVoteCore crypto (addr := addr) codec st tr evt id src h1
      hret h2 h3 hpv h5
  cases tr with
  | global g => exact hrem.elim
  | local_ dest ctx l =>
    cases l with
    | message created lsrc msg presigs =>
      rw [hrem] at hes hed
      simp only at hes hed
      exact ⟨hed.symm, hes.symm, halt ⟨hed.symm, hes.symm, by rw [hrem], by rw
                                                                             [hrem],
        by rw [hrem]⟩ h7 h8 h9 h10 h11 h12 h13 h14 hlead⟩
    | _ => exact hrem.elim

theorem receive_pending_vote_alternate {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec)
    (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = id | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st)
    (hpv : PendingVotesInvar codec st)
    (h4 : SendProofInvar st.nodes)
    (h5 : evt ∈ pendingVotesBetween codec st.sched.pendingm id src)
    (h6 : match tr with
      | .local_ dest _ (.message created lsrc msg presigs) =>
        id = dest ∧
        src = lsrc ∧
        msg = evt.msg ∧
        created = evt.created ∧
        EnumeratedNetwork.presigsMessages presigs = evt.sigs
      | _ => False)

    (h7 : id < st.nodes.length)
    (h8 : st.nodes[id]!.isSome = true)
    (h9 : st.nodes[id]!.get!.vproof.isSome = true)
    (h10 : src < st.nodes.length)
    (h11 : st.nodes[src]!.isSome = true)
    (h12 : st.nodes[src]!.get!.send.isSome = true)
    (h13 : src ∉ st.nodes[id]!.get!.votes)
    (h14 : st.nodes[id]!.get!.cert.isSome = false)
    (hlead : id = interpretLeader st.nodes) :
    match tr with
    | .local_ dest _ (.message _ lsrc _ _) =>
      let st' := EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr
      let node' := st'.nodes[dest]!.get!
      let data := codec.enc (.rawVote st.nodes[lsrc]!.get!.send.get!)
      let hpart := AbstractRelayedVote.seqHonest st.nodes
      let voters' :=
          if h : data ∈ node'.voters then node'.voters.get data h else []
      let vpart' := voterPartition st'.nodes.length voters'
      let hvpart' := Partition.and_ hpart vpart'
      let nhvpart' := Partition.compl_ hvpart' hpart
      lsrc < nhvpart'.length ∧ ¬ nhvpart'[lsrc]! = true
    | _ => False :=
  stepsReceivePendingVoteCore crypto (addr := addr) codec st tr evt id src h1 hret h2 h3
    hpv h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hlead

theorem stepsMinMem (xs : Finset Nat) (h : xs.card > 0) :
    Set_.min_ xs ∈ xs ∧ ∀ y ∈ xs, Set_.min_ xs ≤ y := by
  have hM := Set_.min_spec xs
  simp only [show ¬ xs.card = 0 by omega, ↓reduceIte, Set_.boundedLess,
    decide_eq_true_eq] at hM
  exact hM

def StepsVoteShape (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (node : SNode) (src : NodeID) (e : EnumeratedNetwork.MessageEvent) : Prop :=
  let data := codec.enc (.rawVote node.send.get!)
  e.sigs = [data] ∧
  (e.msg = codec.enc (.vote src data none) ∨
    (node.vproof.isSome = true ∧ e.msg = codec.enc
        (.vote src data (some node.vproof.get!.1))))

theorem stepsFirstPendingVoteEq
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent)
    (nodes : List (Option SNode)) (dest src : NodeID)
    (h1 : src < nodes.length) (h2 : nodes[src]!.isSome = true)
    (h3 : nodes[src]!.get!.send.isSome = true)
    (h4 : (pendingVotesBetween codec pendingm dest src).card > 0)
    (h5 : ∀ e ∈ pendingVotesBetween codec pendingm dest src,
      StepsVoteShape codec nodes[src]!.get! src e) :
    ∃ e, firstPendingVoteBetween codec pendingm nodes dest src = some e ∧
      e ∈ pendingVotesBetween codec pendingm dest src ∧
      e.created = Set_.min_ (messageEventCreatedSet
          (pendingVotesBetween codec pendingm dest src)) := by
  set pending := pendingVotesBetween codec pendingm dest src with hpending
  have hcs : (messageEventCreatedSet pending).card > 0 := by
    simp only [messageEventCreatedSet]
    rw [gt_iff_lt, Finset.card_pos] at h4 ⊢
    exact h4.image _
  obtain ⟨hmin, -⟩ := stepsMinMem _ hcs
  simp only [messageEventCreatedSet, Finset.mem_image] at hmin
  obtain ⟨e, he, hec⟩ := hmin
  have he' := he
  simp only [hpending, pendingVotesBetween, Finset.mem_filter] at he'
  obtain ⟨-, hes, hed, -, -⟩ := he'
  obtain ⟨hsig, hmsg⟩ := h5 e he
  simp only [firstPendingVoteBetween]
  rw [← hpending]
  simp only [h1, h2, h3, h4, and_self, ↓reduceIte]
  have heq : e = ⟨Set_.min_ (messageEventCreatedSet pending), dest, src,
      e.msg, e.sigs⟩ := by
    cases e; simp only at hec hes hed ⊢; rw [hec, hes, hed]; rfl
  split_ifs with hA hB hC
  · exact ⟨_, rfl, hA, rfl⟩
  · exact ⟨_, rfl, hC, rfl⟩
  · exfalso
    rcases hmsg with hm | ⟨-, hm⟩
    · exact hA (by rw [heq, hm, hsig] at he; exact he)
    · exact hC (by rw [heq, hm, hsig] at he; exact he)
  · exfalso
    rcases hmsg with hm | ⟨hv, -⟩
    · exact hA (by rw [heq, hm, hsig] at he; exact he)
    · exact hB hv

def PendingLeaderSigned {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : EnumeratedNetwork.State (RelayedVoteImplementation.Node LazySignature))
    (id : NodeID) (msg : Runtime.Message) (lsrc : NodeID)
    (presigs : List (Runtime.Message × Nonce)) : Prop :=
  RelayedVoteImplementation.certificateFromLeader st.nodes[id]!.get!
    (EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes st.nodes)
      st.sched.signed) msg (EnumeratedNetwork.signMessages crypto presigs lsrc) = true

theorem pendingLeaderSigned_of_leader {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State (RelayedVoteImplementation.Node LazySignature))
    (id : NodeID) (msg : Runtime.Message) (lsrc : NodeID)
    (presigs : List (Runtime.Message × Nonce))
    (h2 : NodesInvar crypto addr codec st) (h7 : id < st.nodes.length)
    (h8 : st.nodes[id]!.isSome = true) (hl : id = interpretLeader st.nodes) :
    PendingLeaderSigned crypto st id msg lsrc presigs := by
  have h := (stepsIsLeaderIff crypto codec st id _ (h2 id ⟨h7, h8⟩)).2 hl
  simp only [PendingLeaderSigned, RelayedVoteImplementation.certificateFromLeader, h,
    Bool.true_or]

theorem leaderCertSigned_of {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State (RelayedVoteImplementation.Node LazySignature))
    (hss : SchedSigsSigned st.sched)
    (hpc : ∀ evt, PendingCertificateInvar codec st evt)
    (hn : NodesInvar crypto addr codec st)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID)
    (presigs : List (Runtime.Message × Nonce))
    (he : evt ∈ pendingCertificatesBetween codec st.sched.pendingm id
      (interpretLeader st.nodes))
    (hidl : id < st.nodes.length) (hids : st.nodes[id]!.isSome = true)
    (hLl : interpretLeader st.nodes < st.nodes.length)
    (hLs : st.nodes[interpretLeader st.nodes]!.isSome = true)
    (hps : EnumeratedNetwork.presigsMessages presigs = evt.sigs) :
    PendingLeaderSigned crypto st id evt.msg (interpretLeader st.nodes) presigs := by
  simp only [pendingCertificatesBetween, Finset.mem_filter] at he
  obtain ⟨hpm, hsrc, hdst, hdec, hcert⟩ := he
  have hpci := hpc evt ⟨hpm, by rw [hsrc]; exact hLl, by rw [hsrc]; exact hLs,
    by rw [hdst]; exact hidl, by rw [hdst]; exact hids, hdec⟩ hcert
  have hsigs : evt.sigs = [evt.msg] := by
    rw [hpci.2.2]; simp [hsrc]
  have hsg : ({ src := interpretLeader st.nodes, msg := evt.msg } :
      EnumeratedNetwork.Envelope) ∈ st.sched.signed := by
    have := hss evt hpm evt.msg (by simp [hsigs]); rwa [hsrc] at this
  rw [hsigs] at hps
  have hlen : presigs.length = 1 := by
    have := EnumeratedNetwork.presigsMessages_spec presigs; rw [hps] at this; simpa using this.symm
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hlen
  have hp1 : p.1 = evt.msg := by
    simpa [EnumeratedNetwork.presigsMessages, Dafny.Seq.gen] using hps
  have hL := stepsLeaderEq crypto (addr := addr) codec st id _ (hn id ⟨hidl, hids⟩)
  simp only [PendingLeaderSigned, RelayedVoteImplementation.certificateFromLeader, Bool.or_eq_true]
  right
  simp only [EnumeratedNetwork.signMessages, Dafny.Seq.gen, hL]
  simp [EnumeratedNetwork.nodeVerify, EnumeratedNetwork.honestNodes, hLl,
    EnumeratedNetwork.verify, EnumeratedNetwork.ValidSig, hp1, hsg]
  exact ⟨p.2, rfl⟩

def StepsCertShape (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (ldr : NodeID) (node : SNode) (e : EnumeratedNetwork.MessageEvent) : Prop :=
  e.sigs = (if e.src = ldr then [e.msg] else []) ∧
  (e.msg = codec.enc (.certificate node.cert.get!.1.votedata
      node.cert.get!.1.voters none) ∨
    (node.vproof.isSome = true ∧ e.msg = codec.enc (.certificate
      node.cert.get!.1.votedata node.cert.get!.1.voters
      (some node.vproof.get!.1))))

theorem stepsFirstPendingCertificateEq
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent)
    (nodes : List (Option SNode)) (dest src : NodeID)
    (h1 : src < nodes.length) (h2 : nodes[src]!.isSome = true)
    (h3 : nodes[src]!.get!.cert.isSome = true)
    (h4 : (pendingCertificatesBetween codec pendingm dest src).card > 0)
    (h5 : ∀ e ∈ pendingCertificatesBetween codec pendingm dest src,
      StepsCertShape codec (interpretLeader nodes) nodes[src]!.get! e) :
    ∃ e, firstPendingCertificateBetween codec pendingm nodes dest src = some e ∧
      e ∈ pendingCertificatesBetween codec pendingm dest src ∧
      e.created = Set_.min_ (messageEventCreatedSet
          (pendingCertificatesBetween codec pendingm dest src)) := by
  set pending := pendingCertificatesBetween codec pendingm dest src
    with hpending
  have hcs : (messageEventCreatedSet pending).card > 0 := by
    simp only [messageEventCreatedSet]
    rw [gt_iff_lt, Finset.card_pos] at h4 ⊢
    exact h4.image _
  obtain ⟨hmin, -⟩ := stepsMinMem _ hcs
  simp only [messageEventCreatedSet, Finset.mem_image] at hmin
  obtain ⟨e, he, hec⟩ := hmin
  have he' := he
  simp only [hpending, pendingCertificatesBetween, Finset.mem_filter] at he'
  obtain ⟨-, hes, hed, -, -⟩ := he'
  obtain ⟨hsig, hmsg⟩ := h5 e he
  simp only [firstPendingCertificateBetween]
  rw [← hpending]
  simp only [h1, h2, h3, h4, and_self, ↓reduceIte]
  have heq : e = ⟨Set_.min_ (messageEventCreatedSet pending), dest, src,
      e.msg, e.sigs⟩ := by
    cases e; simp only at hec hes hed ⊢; rw [hec, hes, hed]; rfl
  have hsig' : e.sigs =
      if src = interpretLeader nodes then [e.msg] else [] := by
    rw [← hes]; exact hsig
  by_cases hL : src = interpretLeader nodes
  all_goals
    first
      | simp only [if_pos hL] at hsig' ⊢
      | simp only [if_neg hL] at hsig' ⊢
    split_ifs with hA hB hC
    · exact ⟨_, rfl, hA, rfl⟩
    · exact ⟨_, rfl, hC, rfl⟩
    · exfalso
      rcases hmsg with hm | ⟨-, hm⟩
      · exact hA (by rw [heq, hsig', hm] at he; exact he)
      · exact hC (by rw [heq, hsig', hm] at he; exact he)
    · exfalso
      rcases hmsg with hm | ⟨hv, -⟩
      · exact hA (by rw [heq, hsig', hm] at he; exact he)
      · exact hB hv

theorem stepsHandleRetry {Env : Type}
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Env RelayedVoteAPI.Context LazySignature)
    (emsg : Runtime.Message) (esigs : List LazySignature) (r : NodeID)
    (hevt : rt.evt = .message emsg esigs) (hr : rt.ctx.retire () = false)
    (hdec : codec.dec emsg = some (.retry r))
    (hvp : node.vproof.isSome = true) (hsd : node.send.isSome = true)
    (hnc : node.cert = none) :
    RelayedVoteImplementation.handleHelper codec node rt =
      (node, rt.sys.transmit rt.env r
        (codec.enc (.vote node.params.id (codec.enc (.rawVote node.send.get!))
          (some node.vproof.get!.1)))
        [rt.sys.sign (codec.enc (.rawVote node.send.get!))]) := by
  rw [stepsHandleActive codec node rt hr]
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at hevt
  subst hevt
  simp [RelayedVoteImplementation.handleActive, hdec, hvp, hsd, hnc]

theorem stepsHandleRetryCert {Env : Type}
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Env RelayedVoteAPI.Context LazySignature)
    (emsg : Runtime.Message) (esigs : List LazySignature) (r : NodeID)
    (hevt : rt.evt = .message emsg esigs) (hr : rt.ctx.retire () = false)
    (hdec : codec.dec emsg = some (.retry r))
    (hvp : node.vproof.isSome = true) (hc : node.cert.isSome = true) :
    RelayedVoteImplementation.handleHelper codec node rt =
      (node, rt.sys.transmit rt.env r
        (codec.enc (.certificate node.cert.get!.1.votedata
          node.cert.get!.1.voters (some node.vproof.get!.1)))
        (if RelayedVoteImplementation.isLeader node then
          [rt.sys.sign (codec.enc (.certificate node.cert.get!.1.votedata
            node.cert.get!.1.voters (some node.vproof.get!.1)))] else [])) := by
  rw [stepsHandleActive codec node rt hr]
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at hevt
  subst hevt
  obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 hc
  obtain ⟨vp, hvp'⟩ := Option.isSome_iff_exists.1 hvp
  simp [RelayedVoteImplementation.handleActive, hdec, hc', hvp']

theorem stepsHandleVoteNonLeader {Env : Type}
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Env RelayedVoteAPI.Context LazySignature)
    (emsg : Runtime.Message) (esigs : List LazySignature)
    (src : NodeID) (data : Runtime.Message) (proof : Option ViewProof)
    (hevt : rt.evt = .message emsg esigs) (hr : rt.ctx.retire () = false)
    (hdec : codec.dec emsg = some (.vote src data proof))
    (hnl : RelayedVoteImplementation.isLeader node = false) :
    RelayedVoteImplementation.handleHelper codec node rt = (node, rt.env) := by
  rw [stepsHandleActive codec node rt hr]
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at hevt
  subst hevt
  simp [RelayedVoteImplementation.handleActive, hdec, hnl]

theorem stepsHandleCertificateHeld {Env : Type}
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Env RelayedVoteAPI.Context LazySignature)
    (emsg : Runtime.Message) (esigs : List LazySignature)
    (votedata : Runtime.Message) (voters : List (NodeID × Signature))
    (proof : Option ViewProof)
    (hevt : rt.evt = .message emsg esigs) (hr : rt.ctx.retire () = false)
    (hdec : codec.dec emsg = some (.certificate votedata voters proof))
    (hc : node.cert.isSome = true) :
    RelayedVoteImplementation.handleHelper codec node rt = (node, rt.env) := by
  rw [stepsHandleActive codec node rt hr]
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at hevt
  subst hevt
  simp [RelayedVoteImplementation.handleActive, hdec, hc]

theorem stepsHandleCertificateNack {Env : Type}
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Env RelayedVoteAPI.Context LazySignature)
    (emsg : Runtime.Message) (esigs : List LazySignature)
    (votedata : Runtime.Message) (voters : List (NodeID × Signature))
    (hevt : rt.evt = .message emsg esigs) (hr : rt.ctx.retire () = false)
    (hdec : codec.dec emsg = some (.certificate votedata voters none))
    (hc : node.cert = none) (hvp : node.vproof = none)
    (hl : RelayedVoteImplementation.isLeader node = false) :
    RelayedVoteImplementation.handleHelper codec node rt =
      (node, rt.sys.transmit rt.env (RelayedVoteImplementation.leader node)
        (codec.enc (.retry node.params.id)) []) := by
  rw [stepsHandleActive codec node rt hr]
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at hevt
  subst hevt
  simp [RelayedVoteImplementation.handleActive, hdec, hc, hvp, hl]

theorem stepsHandleCertificateLeaderDrop {Env : Type}
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Env RelayedVoteAPI.Context LazySignature)
    (emsg : Runtime.Message) (esigs : List LazySignature)
    (votedata : Runtime.Message) (voters : List (NodeID × Signature))
    (proof : Option ViewProof)
    (hevt : rt.evt = .message emsg esigs) (hr : rt.ctx.retire () = false)
    (hdec : codec.dec emsg = some (.certificate votedata voters proof))
    (hc : node.cert = none) (hvp : node.vproof = none)
    (hl : RelayedVoteImplementation.isLeader node = true) :
    RelayedVoteImplementation.handleHelper codec node rt = (node, rt.env) := by
  rw [stepsHandleActive codec node rt hr]
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at hevt
  subst hevt
  simp [RelayedVoteImplementation.handleActive, hdec, hc, hvp, hl]

theorem stepsHandleCertificateAccept {Env : Type}
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Env RelayedVoteAPI.Context LazySignature)
    (emsg : Runtime.Message) (esigs : List LazySignature)
    (votedata : Runtime.Message) (voters : List (NodeID × Signature))
    (proof : Option ViewProof) (val : ViewValue)
    (hevt : rt.evt = .message emsg esigs) (hr : rt.ctx.retire () = false)
    (hdec : codec.dec emsg = some (.certificate votedata voters proof))
    (hc : node.cert = none)
    (hok0 : node.vproof.isNone = true → proof.isSome = true ∧
      (rt.ctx.unseal_ proof.get! ()).isSome = true)
    (hver : RelayedVoteImplementation.verifyCertificate codec rt.sys.verify
      node.params.size { votedata := votedata, voters := voters } () =
        some val)
    (hfl : RelayedVoteImplementation.certificateFromLeader node rt.sys.verify
      emsg esigs = true)
    (hlv : RelayedVoteImplementation.isLeader node = true →
      node.vproof.isSome = true) :
    RelayedVoteImplementation.handleHelper codec node rt =
      ({ node with
          vproof := if node.vproof.isSome then node.vproof else
            some (proof.get!, (rt.ctx.unseal_ proof.get! ()).get!.1,
              (rt.ctx.unseal_ proof.get! ()).get!.2),
          cert := some ({ votedata := votedata, voters := voters }, val) },
        if RelayedVoteImplementation.isLeader node then
          RuntimeLibrary.transmitAll rt.sys.transmit rt.env
            (codec.enc (.certificate votedata voters none))
            [rt.sys.sign (codec.enc (.certificate votedata voters none))]
            node.params.size
        else rt.env) := by
  rw [stepsHandleActive codec node rt hr]
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at hevt
  subst hevt
  simp only at hver hok0 hfl
  rcases hvp : node.vproof with _ | vp
  · obtain ⟨hp, hu⟩ := hok0 (by simp [hvp])
    have hl : RelayedVoteImplementation.isLeader node = false :=
      Bool.eq_false_iff.2 fun h => by simpa [hvp] using hlv h
    obtain ⟨p, rfl⟩ := Option.isSome_iff_exists.1 hp
    obtain ⟨u, hu'⟩ := Option.isSome_iff_exists.1 hu
    simp only [Option.get!_some] at hu'
    simp [RelayedVoteImplementation.handleActive, hdec, hc, hvp, hver,
      RuntimeLibrary.futureOptionBool, hu', hfl, hl]
  · simp [RelayedVoteImplementation.handleActive, hdec, hc, hvp, hver,
      RuntimeLibrary.futureTrue, hfl]

theorem stepsHandleCertificateReject {Env : Type}
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Env RelayedVoteAPI.Context LazySignature)
    (emsg : Runtime.Message) (esigs : List LazySignature)
    (votedata : Runtime.Message) (voters : List (NodeID × Signature))
    (proof : Option ViewProof)
    (hevt : rt.evt = .message emsg esigs) (hr : rt.ctx.retire () = false)
    (hdec : codec.dec emsg = some (.certificate votedata voters proof))
    (hc : node.cert = none)
    (hnn : ¬ (node.vproof.isNone = true ∧ proof.isNone = true))
    (hrej : (node.vproof.isNone = true ∧
        (rt.ctx.unseal_ proof.get! ()).isNone = true) ∨
      RelayedVoteImplementation.verifyCertificate codec rt.sys.verify
        node.params.size { votedata := votedata, voters := voters } () = none) :
    RelayedVoteImplementation.handleHelper codec node rt = (node, rt.env) := by
  rw [stepsHandleActive codec node rt hr]
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at hevt
  subst hevt
  simp only at hrej
  rcases hvp : node.vproof with _ | vp
  · rcases proof with _ | p
    · exact absurd ⟨by simp [hvp], rfl⟩ hnn
    rcases hrej with ⟨-, hu⟩ | hrej
    · simp only [Option.get!_some, Option.isNone_iff_eq_none] at hu
      simp [RelayedVoteImplementation.handleActive, hdec, hc, hvp,
        RuntimeLibrary.futureOptionBool, hu]
    · cases hu : ctx.unseal_ p () <;>
        simp [RelayedVoteImplementation.handleActive, hdec, hc, hvp,
          RuntimeLibrary.futureOptionBool, hu, hrej]
  · rcases hrej with ⟨hn, -⟩ | hrej
    · simp [hvp] at hn
    · simp [RelayedVoteImplementation.handleActive, hdec, hc, hvp,
        RuntimeLibrary.futureTrue, hrej]

theorem stepsHandleCertificateNotLeader {Env : Type}
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Env RelayedVoteAPI.Context LazySignature)
    (emsg : Runtime.Message) (esigs : List LazySignature)
    (votedata : Runtime.Message) (voters : List (NodeID × Signature))
    (proof : Option ViewProof)
    (hevt : rt.evt = .message emsg esigs) (hr : rt.ctx.retire () = false)
    (hdec : codec.dec emsg = some (.certificate votedata voters proof))
    (hc : node.cert = none)
    (hnn : ¬ (node.vproof.isNone = true ∧ proof.isNone = true))
    (hfl : RelayedVoteImplementation.certificateFromLeader node rt.sys.verify
      emsg esigs = false) :
    RelayedVoteImplementation.handleHelper codec node rt = (node, rt.env) := by
  rw [stepsHandleActive codec node rt hr]
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at hevt hfl
  subst hevt
  rcases hvp : node.vproof with _ | vp
  · rcases proof with _ | p
    · exact absurd ⟨by simp [hvp], rfl⟩ hnn
    simp [RelayedVoteImplementation.handleActive, hdec, hc, hvp, hfl]
  · simp [RelayedVoteImplementation.handleActive, hdec, hc, hvp, hfl]

theorem stepsSetSelf {T : Type} [Inhabited T] (l : List (Option T)) (i : Nat)
    (h : i < l.length)
    (h2 : l[i]!.isSome = true) : l.set i (some l[i]!.get!) = l := by
  apply List.ext_getElem (by simp)
  intro j h1 h3
  rw [List.getElem_set]
  split
  · subst_vars
    rw [getElem!_pos l j h] at h2 ⊢
    cases hx : l[j] with
    | none => rw [hx] at h2; simp at h2
    | some x => rfl
  · rfl

theorem stepsReceivePendingRetryCore {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec)
    (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = src | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st)
    (hpv : PendingVotesInvar codec st)
    (h4 : SendProofInvar st.nodes)
    (hpc : PendingCertificatesInvar codec st)
    (h5 : evt ∈ pendingRetriesBetween codec st.sched.pendingm src id)
    (h6 : match tr with
      | .local_ dest _ (.message created lsrc msg presigs) =>
        id = lsrc ∧
        src = dest ∧
        msg = evt.msg ∧
        created = evt.created ∧
        EnumeratedNetwork.presigsMessages presigs = evt.sigs
      | _ => False)

    (h7 : id < st.nodes.length)
    (h8 : st.nodes[id]!.isSome = true)
    (h10 : src < st.nodes.length)
    (h11 : st.nodes[src]!.isSome = true)
    (h12 : st.nodes[src]!.get!.send.isSome = true) :
    let st' := EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr
    (firstPendingVoteBetween codec st'.sched.pendingm st'.nodes id src).isSome =
        true ∨
    (firstPendingCertificateBetween codec st'.sched.pendingm st'.nodes id
      src).isSome = true := by
  match tr, hret, h6 with
  | .local_ dest ctx (.message created lsrc msg presigs), hret,
      ⟨hid, hsrc, hmsg, hcr, hps⟩ =>
  subst hid hsrc hmsg hcr
  have hr : ctx.retire () = false := by
    cases hc : ctx.retire ()
    · rfl
    · exact absurd ⟨⟨hc, trivial⟩, rfl⟩ hret
  intro st'
  simp only [pendingRetriesBetween, Finset.mem_filter] at h5
  obtain ⟨hin, hes, hed, hdec, hretry⟩ := h5
  obtain ⟨hstable, -, -, hpm⟩ := h3 evt hin
  rw [hes] at hpm
  obtain ⟨-, -, hpr⟩ := hpm ⟨h7, h8⟩
  obtain ⟨hmsgeq, -⟩ := hpr hretry
  have hsrcinv := h2 src ⟨h10, h11⟩
  have hvp : st.nodes[src]!.get!.vproof.isSome = true := h4 src ⟨h10, h11⟩ h12
  set node := st.nodes[src]!.get! with hnode
  set data := codec.enc (.rawVote node.send.get!) with hdata
  have hok : EnumeratedNetwork.TransitionOk st
      (EnumeratedNetwork.Transition.local_ src ctx
      (.message evt.created id evt.msg presigs) :
        EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :=
            ⟨h10, h11, trivial⟩
  have hst := stepsNextStateLocal crypto (addr := addr)
    ((RelayedVoteImplementation.program).handle codec) st src ctx _ hok
  simp only [RelayedVoteImplementation.program,
      RelayedVoteImplementation.handle] at hst
  rw [stepsAtNodes crypto (addr := addr) st node _ _ _ _ (nodeInvar_dir hsrcinv)
    hsrcinv.2.1] at hst
  have hnodes' : st.nodes.set src (some node) = st.nodes :=
      stepsSetSelf _ _ h10 h11
  have hpid : node.params.id = src := hsrcinv.2.2.1
  have hidl : id < node.params.dir.size := by
    rw [show node.params.dir.size = st.nodes.length from hsrcinv.2.1]; exact h7
  have hdirs := (nodeInvar_dir hsrcinv).symm
  by_cases hcs : node.cert.isSome = true
  ·
    right
    rw [stepsHandleRetryCert codec node _ evt.msg _ id rfl hr
      (by rw [hmsgeq]; exact stepsInv codec h1 _) hvp hcs] at hst
    simp only [st', RelayedVoteImplementation.program]
    rw [hst]
    simp only [EnumeratedNetwork.nodeProcedures,
      EnumeratedNetwork.nodeTransmit, hidl, ↓reduceIte,
      EnumeratedNetwork.transmit, EnumeratedNetwork.schedTransmit,
      EnumeratedNetwork.schedHandle, hstable, hnodes', EnumeratedNetwork.sign,
      stepsIsLeaderIff crypto codec st src node hsrcinv]
    simp only [Finset.empty_union,
      EnumeratedNetwork.transmitMessages_address! crypto addr _ hdirs hidl]
    set cm := codec.enc (.certificate node.cert.get!.1.votedata
      node.cert.get!.1.voters (some node.vproof.get!.1)) with hcm
    set cs : List Runtime.Message :=
      if src = interpretLeader st.nodes then [cm] else [] with hcsd
    have hshape : ∀ e ∈ pendingCertificatesBetween codec (st.sched.pendingm \
        {⟨evt.created, src, id, evt.msg,
            EnumeratedNetwork.presigsMessages presigs⟩} ∪
        {⟨st.sched.time, id, src, cm, cs⟩})
        id src, StepsCertShape codec (interpretLeader st.nodes)
          st.nodes[src]!.get! e := by
      intro e he
      simp only [pendingCertificatesBetween, Finset.mem_filter,
        Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton] at he
      obtain ⟨hmem, hes', hed', hdec', hev⟩ := he
      rcases hmem with ⟨hmem, -⟩ | hmem
      · obtain ⟨-, hm, hs⟩ := hpc e ⟨hmem, by rw [hes']; exact h10,
          by rw [hes']; exact h11, by rw [hed']; exact h7,
          by rw [hed']; exact h8, hdec'⟩ hev
        rw [hes'] at hm
        exact ⟨hs, hm.imp_left And.right⟩
      · subst hmem
        exact ⟨rfl, Or.inr ⟨hvp, rfl⟩⟩
    have hpos : (pendingCertificatesBetween codec (st.sched.pendingm \
        {⟨evt.created, src, id, evt.msg,
            EnumeratedNetwork.presigsMessages presigs⟩} ∪
        {⟨st.sched.time, id, src, cm, cs⟩}) id src).card > 0 := by
      apply Finset.card_pos.2
      refine ⟨⟨st.sched.time, id, src, cm, cs⟩, ?_⟩
      simp [pendingCertificatesBetween, hcm, stepsInv codec h1]
    obtain ⟨e, he, -, -⟩ := stepsFirstPendingCertificateEq codec _ st.nodes id
      src h10 h11 hcs hpos hshape
    rw [he]; rfl
  left
  rw [stepsHandleRetry codec node _ evt.msg _ id rfl hr
    (by rw [hmsgeq]; exact stepsInv codec h1 _) hvp h12
    (by simpa using hcs)] at hst
  simp only [st', RelayedVoteImplementation.program]
  rw [hst]
  simp only [EnumeratedNetwork.nodeProcedures, EnumeratedNetwork.nodeTransmit,
    hidl, ↓reduceIte, EnumeratedNetwork.transmit, EnumeratedNetwork.sign,
    EnumeratedNetwork.schedTransmit,
    EnumeratedNetwork.schedHandle, hstable, hnodes', hpid, ← hdata]
  simp only [Finset.empty_union,
    EnumeratedNetwork.transmitMessages_address! crypto addr _ hdirs hidl]
  have hshape : ∀ e ∈ pendingVotesBetween codec (st.sched.pendingm \
      {⟨evt.created, src, id, evt.msg,
          EnumeratedNetwork.presigsMessages presigs⟩} ∪
      {⟨st.sched.time, id, src,
          codec.enc (.vote src data (some node.vproof.get!.1)), [data]⟩})
      id src, StepsVoteShape codec st.nodes[src]!.get! src e := by
    intro e he
    simp only [pendingVotesBetween, Finset.mem_filter, Finset.mem_union,
      Finset.mem_sdiff, Finset.mem_singleton] at he
    obtain ⟨hmem, hes', hed', hdec', hev⟩ := he
    rcases hmem with ⟨hmem, -⟩ | hmem
    · obtain ⟨-, hm, hs⟩ := hpv e ⟨hmem, by rw [hes']; exact h10, by rw [hes'];
                                                                      exact h11,
        by rw [hed']; exact h7, by rw [hed']; exact h8, hdec'⟩ hev
      rw [hes'] at hm hs
      exact ⟨hs, hm⟩
    · subst hmem
      exact ⟨rfl, Or.inr ⟨hvp, rfl⟩⟩
  have hpos : (pendingVotesBetween codec (st.sched.pendingm \
      {⟨evt.created, src, id, evt.msg,
          EnumeratedNetwork.presigsMessages presigs⟩} ∪
      {⟨st.sched.time, id, src,
          codec.enc (.vote src data (some node.vproof.get!.1)), [data]⟩})
      id src).card > 0 := by
    apply Finset.card_pos.2
    refine ⟨⟨st.sched.time, id, src,
      codec.enc (.vote src data (some node.vproof.get!.1)), [data]⟩, ?_⟩
    simp [pendingVotesBetween, stepsInv codec h1]
  obtain ⟨e, he, -, -⟩ :=
      stepsFirstPendingVoteEq codec _ st.nodes id src h10 h11 h12 hpos hshape
  rw [he]; rfl

theorem receive_pending_retry {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec)
    (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = src | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st)
    (hpv : PendingVotesInvar codec st)
    (h4 : SendProofInvar st.nodes)
    (hpc : PendingCertificatesInvar codec st)
    (h5 : evt ∈ pendingRetriesBetween codec st.sched.pendingm src id)
    (h6 :
      let st' := EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr
      evt ∉ pendingRetriesBetween codec st'.sched.pendingm src id)

    (h7 : id < st.nodes.length)
    (h8 : st.nodes[id]!.isSome = true)
    (h9 : st.nodes[id]!.get!.vproof.isSome = true)
    (h10 : src < st.nodes.length)
    (h11 : st.nodes[src]!.isSome = true)
    (h12 : st.nodes[src]!.get!.send.isSome = true)
    (h13 : src ∉ st.nodes[id]!.get!.votes) :
    let st' := EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr
    (firstPendingVoteBetween codec st'.sched.pendingm st'.nodes id src).isSome =
        true ∨
    (firstPendingCertificateBetween codec st'.sched.pendingm st'.nodes id
      src).isSome = true := by
  have h5' := h5
  simp only [pendingRetriesBetween, Finset.mem_filter] at h5' h6
  obtain ⟨hin, hes, hed, hdec, hretry⟩ := h5'
  have hout : evt ∉ (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st
        tr).sched.pendingm :=
    fun h => h6 ⟨h, hes, hed, hdec, hretry⟩
  have hrem := stepsPendingRemoved crypto (addr := addr) _ st tr evt hin hout
  have halt :=
      stepsReceivePendingRetryCore crypto (addr := addr) codec st tr evt id src h1 hret
      h2 h3 hpv h4 hpc h5
  cases tr with
  | global g => exact hrem.elim
  | local_ dest ctx l =>
    cases l with
    | message created lsrc msg presigs =>
      rw [hrem] at hes hed
      simp only at hes hed
      exact halt ⟨hes.symm, hed.symm, by rw [hrem], by rw [hrem], by rw [hrem]⟩
          h7 h8 h10 h11 h12
    | _ => exact hrem.elim

theorem receive_pending_retry_alternate {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec)
    (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = src | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st)
    (hpv : PendingVotesInvar codec st)
    (h4 : SendProofInvar st.nodes)
    (hpc : PendingCertificatesInvar codec st)
    (h5 : evt ∈ pendingRetriesBetween codec st.sched.pendingm src id)
    (h6 : match tr with
      | .local_ dest _ (.message created lsrc msg presigs) =>
        id = lsrc ∧
        src = dest ∧
        msg = evt.msg ∧
        created = evt.created ∧
        EnumeratedNetwork.presigsMessages presigs = evt.sigs
      | _ => False)

    (h7 : id < st.nodes.length)
    (h8 : st.nodes[id]!.isSome = true)
    (h9 : st.nodes[id]!.get!.vproof.isSome = true)
    (h10 : src < st.nodes.length)
    (h11 : st.nodes[src]!.isSome = true)
    (h12 : st.nodes[src]!.get!.send.isSome = true)
    (h13 : src ∉ st.nodes[id]!.get!.votes) :
    let st' := EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr
    (firstPendingVoteBetween codec st'.sched.pendingm st'.nodes id src).isSome =
        true ∨
    (firstPendingCertificateBetween codec st'.sched.pendingm st'.nodes id
      src).isSome = true :=
  stepsReceivePendingRetryCore crypto (addr := addr) codec st tr evt id src h1 hret h2 h3
    hpv h4 hpc h5 h6 h7 h8 h10 h11 h12

theorem stepsReceivePendingRetryCertCore {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec) (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = src | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st)
    (hpc : PendingCertificatesInvar codec st)
    (h5 : evt ∈ pendingRetriesBetween codec st.sched.pendingm src id)
    (h6 : match tr with
      | .local_ dest _ (.message created lsrc msg presigs) =>
        id = lsrc ∧
        src = dest ∧
        msg = evt.msg ∧
        created = evt.created ∧
        EnumeratedNetwork.presigsMessages presigs = evt.sigs
      | _ => False)
    (h7 : id < st.nodes.length)
    (h8 : st.nodes[id]!.isSome = true)
    (h10 : src < st.nodes.length)
    (h11 : st.nodes[src]!.isSome = true)
    (h12 : st.nodes[src]!.get!.cert.isSome = true) :
    let st' := EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr
    (firstPendingCertificateBetween codec st'.sched.pendingm st'.nodes id
      src).isSome = true := by
  match tr, hret, h6 with
  | .local_ dest ctx (.message created lsrc msg presigs), hret,
      ⟨hid, hsrc, hmsg, hcr, hps⟩ =>
  subst hid hsrc hmsg hcr
  have hr : ctx.retire () = false := by
    cases hc : ctx.retire ()
    · rfl
    · exact absurd ⟨⟨hc, trivial⟩, rfl⟩ hret
  intro st'
  simp only [pendingRetriesBetween, Finset.mem_filter] at h5
  obtain ⟨hin, hes, hed, hdec, hretry⟩ := h5
  obtain ⟨hstable, -, -, hpm⟩ := h3 evt hin
  rw [hes] at hpm
  obtain ⟨-, -, hpr⟩ := hpm ⟨h7, h8⟩
  obtain ⟨hmsgeq, -⟩ := hpr hretry
  have hsrcinv := h2 src ⟨h10, h11⟩
  have hvp : st.nodes[src]!.get!.vproof.isSome = true :=
    hsrcinv.2.2.2.2.2.2.2.2.1 h12
  set node := st.nodes[src]!.get! with hnode
  have hok : EnumeratedNetwork.TransitionOk st
      (EnumeratedNetwork.Transition.local_ src ctx
      (.message evt.created id evt.msg presigs) :
        EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :=
            ⟨h10, h11, trivial⟩
  have hst := stepsNextStateLocal crypto (addr := addr)
    ((RelayedVoteImplementation.program).handle codec) st src ctx _ hok
  simp only [RelayedVoteImplementation.program,
      RelayedVoteImplementation.handle] at hst
  rw [stepsAtNodes crypto (addr := addr) st node _ _ _ _ (nodeInvar_dir hsrcinv)
    hsrcinv.2.1] at hst
  have hnodes' : st.nodes.set src (some node) = st.nodes :=
      stepsSetSelf _ _ h10 h11
  rw [stepsHandleRetryCert codec node _ evt.msg _ id rfl hr
    (by rw [hmsgeq]; exact stepsInv codec h1 _) hvp h12] at hst
  simp only [st', RelayedVoteImplementation.program]
  rw [hst]
  have hidl : id < node.params.dir.size := by
    rw [show node.params.dir.size = st.nodes.length from hsrcinv.2.1]; exact h7
  simp only [EnumeratedNetwork.nodeProcedures,
    EnumeratedNetwork.nodeTransmit, hidl, ↓reduceIte,
    EnumeratedNetwork.transmit, EnumeratedNetwork.schedTransmit,
    EnumeratedNetwork.schedHandle, hstable, hnodes', Finset.empty_union,
    EnumeratedNetwork.sign, stepsIsLeaderIff crypto codec st src node hsrcinv,
    EnumeratedNetwork.transmitMessages_address! crypto addr _
      (nodeInvar_dir hsrcinv).symm hidl]
  set cm := codec.enc (.certificate node.cert.get!.1.votedata
    node.cert.get!.1.voters (some node.vproof.get!.1)) with hcm
  set cs : List Runtime.Message :=
    if src = interpretLeader st.nodes then [cm] else [] with hcsd
  have hshape : ∀ e ∈ pendingCertificatesBetween codec (st.sched.pendingm \
      {⟨evt.created, src, id, evt.msg,
          EnumeratedNetwork.presigsMessages presigs⟩} ∪
      {⟨st.sched.time, id, src, cm, cs⟩})
      id src, StepsCertShape codec (interpretLeader st.nodes)
          st.nodes[src]!.get! e := by
    intro e he
    simp only [pendingCertificatesBetween, Finset.mem_filter,
      Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton] at he
    obtain ⟨hmem, hes', hed', hdec', hev⟩ := he
    rcases hmem with ⟨hmem, -⟩ | hmem
    · obtain ⟨-, hm, hs⟩ := hpc e ⟨hmem, by rw [hes']; exact h10,
        by rw [hes']; exact h11, by rw [hed']; exact h7,
        by rw [hed']; exact h8, hdec'⟩ hev
      rw [hes'] at hm
      exact ⟨hs, hm.imp_left And.right⟩
    · subst hmem
      exact ⟨rfl, Or.inr ⟨hvp, rfl⟩⟩
  have hpos : (pendingCertificatesBetween codec (st.sched.pendingm \
      {⟨evt.created, src, id, evt.msg,
          EnumeratedNetwork.presigsMessages presigs⟩} ∪
      {⟨st.sched.time, id, src, cm, cs⟩}) id src).card > 0 := by
    apply Finset.card_pos.2
    refine ⟨⟨st.sched.time, id, src, cm, cs⟩, ?_⟩
    simp [pendingCertificatesBetween, hcm, stepsInv codec h1]
  obtain ⟨e, he, -, -⟩ := stepsFirstPendingCertificateEq codec _ st.nodes id
    src h10 h11 h12 hpos hshape
  rw [he]; rfl

theorem receive_pending_retry_cert {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec)
    (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = src | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st)
    (hpc : PendingCertificatesInvar codec st)
    (h5 : evt ∈ pendingRetriesBetween codec st.sched.pendingm src id)
    (h6 :
      let st' := EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr
      evt ∉ pendingRetriesBetween codec st'.sched.pendingm src id)
    (h7 : id < st.nodes.length)
    (h8 : st.nodes[id]!.isSome = true)
    (h10 : src < st.nodes.length)
    (h11 : st.nodes[src]!.isSome = true)
    (h12 : st.nodes[src]!.get!.cert.isSome = true) :
    let st' := EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr
    (firstPendingCertificateBetween codec st'.sched.pendingm st'.nodes id
      src).isSome = true := by
  have h5' := h5
  simp only [pendingRetriesBetween, Finset.mem_filter] at h5' h6
  obtain ⟨hin, hes, hed, hdec, hretry⟩ := h5'
  have hout : evt ∉ (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st
        tr).sched.pendingm :=
    fun h => h6 ⟨h, hes, hed, hdec, hretry⟩
  have hrem := stepsPendingRemoved crypto (addr := addr) _ st tr evt hin hout
  have halt := stepsReceivePendingRetryCertCore crypto (addr := addr) codec st tr evt id src
    h1 hret h2 h3 hpc h5
  cases tr with
  | global g => exact hrem.elim
  | local_ dest ctx l =>
    cases l with
    | message created lsrc msg presigs =>
      rw [hrem] at hes hed
      simp only at hes hed
      exact halt ⟨hes.symm, hed.symm, by rw [hrem], by rw [hrem], by rw [hrem]⟩
          h7 h8 h10 h11 h12
    | _ => exact hrem.elim

theorem receive_pending_certificate_alternate {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec)
    (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = id | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st)
    (hpc : PendingCertificatesInvar codec st)
    (h5 : evt ∈ pendingCertificatesBetween codec st.sched.pendingm id src)
    (h6 : match tr with
      | .local_ dest _ (.message created lsrc msg presigs) =>
        id = dest ∧
        src = lsrc ∧
        msg = evt.msg ∧
        created = evt.created ∧
        EnumeratedNetwork.presigsMessages presigs = evt.sigs
      | _ => False)
    (h7 : id < st.nodes.length)
    (h8 : st.nodes[id]!.isSome = true)
    (h10 : src < st.nodes.length)
    (h11 : st.nodes[src]!.isSome = true)
    (h12 : st.nodes[src]!.get!.cert.isSome = true)
    (h14 : st.nodes[id]!.get!.cert.isSome = false)
    (hlead : src = interpretLeader st.nodes)
    (hvc : match tr with
      | .local_ _ ctx _ => st.nodes[src]!.get!.vproof.isSome = true →
        (ctx.unseal_ st.nodes[src]!.get!.vproof.get!.1 ()).isSome = true
      | .global _ => True)
    (hpls : id = interpretLeader st.nodes ∨
      (src = interpretLeader st.nodes ∧ SchedSigsSigned st.sched)) :
    match tr with
    | .local_ dest _ (.message _ lsrc _ _) =>
      let st' := EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr
      st'.nodes[dest]!.get!.cert.isSome = true ∨
        (pendingRetriesBetween codec st'.sched.pendingm lsrc dest).card > 0
    | _ => False := by
  match tr, hret, h6, hvc with
  | .local_ dest ctx (.message created lsrc msg presigs), hret,
      ⟨hid, hsrc, hmsg, hcr, hps⟩, hvc =>
  subst hid hsrc hmsg hcr
  have hpls' : PendingLeaderSigned crypto st id evt.msg src presigs := by
    rcases hpls with hl | ⟨hl, hlcs⟩
    · exact pendingLeaderSigned_of_leader crypto codec st id evt.msg src presigs h2 h7 h8 hl
    · subst hl; exact leaderCertSigned_of crypto (addr := addr) codec st hlcs hpc h2 evt id presigs h5 h7 h8 h10 h11 hps
  have hr : ctx.retire () = false := by
    cases hc : ctx.retire ()
    · rfl
    · exact absurd ⟨⟨hc, trivial⟩, rfl⟩ hret
  show _ ∨ _
  set st' := EnumeratedNetwork.nextState crypto addr
    ((RelayedVoteImplementation.program).handle codec) st
    (.local_ id ctx (.message evt.created src evt.msg presigs)) with hst'
  simp only [pendingCertificatesBetween, Finset.mem_filter] at h5
  obtain ⟨hin, hes, hed, hdec, hcm⟩ := h5
  obtain ⟨hstable, -, -, -⟩ := h3 evt hin
  obtain ⟨-, hmsgeq, -⟩ := hpc evt ⟨hin, by rw [hes]; exact h10,
    by rw [hes]; exact h11, by rw [hed]; exact h7, by rw [hed]; exact h8,
    hdec⟩ hcm
  rw [hes] at hmsgeq
  have hsrcinv := h2 src ⟨h10, h11⟩
  have hidinv := h2 id ⟨h7, h8⟩
  have hcinv := hsrcinv.2.2.2.2.2.2.2.2.2.1 h12
  have hsvp := hsrcinv.2.2.2.2.2.2.2.2.1 h12
  set c := st.nodes[src]!.get!.cert.get! with hc
  have hok : EnumeratedNetwork.TransitionOk st
      (EnumeratedNetwork.Transition.local_ id ctx
      (.message evt.created src evt.msg presigs) :
        EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :=
            ⟨h7, h8, trivial⟩
  have hst := stepsNextStateLocal crypto (addr := addr)
    ((RelayedVoteImplementation.program).handle codec) st id ctx _ hok
  simp only [RelayedVoteImplementation.program,
      RelayedVoteImplementation.handle] at hst
  set node := st.nodes[id]!.get! with hnode
  rw [stepsAtNodes crypto (addr := addr) st node _ _ _ _ (nodeInvar_dir hidinv)
    hidinv.2.1] at hst
  have hnc : node.cert = none := by simpa using h14
  have hlv : RelayedVoteImplementation.isLeader node = true →
      node.vproof.isSome = true := by
    intro h
    have hid := (stepsIsLeaderIff crypto (addr := addr) codec st id node
      hidinv).1 h
    rw [← hlead] at hid; subst hid
    rw [← hnode, hnc] at h12; simp at h12
  have hver : RelayedVoteImplementation.verifyCertificate codec
      (EnumeratedNetwork.nodeVerify crypto
        (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed)
      node.params.size { votedata := c.1.votedata, voters := c.1.voters } () =
        some c.2 := by
    have hl : (EnumeratedNetwork.honestNodes st.nodes).length =
        st.nodes.length := by simp [EnumeratedNetwork.honestNodes]
    rw [hidinv.2.1, ← hl, verifyCertificate_nodeVerify, hl]; exact hcinv
  have hacc : ∀ p : Option ViewProof,
      codec.dec evt.msg = some (.certificate c.1.votedata c.1.voters p) →
      (node.vproof.isNone = true → p.isSome = true ∧
        (ctx.unseal_ p.get! ()).isSome = true) →
      st'.nodes[id]!.get!.cert.isSome = true := by
    intro p hdp hok0
    rw [hst']
    simp only [RelayedVoteImplementation.program]
    rw [hst, stepsSetGet _ _ _ h7]
    rw [stepsHandleCertificateAccept codec node _ evt.msg _ c.1.votedata
      c.1.voters p c.2 rfl hr hdp hnc hok0 hver _ hlv]
    · rfl
    · exact hpls'
  rcases hvn : node.vproof with _ | vp
  · rcases hmsgeq with ⟨-, hm⟩ | ⟨-, hm⟩
    ·
      right
      have hdp : codec.dec evt.msg =
          some (.certificate c.1.votedata c.1.voters none) := by
        rw [hm]; exact stepsInv codec h1 _
      rw [stepsHandleCertificateNack codec node _ evt.msg _ c.1.votedata
        c.1.voters rfl hr hdp hnc hvn
        (Bool.eq_false_iff.2 fun h => by simpa [hvn] using hlv h)] at hst
      rw [hst']
      simp only [RelayedVoteImplementation.program]
      rw [hst]
      have hl : RelayedVoteImplementation.leader node = src := by
        have := (stepsIsLeaderIff crypto (addr := addr) codec st id node hidinv)
        obtain ⟨hp, hsz, -, -⟩ := hidinv
        rw [hlead]
        simp only [RelayedVoteImplementation.leader, RelayedVoteAPI.leader,
          interpretLeader, AbstractRelayedVote.leaderOf, hsz,
          congrArg RelayedVoteAPI.PublicParameters.leader0 hp,
          congrArg RelayedVoteAPI.PublicParameters.view hp]
      have hsl : src < node.params.dir.size := by
        rw [show node.params.dir.size = st.nodes.length from hidinv.2.1]
        exact h10
      simp only [EnumeratedNetwork.nodeProcedures,
        EnumeratedNetwork.nodeTransmit, hl, hsl, ↓reduceIte,
        EnumeratedNetwork.transmit, EnumeratedNetwork.schedTransmit,
        EnumeratedNetwork.schedHandle, hstable, Finset.empty_union,
        EnumeratedNetwork.transmitMessages_address! crypto addr _
          (nodeInvar_dir hidinv).symm hsl]
      apply Finset.card_pos.2
      refine ⟨⟨st.sched.time, src, id, codec.enc (.retry node.params.id), []⟩,
        ?_⟩
      simp [pendingRetriesBetween, stepsInv codec h1, hidinv.2.2.1]
    ·
      left
      have hdp : codec.dec evt.msg = some (.certificate c.1.votedata c.1.voters
          (some st.nodes[src]!.get!.vproof.get!.1)) := by
        rw [hm]; exact stepsInv codec h1 _
      exact hacc _ hdp (fun _ => ⟨rfl, hvc hsvp⟩)
  ·
    left
    rcases hmsgeq with ⟨-, hm⟩ | ⟨-, hm⟩
    · exact hacc _ (by rw [hm]; exact stepsInv codec h1 _)
        (fun h => by simp [hvn] at h)
    · exact hacc _ (by rw [hm]; exact stepsInv codec h1 _)
        (fun h => by simp [hvn] at h)

theorem receive_pending_certificate {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec)
    (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = id | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st)
    (hpc : PendingCertificatesInvar codec st)
    (h5 : evt ∈ pendingCertificatesBetween codec st.sched.pendingm id src)
    (h6 :
      let st' := EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr
      evt ∉ pendingCertificatesBetween codec st'.sched.pendingm id src)
    (h7 : id < st.nodes.length)
    (h8 : st.nodes[id]!.isSome = true)
    (h10 : src < st.nodes.length)
    (h11 : st.nodes[src]!.isSome = true)
    (h12 : st.nodes[src]!.get!.cert.isSome = true)
    (h14 : st.nodes[id]!.get!.cert.isSome = false)
    (hlead : src = interpretLeader st.nodes)
    (hvc : match tr with
      | .local_ _ ctx _ => st.nodes[src]!.get!.vproof.isSome = true →
        (ctx.unseal_ st.nodes[src]!.get!.vproof.get!.1 ()).isSome = true
      | .global _ => True)
    (hpls : id = interpretLeader st.nodes ∨
      (src = interpretLeader st.nodes ∧ SchedSigsSigned st.sched)) :
    match tr with
    | .local_ dest _ (.message _ lsrc _ _) =>
      id = dest ∧
      src = lsrc ∧
      (let st' := EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr
      st'.nodes[dest]!.get!.cert.isSome = true ∨
        (pendingRetriesBetween codec st'.sched.pendingm lsrc dest).card > 0)
    | _ => False := by
  have h5' := h5
  simp only [pendingCertificatesBetween, Finset.mem_filter] at h5' h6
  obtain ⟨hin, hes, hed, hdec, hcm⟩ := h5'
  have hout : evt ∉ (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st
        tr).sched.pendingm :=
    fun h => h6 ⟨h, hes, hed, hdec, hcm⟩
  have hrem := stepsPendingRemoved crypto (addr := addr) _ st tr evt hin hout
  have halt := receive_pending_certificate_alternate crypto (addr := addr) codec cparams st
    tr evt id src h1 hret h2 h3 hpc h5
  cases tr with
  | global g => exact hrem.elim
  | local_ dest ctx l =>
    cases l with
    | message created lsrc msg presigs =>
      rw [hrem] at hes hed
      simp only at hes hed
      exact ⟨hed.symm, hes.symm, halt ⟨hed.symm, hes.symm, by rw [hrem],
        by rw [hrem], by rw [hrem]⟩ h7 h8 h10 h11 h12 h14 hlead hvc hpls⟩
    | _ => exact hrem.elim

theorem receive_pending_certificate_adopt_alternate {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec)
    (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = id | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (hpc : PendingCertificatesInvar codec st)
    (h5 : evt ∈ pendingCertificatesBetween codec st.sched.pendingm id src)
    (h6 : match tr with
      | .local_ dest _ (.message created lsrc msg presigs) =>
        id = dest ∧
        src = lsrc ∧
        msg = evt.msg ∧
        created = evt.created ∧
        EnumeratedNetwork.presigsMessages presigs = evt.sigs
      | _ => False)
    (h7 : id < st.nodes.length)
    (h8 : st.nodes[id]!.isSome = true)
    (h10 : src < st.nodes.length)
    (h11 : st.nodes[src]!.isSome = true)
    (h14 : st.nodes[id]!.get!.cert.isSome = false)
    (hadopt : st.nodes[id]!.get!.vproof.isSome = true ∨
      (match tr with
        | .local_ _ ctx _ => st.nodes[src]!.get!.vproof.isSome = true ∧
          evt.msg = codec.enc (.certificate
            st.nodes[src]!.get!.cert.get!.1.votedata
            st.nodes[src]!.get!.cert.get!.1.voters
            (some st.nodes[src]!.get!.vproof.get!.1)) ∧
          (ctx.unseal_ st.nodes[src]!.get!.vproof.get!.1 ()).isSome = true
        | .global _ => False))
    (hpls : id = interpretLeader st.nodes ∨
      (src = interpretLeader st.nodes ∧ SchedSigsSigned st.sched))
    (hlvp : id = interpretLeader st.nodes →
      st.nodes[id]!.get!.vproof.isSome = true) :
    match tr with
    | .local_ dest _ (.message _ _ _ _) =>
      let st' := EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr
      st'.nodes[dest]!.get!.cert.isSome = true
    | _ => False := by
  match tr, hret, h6, hadopt with
  | .local_ dest ctx (.message created lsrc msg presigs), hret,
      ⟨hid, hsrc, hmsg, hcr, hps⟩, hadopt =>
  subst hid hsrc hmsg hcr
  have hpls' : PendingLeaderSigned crypto st id evt.msg src presigs := by
    rcases hpls with hl | ⟨hl, hlcs⟩
    · exact pendingLeaderSigned_of_leader crypto codec st id evt.msg src presigs h2 h7 h8 hl
    · subst hl; exact leaderCertSigned_of crypto (addr := addr) codec st hlcs hpc h2 evt id presigs h5 h7 h8 h10 h11 hps
  have hr : ctx.retire () = false := by
    cases hc : ctx.retire ()
    · rfl
    · exact absurd ⟨⟨hc, trivial⟩, rfl⟩ hret
  show _ = _
  simp only [pendingCertificatesBetween, Finset.mem_filter] at h5
  obtain ⟨hin, hes, hed, hdec, hcm⟩ := h5
  obtain ⟨h12, hmsgeq, -⟩ := hpc evt ⟨hin, by rw [hes]; exact h10,
    by rw [hes]; exact h11, by rw [hed]; exact h7, by rw [hed]; exact h8,
    hdec⟩ hcm
  rw [hes] at hmsgeq h12
  have hsrcinv := h2 src ⟨h10, h11⟩
  have hidinv := h2 id ⟨h7, h8⟩
  have hcinv := hsrcinv.2.2.2.2.2.2.2.2.2.1 h12
  set c := st.nodes[src]!.get!.cert.get! with hc
  have hok : EnumeratedNetwork.TransitionOk st
      (EnumeratedNetwork.Transition.local_ id ctx
      (.message evt.created src evt.msg presigs) :
        EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :=
            ⟨h7, h8, trivial⟩
  have hst := stepsNextStateLocal crypto (addr := addr)
    ((RelayedVoteImplementation.program).handle codec) st id ctx _ hok
  simp only [RelayedVoteImplementation.program,
      RelayedVoteImplementation.handle] at hst
  set node := st.nodes[id]!.get! with hnode
  rw [stepsAtNodes crypto (addr := addr) st node _ _ _ _ (nodeInvar_dir hidinv)
    hidinv.2.1] at hst
  have hnc : node.cert = none := by simpa using h14
  have hlv : RelayedVoteImplementation.isLeader node = true →
      node.vproof.isSome = true := fun h =>
    hlvp ((stepsIsLeaderIff crypto (addr := addr) codec st id node hidinv).1 h)
  have hver : RelayedVoteImplementation.verifyCertificate codec
      (EnumeratedNetwork.nodeVerify crypto
        (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed)
      node.params.size { votedata := c.1.votedata, voters := c.1.voters } () =
        some c.2 := by
    have hl : (EnumeratedNetwork.honestNodes st.nodes).length =
        st.nodes.length := by simp [EnumeratedNetwork.honestNodes]
    rw [hidinv.2.1, ← hl, verifyCertificate_nodeVerify, hl]; exact hcinv
  have hacc : ∀ p : Option ViewProof,
      codec.dec evt.msg = some (.certificate c.1.votedata c.1.voters p) →
      (node.vproof.isNone = true → p.isSome = true ∧
        (ctx.unseal_ p.get! ()).isSome = true) →
      ((EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st
        (.local_ id ctx (.message evt.created src evt.msg
          presigs))).nodes[id]!.get!).cert.isSome = true := by
    intro p hdp hok0
    simp only [RelayedVoteImplementation.program]
    rw [hst, stepsSetGet _ _ _ h7]
    rw [stepsHandleCertificateAccept codec node _ evt.msg _ c.1.votedata
      c.1.voters p c.2 rfl hr hdp hnc hok0 hver _ hlv]
    · rfl
    · exact hpls'
  rcases hadopt with hvp | ⟨-, hm, hu⟩
  · have hnn : node.vproof.isNone = true → False := by
      intro h; rw [Option.isNone_iff_eq_none] at h
      rw [h] at hvp; simp at hvp
    rcases hmsgeq with ⟨-, hm⟩ | ⟨-, hm⟩
    · exact hacc _ (by rw [hm]; exact stepsInv codec h1 _)
        (fun h => (hnn h).elim)
    · exact hacc _ (by rw [hm]; exact stepsInv codec h1 _)
        (fun h => (hnn h).elim)
  · exact hacc (some st.nodes[src]!.get!.vproof.get!.1)
      (by rw [hm]; exact stepsInv codec h1 _)
      (fun _ => ⟨rfl, by simpa using hu⟩)

theorem receive_pending_certificate_adopt {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (evt : EnumeratedNetwork.MessageEvent) (id : NodeID) (src : NodeID)
    (h1 : Codec.Invertible codec)
    (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = id | .global _ => False)))
    (h2 : NodesInvar crypto addr codec st)
    (hpc : PendingCertificatesInvar codec st)
    (h5 : evt ∈ pendingCertificatesBetween codec st.sched.pendingm id src)
    (h6 :
      let st' := EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr
      evt ∉ pendingCertificatesBetween codec st'.sched.pendingm id src)
    (h7 : id < st.nodes.length)
    (h8 : st.nodes[id]!.isSome = true)
    (h10 : src < st.nodes.length)
    (h11 : st.nodes[src]!.isSome = true)
    (h14 : st.nodes[id]!.get!.cert.isSome = false)
    (hadopt : st.nodes[id]!.get!.vproof.isSome = true ∨
      (match tr with
        | .local_ _ ctx _ => st.nodes[src]!.get!.vproof.isSome = true ∧
          evt.msg = codec.enc (.certificate
            st.nodes[src]!.get!.cert.get!.1.votedata
            st.nodes[src]!.get!.cert.get!.1.voters
            (some st.nodes[src]!.get!.vproof.get!.1)) ∧
          (ctx.unseal_ st.nodes[src]!.get!.vproof.get!.1 ()).isSome = true
        | .global _ => False))
    (hpls : id = interpretLeader st.nodes ∨
      (src = interpretLeader st.nodes ∧ SchedSigsSigned st.sched))
    (hlvp : id = interpretLeader st.nodes →
      st.nodes[id]!.get!.vproof.isSome = true) :
    match tr with
    | .local_ dest _ (.message _ lsrc _ _) =>
      id = dest ∧
      src = lsrc ∧
      (let st' := EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr
      st'.nodes[dest]!.get!.cert.isSome = true)
    | _ => False := by
  have h5' := h5
  simp only [pendingCertificatesBetween, Finset.mem_filter] at h5' h6
  obtain ⟨hin, hes, hed, hdec, hcm⟩ := h5'
  have hout : evt ∉ (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st
        tr).sched.pendingm :=
    fun h => h6 ⟨h, hes, hed, hdec, hcm⟩
  have hrem := stepsPendingRemoved crypto (addr := addr) _ st tr evt hin hout
  have halt := receive_pending_certificate_adopt_alternate crypto (addr := addr) codec
    cparams st tr evt id src h1 hret h2 hpc h5
  cases tr with
  | global g => exact hrem.elim
  | local_ dest ctx l =>
    cases l with
    | message created lsrc msg presigs =>
      rw [hrem] at hes hed
      simp only at hes hed
      exact ⟨hed.symm, hes.symm, halt ⟨hed.symm, hes.symm, by rw [hrem],
        by rw [hrem], by rw [hrem]⟩ h7 h8 h10 h11 h14 hadopt hpls hlvp⟩
    | _ => exact hrem.elim

theorem stepsDecomposePartition (src : Nat) (hpart : Partition.T)
    (vpart : Partition.T) (h : hpart.length = vpart.length) :
    let hvpart := Partition.and_ hpart vpart
    let _nhvpart := Partition.compl_ hvpart hpart
    src < (Partition.compl_ hvpart hpart).length ∧
    (Partition.compl_ hvpart hpart)[src]! = true
    →
    hpart[src]! = true := by
  intro hvpart nhvpart ⟨h1, h2⟩
  have hs : Partition.sub_ hvpart hpart = true :=
      (Partition.and_sub hpart vpart h).1
  have hsub := (Partition.compl_spec hvpart hpart).2 hs
  have hl := (Partition.compl_spec hvpart hpart).1 hs
  rw [Partition.sub_iff] at hsub
  rw [getElem!_pos _ src h1] at h2
  rw [getElem!_pos _ src (hl ▸ h1)]
  exact hsub.2 src h1 _ h2

theorem stepsWitnessPartition (hpart : Partition.T) (vpart : Partition.T)
    (h : hpart.length = vpart.length) :
    let hvpart := Partition.and_ hpart vpart
    let hsize := Partition.count hpart
    let hvsize := Partition.count hvpart
    let _left := if hvsize ≤ hsize then hsize - hvsize else 0
    let nhvpart := Partition.compl_ hvpart hpart
    let src := SeqUtil.find nhvpart

    Partition.count hvpart < Partition.count hpart
    →
    src < nhvpart.length ∧ nhvpart[src]! = true := by
  intro hvpart hsize hvsize left nhvpart src hlt
  have hs : Partition.sub_ hvpart hpart = true :=
      (Partition.and_sub hpart vpart h).1
  have hn := (Partition.negate hvpart hpart hs).2
  have hpos : Partition.count (Partition.compl_ hvpart hpart) > 0 := by omega
  obtain ⟨hl, hv⟩ := NetworkSimplification.find_true nhvpart hpos
  exact ⟨hl, by simp only [src]; rw [getElem!_pos nhvpart _ hl]; exact hv⟩

theorem stepsFirstPendingVoteMem
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option SNode))
    (dest src : NodeID) (e : EnumeratedNetwork.MessageEvent)
    (h : firstPendingVoteBetween codec pendingm nodes dest src = some e) :
    e ∈ pendingVotesBetween codec pendingm dest src := by
  simp only [firstPendingVoteBetween] at h
  split_ifs at h <;> (cases h; assumption)

theorem stepsFirstPendingCertificateMem
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option SNode))
    (dest src : NodeID) (e : EnumeratedNetwork.MessageEvent)
    (h : firstPendingCertificateBetween codec pendingm nodes dest
        src = some e) :
    e ∈ pendingCertificatesBetween codec pendingm dest src := by
  simp only [firstPendingCertificateBetween] at h
  split_ifs at h <;> (cases h; assumption)

theorem stepsFirstPendingRetryMem
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option SNode))
    (dest src : NodeID) (e : EnumeratedNetwork.MessageEvent)
    (h : firstPendingRetryBetween codec pendingm nodes dest src = some e) :
    e ∈ pendingRetriesBetween codec pendingm dest src := by
  simp only [firstPendingRetryBetween] at h
  split_ifs at h
  cases h; assumption

theorem stepsInterpLen (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (params : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) :
    (ProofBuilder.interpretNodes interpretNode codec params st).length =
      st.nodes.length := by
  simp [ProofBuilder.interpretNodes]

theorem stepsInterpAt (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (params : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (i : Nat) (h : i < st.nodes.length) :
    (ProofBuilder.interpretNodes interpretNode codec params st)[i]! =
      st.nodes[i]!.map (interpretNodeHelper codec st i) := by
  rw [getElem!_pos _ i (by rw [stepsInterpLen]; exact h),
      getElem!_pos st.nodes i h]
  simp only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen]
  cases st.nodes[i] <;> rfl

theorem stepsCertNoneOfRecv
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (params : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (i : Nat) (h : i < st.nodes.length)
    (hs : st.nodes[i]!.isSome = true)
    (hrecv : (ProofBuilder.interpretNodes interpretNode codec params
      st)[i]!.get!.recv.isNone = true) :
    st.nodes[i]!.get!.cert.isSome = false := by
  rw [stepsInterpAt _ _ _ _ h] at hrecv
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hs
  rw [hn] at hrecv ⊢
  simp only [Option.map_some, Option.get!_some, interpretNodeHelper] at hrecv
  simp only [Option.get!_some]
  by_contra hc
  simp only [Bool.not_eq_false] at hc
  simp [hc] at hrecv

theorem stepsFirstPendingRetryEq
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent)
    (nodes : List (Option SNode)) (dest src : NodeID)
    (h4 : (pendingRetriesBetween codec pendingm dest src).card > 0)
    (h5 : ∀ e ∈ pendingRetriesBetween codec pendingm dest src,
      e.msg = codec.enc (.retry src) ∧ e.sigs = []) :
    ∃ e, firstPendingRetryBetween codec pendingm nodes dest src = some e ∧
      e ∈ pendingRetriesBetween codec pendingm dest src ∧ e.created = Set_.min_
          (messageEventCreatedSet
            (pendingRetriesBetween codec pendingm dest src)) := by
  set pending := pendingRetriesBetween codec pendingm dest src with hpending
  have hcs : (messageEventCreatedSet pending).card > 0 := by
    simp only [messageEventCreatedSet]
    rw [gt_iff_lt, Finset.card_pos] at h4 ⊢
    exact h4.image _
  obtain ⟨hmin, -⟩ := stepsMinMem _ hcs
  simp only [messageEventCreatedSet, Finset.mem_image] at hmin
  obtain ⟨e, he, hec⟩ := hmin
  have he' := he
  simp only [hpending, pendingRetriesBetween, Finset.mem_filter] at he'
  obtain ⟨-, hes, hed, -, -⟩ := he'
  obtain ⟨hmsg, hsig⟩ := h5 e he
  have heq : e = ⟨Set_.min_ (messageEventCreatedSet pending), dest, src,
      e.msg, e.sigs⟩ := by
    cases e; simp only at hec hes hed ⊢; rw [hec, hes, hed]; rfl
  simp only [firstPendingRetryBetween]
  rw [← hpending]
  simp only [h4, ↓reduceIte]
  split_ifs with hA
  · exact ⟨_, rfl, hA, rfl⟩
  · exfalso
    exact hA (by rw [heq, hmsg, hsig] at he; exact he)

theorem sendOf_held (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (id : Nat)
    (hsig : SignedEnvelopesInvar codec st)
    (hid : id < st.nodes.length) (hs : st.nodes[id]!.isSome = true) :
    sendOf codec st id st.nodes[id]!.get! = st.nodes[id]!.get!.send := by
  unfold sendOf
  split
  · rfl
  next hn =>
    cases hch : chooseVote codec (signedBy st id) id with
    | none =>
       simp only [Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at hn; rw [hn]
    | some v =>
      exfalso
      have hm := (mem_signedBy st id _).1 ((chooseVote_spec codec _ id).2 v hch)
      have := ((hsig _ ⟨hm.1, hid, hs⟩).1 ⟨v, rfl⟩).1
      exact hn this

theorem stepsMissingVoter {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (id : NodeID)
    (h2 : Invar crypto addr codec cparams st)
    (hsigned : SignedEnvelopesInvar codec st)
    (hidl : id = interpretLeader st.nodes)
    (hid : id < st.nodes.length) (hids : st.nodes[id]!.isSome = true)
    (hcert : st.nodes[id]!.get!.cert.isSome = false)
    (hsend : (AbstractRelayedVote.computeSend
      (ProofBuilder.interpretNodes interpretNode codec cparams st)).isSome =
        true) (huna : AbstractRelayedVote.UnanimousSend
      (ProofBuilder.interpretNodes interpretNode codec cparams st)
      (AbstractRelayedVote.computeSend
        (ProofBuilder.interpretNodes interpretNode codec cparams st))) :
    ∃ src, src < st.nodes.length ∧ st.nodes[src]!.isSome = true ∧
      st.nodes[src]!.get!.send.isSome = true ∧
        src ∉ st.nodes[id]!.get!.votes := by
  obtain ⟨hnodes, -, -, hsuper, -⟩ := h2
  have hrecv : ¬ ((ProofBuilder.interpretNodes interpretNode codec cparams
      st)[id]!.get!.recv.isSome = true) := by
    rw [stepsInterpAt _ _ _ _ hid]
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hids
    rw [hn] at hcert ⊢
    simp only [Option.get!_some] at hcert
    simp [interpretNodeHelper, hcert]
  have hur := unanimous_received crypto (addr := addr) codec cparams st id
    (codec.enc (.rawVote (AbstractRelayedVote.computeSend
      (ProofBuilder.interpretNodes interpretNode codec cparams st)).get!))
        ⟨hid, hids⟩
    (hnodes id ⟨hid, hids⟩) hsuper
  simp only [ProofBuilder.interpretStateExtra] at hur
  obtain ⟨-, -, hleft⟩ := hur
  have hleft' := mt hleft hrecv
  generalize hS : AbstractRelayedVote.computeSend
    (ProofBuilder.interpretNodes interpretNode codec cparams st) =
      send0 at hsend huna hleft'
  generalize hV :
      (if h : codec.enc (.rawVote send0.get!) ∈ st.nodes[id]!.get!.voters then
    st.nodes[id]!.get!.voters.get (codec.enc (.rawVote send0.get!)) h else []) =
        voters at hleft'
  have hlt :
      Partition.count (Partition.and_ (AbstractRelayedVote.seqHonest st.nodes)
      (voterPartition st.nodes.length voters)) <
      Partition.count (AbstractRelayedVote.seqHonest st.nodes) := by
    split at hleft' <;> omega
  have hlen : (AbstractRelayedVote.seqHonest st.nodes).length =
      (voterPartition st.nodes.length voters).length := by
    simp [AbstractRelayedVote.seqHonest, EnumeratedNetwork.honestNodes,
        voterPartition]
  obtain ⟨hsl, hsv⟩ := stepsWitnessPartition _ _ hlen hlt
  set src := SeqUtil.find
    (Partition.compl_ (Partition.and_ (AbstractRelayedVote.seqHonest
    st.nodes) (voterPartition st.nodes.length voters))
      (AbstractRelayedVote.seqHonest st.nodes))
  have hsrc : src < st.nodes.length := by
    have := (Partition.compl_spec _ _).1 (Partition.and_sub _ _ hlen).1
    rw [this]
        at hsl; simpa
            [AbstractRelayedVote.seqHonest, EnumeratedNetwork.honestNodes]
            using hsl
  have hhs := stepsDecomposePartition src _ _ hlen ⟨hsl, hsv⟩
  rw [stepsSeqHonestAt _ _ hsrc] at hhs
  obtain ⟨-, hat⟩ := stepsNhvpartAt _ _ hlen src
      (by simpa [AbstractRelayedVote.seqHonest, EnumeratedNetwork.honestNodes])
  rw [hat, stepsSeqHonestAt _ _ hsrc, stepsVoterPartitionAt _ _ _ hsrc, hhs]
      at hsv
  simp only [Bool.true_and, Bool.and_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hsv
  have hsrcsend : st.nodes[src]!.get!.send = send0 := by
    have := (AbstractRelayedVote.unanimousSend_iff _ _).1 huna src
        ⟨by rw [stepsInterpLen]; exact hsrc, by
      rw [stepsInterpAt _ _ _ _ hsrc]; simpa using hhs⟩
    rw [stepsInterpAt _ _ _ _ hsrc] at this
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hhs
    have hso := sendOf_held codec st src hsigned hsrc hhs
    rw [hn] at this hso ⊢
    simp only [Option.get!_some] at hso
    simpa [interpretNodeHelper, hso] using this
  refine ⟨src, hsrc, hhs, by rw [hsrcsend]; exact hsend, ?_⟩
  intro hvote
  have hidinv := hnodes id ⟨hid, hids⟩
  obtain ⟨hvm, hvids⟩ := hidinv.2.2.2.2.2.2.1 src hvote
  set data' := (st.nodes[id]!.get!.votes.get! src).1 with hdata'
  have hvinv := (hidinv.2.2.2.2.2.2.2.1 data' hvm).2.2
  have hvids' := hvids
  simp only [RelayedVoteImplementation.voterIDs, Dafny.Set.mem_ofFn] at hvids'
  obtain ⟨i, hi, hie⟩ := hvids'
  have hver := (hvinv i hi).1
  rw [hie] at hver
  simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hver
  have henv := hver.2 ⟨by simpa [EnumeratedNetwork.honestNodes] using hsrc, by
    rw [getElem!_pos _ src (by simpa
        [EnumeratedNetwork.honestNodes] using hsrc)]
    simpa [EnumeratedNetwork.honestNodes,
        getElem!_pos st.nodes src hsrc] using hhs⟩
  have hraw : IsRawEnv codec ⟨src, data'⟩ := by
    by_contra hraw
    obtain ⟨hL, hC, -⟩ := (hsigned ⟨src, data'⟩ ⟨henv, hsrc, hhs⟩).2 hraw
    have hs := (stepsIsLeaderIff crypto (addr := addr) codec st src _
      (hnodes src ⟨hsrc, hhs⟩)).1 hL
    rw [hs, ← hidl] at hC
    rw [hC] at hcert; exact Bool.noConfusion hcert
  have hd' := ((hsigned ⟨src, data'⟩ ⟨henv, hsrc, hhs⟩).1 hraw).2
  simp only at hd'
  rw [hsrcsend] at hd'
  have hdm : codec.enc (.rawVote send0.get!) ∈ st.nodes[id]!.get!.voters := by
    rw [← hd']; exact hvm
  simp only [hdm, ↓reduceDIte] at hV
  rw [Dafny.Map.get_eq_get!, ← hd'] at hV
  rw [← hV] at hsv
  exact hsv hvids

theorem stepsHonestDeadlinePositive {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (id src : NodeID)
    (h2 : Invar crypto addr codec cparams st) (hpv : PendingVotesInvar codec st)
    (hlive : AllHonestNodesTransmissionLive codec st.nodes st.sched.pendingm)
    (hspi : SendProofInvar st.nodes)
    (hid : id < st.nodes.length) (hids : st.nodes[id]!.isSome = true)
    (hsrc : src < st.nodes.length) (hsrcs : st.nodes[src]!.isSome = true)
    (hsend : st.nodes[src]!.get!.send.isSome = true)
    (hnv : src ∉ st.nodes[id]!.get!.votes)
    (hnc : st.nodes[id]!.get!.cert.isSome = false)
    (hlead : id = interpretLeader st.nodes)
    (hpc : PendingCertificatesInvar codec st) :
    honestDeadlineBetween codec st.sched.delay st.sched.pendingm st.nodes
      id src ≠ 0 := by
  have hpmi : PendingMessagesInvar codec st := h2.2.2.1
  have hvp := hspi src ⟨hsrc, hsrcs⟩ hsend
  have hl := hlive.1 src
  rw [← hlead] at hl
  have hl := hl ⟨hsrc, hsrcs, hid, hids, hsend, hvp⟩
  simp only [honestDeadlineBetween, hnv, hnc, Bool.false_eq_true, or_self,
    and_false, ↓reduceIte]
  split_ifs with hA hC hB
  · simp
  · simp
  · simp
  · exfalso
    rcases hl with hl | hl | hl | hl | hl
    · obtain ⟨e, he, -⟩ :=
        stepsFirstPendingVoteEq codec _ st.nodes id src hsrc hsrcs hsend hl
        (by
          intro e he
          simp only [pendingVotesBetween, Finset.mem_filter] at he
          obtain ⟨hmem, hes, hed, hdec, hev⟩ := he
          obtain ⟨-, hm, hs⟩ := hpv e ⟨hmem, by rw [hes]; exact hsrc, by rw
                                                                          [hes];
                                                                          exact
                                                                          hsrcs,
            by rw [hed]; exact hid, by rw [hed]; exact hids, hdec⟩ hev
          rw [hes] at hm hs
          exact ⟨hs, hm⟩)
      rw [he] at hA; exact hA rfl
    · obtain ⟨e, he, -⟩ := stepsFirstPendingRetryEq codec _ st.nodes src id hl
        (by
          intro e he
          simp only [pendingRetriesBetween, Finset.mem_filter] at he
          obtain ⟨hmem, hes, -, -, hev⟩ := he
          obtain ⟨-, -, -, hpm⟩ := hpmi e hmem
          rw [hes] at hpm
          obtain ⟨-, -, hpr⟩ := hpm ⟨hid, hids⟩
          exact hpr hev)
      rw [he] at hB; exact hB rfl
    ·
      obtain ⟨e0, he0⟩ := Finset.card_pos.1 hl
      have he0' := he0
      simp only [pendingCertificatesBetween, Finset.mem_filter] at he0'
      obtain ⟨hmem0, hes0, hed0, hdec0, hev0⟩ := he0'
      obtain ⟨hsc, -, -⟩ := hpc e0 ⟨hmem0, by rw [hes0]; exact hsrc,
        by rw [hes0]; exact hsrcs, by rw [hed0]; exact hid,
        by rw [hed0]; exact hids, hdec0⟩ hev0
      rw [hes0] at hsc
      obtain ⟨e, he, -⟩ := stepsFirstPendingCertificateEq codec _ st.nodes id
        src hsrc hsrcs hsc hl (by
          intro e he
          simp only [pendingCertificatesBetween, Finset.mem_filter] at he
          obtain ⟨hmem, hes, hed, hdec, hev⟩ := he
          obtain ⟨-, hm, hs⟩ := hpc e ⟨hmem, by rw [hes]; exact hsrc,
            by rw [hes]; exact hsrcs, by rw [hed]; exact hid,
            by rw [hed]; exact hids, hdec⟩ hev
          rw [hes] at hm
          exact ⟨hs, hm.imp_left And.right⟩)
      rw [he] at hC; exact hC rfl
    · exact hnv hl
    · rw [hnc] at hl; exact Bool.false_ne_true hl

theorem honest_deadline_nonzero {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (src : NodeID) (dest : NodeID)
    (h1 : AllHonestNodesTransmissionLive codec st.nodes st.sched.pendingm)
    (h2 : Invar crypto addr codec cparams st) (h3 : src < st.nodes.length)
    (h4 : dest < st.nodes.length) :
    let htime := honestDeadlineBetween codec st.sched.delay st.sched.pendingm
      st.nodes dest src
    htime ≠ 0
    →
    st.sched.time ≤ htime ∧
    htime ≤ st.sched.time + st.sched.delay + st.sched.delay + 2 := by
  intro htime hne
  have hpmi : PendingMessagesInvar codec st := h2.2.2.1
  simp only [htime, honestDeadlineBetween] at hne ⊢
  split_ifs at hne ⊢ with hA hB hD hC
  · exact absurd rfl hne
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hB
    have hm := stepsFirstPendingVoteMem codec _ _ _ _ e he
    simp only [pendingVotesBetween, Finset.mem_filter] at hm
    obtain ⟨-, hc, hb, -⟩ := hpmi e hm.1
    have := hb (by rw [hm.2.2.1]; exact h4)
    rw [he, Option.get!_some]
    unfold Time at *
    omega
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hD
    have hm := stepsFirstPendingCertificateMem codec _ _ _ _ e he
    simp only [pendingCertificatesBetween, Finset.mem_filter] at hm
    obtain ⟨-, hc, hb, -⟩ := hpmi e hm.1
    have := hb (by rw [hm.2.2.1]; exact h4)
    rw [he, Option.get!_some]
    unfold Time at *
    omega
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hC
    have hm := stepsFirstPendingRetryMem codec _ _ _ _ e he
    simp only [pendingRetriesBetween, Finset.mem_filter] at hm
    obtain ⟨-, hc, hb, -⟩ := hpmi e hm.1
    have := hb (by rw [hm.2.2.1]; exact h3)
    rw [he, Option.get!_some]
    unfold Time at *
    omega
  · exact absurd rfl hne

theorem unanimousSend_at (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (id : NodeID) (h1 : id < st.nodes.length) (h2 : st.nodes[id]!.isSome = true)
    (h3 : SignedEnvelopesInvar codec st) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    AbstractRelayedVote.UnanimousSend ast.nodes
      (AbstractRelayedVote.computeSend ast.nodes)
    →
    st.nodes[id]!.get!.send = AbstractRelayedVote.computeSend ast.nodes := by
  intro ast hu
  have hso := sendOf_held codec st id h3 h1 h2
  have := (AbstractRelayedVote.unanimousSend_iff _ _).1 hu id ⟨by simp
                                                                     only [ast,
                                                                     ProofBuilder.interpretStateExtra]; rw [stepsInterpLen]; exact h1,
    by simp only [ast, ProofBuilder.interpretStateExtra]; rw
                    [stepsInterpAt _ _ _ _ h1]; simpa using h2⟩
  simp only [ast, ProofBuilder.interpretStateExtra] at this ⊢
  rw [stepsInterpAt _ _ _ _ h1] at this
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h2
  rw [hn] at this hso ⊢
  simp only [Option.get!_some] at hso
  simpa [interpretNodeHelper, hso] using this

theorem stepsMaxLe (S : Finset Nat) (b : Nat) (h : ∀ x ∈ S, x ≤ b) :
    Set_.max_ S ≤ b := by
  have hM := Set_.max_spec S
  split_ifs at hM with hc
  · rw [hM]; exact Nat.zero_le _
  · exact h _ hM.1

theorem stepsLeMax (S : Finset Nat) (x : Nat) (hx : x ∈ S) :
    x ≤ Set_.max_ S := by
  have hM := Set_.max_spec S
  have hc : S.card ≠ 0 := Finset.card_ne_zero.2 ⟨x, hx⟩
  simp only [hc, ↓reduceIte, Set_.boundedMore, decide_eq_true_eq] at hM
  exact hM.2 x hx

theorem stepsVoteDeadlineLe {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State)
    (hlive : AllHonestNodesTransmissionLive codec st.nodes st.sched.pendingm)
    (h2 : Invar crypto addr codec cparams st) (hlh : LeaderHonestNodes st.nodes) :
    Set_.max_ (voteDeadlineSet codec st.sched.delay st.sched.pendingm
      st.nodes) ≤ st.sched.time + st.sched.delay + st.sched.delay + 2 := by
  apply stepsMaxLe
  intro x hx
  simp only [voteDeadlineSet, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range] at hx
  obtain ⟨src, ⟨hs, -⟩, rfl⟩ := hx
  by_cases h0 : honestDeadlineBetween codec st.sched.delay st.sched.pendingm
      st.nodes (interpretLeader st.nodes) src = 0
  · rw [h0]; exact Nat.zero_le _
  · exact (honest_deadline_nonzero crypto (addr := addr) codec cparams st src _ hlive h2 hs
      hlh.1 h0).2

theorem stepsRelayDeadlineLe {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State)
    (hlive : AllHonestNodesTransmissionLive codec st.nodes st.sched.pendingm)
    (h2 : Invar crypto addr codec cparams st) (hlh : LeaderHonestNodes st.nodes)
    (dest : NodeID) :
    honestRelayDeadline codec st.sched.delay st.sched.pendingm st.nodes dest ≤
      st.sched.time + 3 * st.sched.delay + 3 := by
  have hpmi : PendingMessagesInvar codec st := h2.2.2.1
  have hv := stepsVoteDeadlineLe crypto (addr := addr) codec cparams st hlive h2 hlh
  simp only [honestRelayDeadline]
  split_ifs with hA hB hC hD
  · exact Nat.zero_le _
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hB
    have hm := stepsFirstPendingCertificateMem codec _ _ _ _ e he
    simp only [pendingCertificatesBetween, Finset.mem_filter] at hm
    obtain ⟨-, hc, -, -⟩ := hpmi e hm.1
    rw [he, Option.get!_some]
    unfold Time at *
    omega
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hD
    have hm := stepsFirstPendingRetryMem codec _ _ _ _ e he
    simp only [pendingRetriesBetween, Finset.mem_filter] at hm
    obtain ⟨-, hc, -, -⟩ := hpmi e hm.1
    rw [he, Option.get!_some]
    unfold Time at *
    omega
  · exact Nat.zero_le _
  · unfold Time at *
    omega

theorem stepsRelayDeadlineGe {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State)
    (h2 : Invar crypto addr codec cparams st) (hspi : SendProofInvar st.nodes)
    (hst : StableOk codec st) (hlh : LeaderHonestNodes st.nodes)
    (hsend : (AbstractRelayedVote.computeSend
      (ProofBuilder.interpretNodes interpretNode codec cparams st)).isSome =
        true) (huna : AbstractRelayedVote.UnanimousSend
      (ProofBuilder.interpretNodes interpretNode codec cparams st)
      (AbstractRelayedVote.computeSend
        (ProofBuilder.interpretNodes interpretNode codec cparams st)) ∨
      LeaderHoldsNodes st.nodes)
    (dest : NodeID) (hd : dest < st.nodes.length)
    (hds : st.nodes[dest]!.isSome = true)
    (hdc : st.nodes[dest]!.get!.cert.isSome = false) : st.sched.time ≤
      honestRelayDeadline codec st.sched.delay st.sched.pendingm st.nodes
        dest := by
  obtain ⟨hlive, hsig, hpv, hpc⟩ := hst
  have hpmi : PendingMessagesInvar codec st := h2.2.2.1
  set leader := interpretLeader st.nodes with hleader
  obtain ⟨hll, hls⟩ := hlh
  simp only [honestRelayDeadline, ← hleader]
  split_ifs with hA hB hC hD
  · exact absurd hA.2.2 (by rw [hdc]; decide)
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hB
    have hm := stepsFirstPendingCertificateMem codec _ _ _ _ e he
    simp only [pendingCertificatesBetween, Finset.mem_filter] at hm
    obtain ⟨-, -, hb, -⟩ := hpmi e hm.1
    have := hb (by rw [hm.2.2.1]; exact hd)
    rw [he, Option.get!_some]
    unfold Time at *
    omega
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hD
    have hm := stepsFirstPendingRetryMem codec _ _ _ _ e he
    simp only [pendingRetriesBetween, Finset.mem_filter] at hm
    obtain ⟨-, -, hb, -⟩ := hpmi e hm.1
    have := hb (by rw [hm.2.2.1]; exact hll)
    rw [he, Option.get!_some]
    unfold Time at *
    omega
  ·
    exfalso
    have hlc : st.nodes[leader]!.get!.cert.isSome = true := hC.2.2
    rcases hlive.2 dest ⟨hll, hls, hd, hds, hlc⟩ with hl | hl | hl
    · obtain ⟨e, he, -⟩ := stepsFirstPendingCertificateEq codec _ st.nodes dest
        leader hll hls hlc hl (by
          intro e he
          simp only [pendingCertificatesBetween, Finset.mem_filter] at he
          obtain ⟨hmem, hes, hed, hdec, hev⟩ := he
          obtain ⟨-, hm, hs⟩ := hpc e ⟨hmem, by rw [hes]; exact hll,
            by rw [hes]; exact hls, by rw [hed]; exact hd,
            by rw [hed]; exact hds, hdec⟩ hev
          rw [hes] at hm
          exact ⟨hs, hm.imp_left And.right⟩)
      rw [he] at hB; exact hB rfl
    · obtain ⟨e, he, -⟩ := stepsFirstPendingRetryEq codec _ st.nodes leader
        dest hl (by
          intro e he
          simp only [pendingRetriesBetween, Finset.mem_filter] at he
          obtain ⟨hmem, hes, -, -, hev⟩ := he
          obtain ⟨-, -, -, hpm⟩ := hpmi e hmem
          rw [hes] at hpm
          obtain ⟨-, -, hpr⟩ := hpm ⟨hd, hds⟩
          exact hpr hev)
      rw [he] at hD; exact hD rfl
    · rw [hdc] at hl; exact Bool.false_ne_true hl
  ·
    have hlc : st.nodes[leader]!.get!.cert.isSome = false := by
      cases h : st.nodes[leader]!.get!.cert.isSome
      · rfl
      · exact absurd ⟨hll, hls, h⟩ hC
    obtain ⟨src, hsrc, hsrcs, hssend, hnv⟩ :=
      stepsMissingVoter crypto (addr := addr) codec cparams st leader h2 hsig rfl hll hls hlc
        hsend (huna.resolve_right (fun h => by
          have h' := h.2.1
          rw [← hleader, hlc] at h'
          exact Bool.false_ne_true h'))
    have hpos := stepsHonestDeadlinePositive crypto (addr := addr) codec cparams st leader
      src h2 hpv hlive hspi hll hls hsrc hsrcs hssend hnv hlc hleader hpc
    have hge := (honest_deadline_nonzero crypto (addr := addr) codec cparams st src leader
      hlive h2 hsrc hll hpos).1
    have hmem : honestDeadlineBetween codec st.sched.delay st.sched.pendingm
        st.nodes leader src ∈
        voteDeadlineSet codec st.sched.delay st.sched.pendingm st.nodes := by
      simp only [voteDeadlineSet, Finset.mem_image, Finset.mem_filter,
        Finset.mem_range]
      exact ⟨src, ⟨hsrc, hsrcs⟩, by rw [← hleader]⟩
    have := stepsLeMax _ _ hmem
    unfold Time at *
    omega

theorem interpretDeadline_bounded {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : (interpretDeadline codec cparams st).isSome = true) :
    st.sched.time ≤ (interpretDeadline codec cparams st).get! ∧
    (interpretDeadline codec cparams st).get! ≤
      st.sched.time + 3 * st.sched.delay + 3 := by
  simp only [interpretDeadline] at h3 ⊢
  split_ifs at h3 ⊢ with hA hB hC
  all_goals try (simp at h3; done)
  obtain ⟨hst, hlh, hsend, huna⟩ := hC
  simp only [Option.get!_some]
  simp only [AbstractRelayedVote.allDelivered_iff, not_forall] at hB
  obtain ⟨id, ⟨hidl, hids⟩, hrecv⟩ := hB
  rw [stepsInterpLen] at hidl
  rw [stepsInterpAt _ _ _ _ hidl] at hids hrecv
  have hids' : st.nodes[id]!.isSome = true := by simpa using hids
  have hcert : st.nodes[id]!.get!.cert.isSome = false := by
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hids'
    rw [hn] at hrecv ⊢
    simp only [Option.map_some, Option.get!_some, interpretNodeHelper] at hrecv
    simp only [Option.get!_some]
    by_contra hc
    simp only [Bool.not_eq_false] at hc
    simp [hc] at hrecv
  have hmem : honestRelayDeadline codec st.sched.delay st.sched.pendingm
      st.nodes id ∈
      honestDeadlineSet codec st.sched.delay st.sched.pendingm st.nodes := by
    simp only [honestDeadlineSet, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range]
    exact ⟨id, ⟨hidl, hids'⟩, rfl⟩
  refine ⟨le_trans (stepsRelayDeadlineGe crypto (addr := addr) codec cparams st h2 hA.1 hst
      hlh hsend huna id hidl hids' hcert) (stepsLeMax _ _ hmem), ?_⟩
  apply stepsMaxLe
  intro x hx
  simp only [honestDeadlineSet, Finset.mem_image] at hx
  obtain ⟨d, -, rfl⟩ := hx
  exact stepsRelayDeadlineLe crypto (addr := addr) codec cparams st hst.1 h2 hlh d

theorem invInitNodeAt (cparams : List (Option RelayedVoteAPI.Parameters))
    (nodes : List (Option (RelayedVoteImplementation.Node LazySignature)))
    (h : nodes = EnumeratedNetwork.initNodes
      (RelayedVoteImplementation.program (Env := Buffer)
      (LazySig := LazySignature)).init cparams) (i : Nat) :
    nodes.length = cparams.length ∧
    nodes[i]!.isSome = cparams[i]!.isSome ∧
    (nodes[i]!.isSome = true → nodes[i]!.get! = RelayedVoteImplementation.init
        cparams[i]!.get!) := by
  subst h
  refine ⟨by simp [EnumeratedNetwork.initNodes], ?_⟩
  by_cases hi : i < cparams.length
  · rw [getElem!_pos _ i (by simpa [EnumeratedNetwork.initNodes] using hi),
        getElem!_pos _ i hi]
    simp only [EnumeratedNetwork.initNodes, Dafny.Seq.getElem_gen]
    cases cparams[i] <;> simp [RelayedVoteImplementation.program]
  · rw [getElem!_neg _ i (by simpa [EnumeratedNetwork.initNodes] using hi),
        getElem!_neg _ i hi]
    exact ⟨rfl, fun h => absurd h (by decide)⟩

def ParamsFull (params : List (Option RelayedVoteAPI.Parameters)) : Prop :=
  ProofBuilder.Params.ParamsOkFull
    RelayedVoteAPI.Parameters.size RelayedVoteAPI.Parameters.id
    (fun p q => p.toPublicParameters = q.toPublicParameters) params

theorem ParamsFull.of_agree {params : List (Option RelayedVoteAPI.Parameters)}
    (h : ProofBuilder.Params.Agree
      (fun p : RelayedVoteAPI.Parameters => p.toPublicParameters) params)
    (hI : RelayedVoteImplementation.implParamsOk params) :
      ParamsFull params := by
  obtain ⟨pub, hpub⟩ := h
  obtain ⟨hid, hq⟩ := hI
  obtain ⟨i0, p0, h0⟩ := hq.exists
  refine ProofBuilder.Params.ParamsOkFull.of_old
      ⟨⟨i0, h0.lt, h0.isSome, ?_⟩, hq⟩
  rw [honestNode_iff_getElem!.1 h0, Option.get!_some]
  intro i p hp
  exact ⟨(hpub i p hp).trans (hpub i0 p0 h0).symm, (hid i p hp).1,
      (hid i p hp).2⟩

theorem reachable_state {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (h1 : Codec.Invertible codec) (h2 : ParamsFull cparams)
    (h3 : ProofBuilder.Params.DirectoryAt RelayedVoteAPI.Parameters.dir
      (crypto.directory addr) cparams)
    (h4 : LeaderNamed cparams) :
    ProofBuilder.ReducedConditionsStateAt codec cparams
      interpretExtra interpretNode
      (Invar crypto addr) RelayedVoteImplementation.program
        AbstractRelayedVote.TickOk
      (ProofBuilder.PublicInit (S := AbstractRelayedVote.sig
          (Codec.Bytes RelayedVoteImplementation.Message →
            AbstractRelayedVote.PrivateCall Private) Private
          RelayedVoteImplementation.Message) cparams
        (AbstractRelayedVote.Init (validator crypto))) st := by
  constructor
  · rintro ⟨hinv, -⟩
    simp only [AbstractRelayedVote.TickOk, AbstractRelayedVote.TickOkHelper,
      ProofBuilder.interpretStateExtra, interpretExtra]
    intro hs
    exact (interpretDeadline_bounded crypto (addr := addr) codec cparams st h1 hinv hs).1
  · rintro ⟨hsched, hnodes⟩
    have hn := invInitNodeAt cparams st.nodes hnodes
    obtain ⟨⟨id0, hid0l, hid0s, hpinit⟩, hsup⟩ :=
        ProofBuilder.Params.ParamsOkFull.old h2
    have hlen : st.nodes.length = cparams.length := (hn 0).1
    have hS : ∀ i : Nat, st.nodes[i]!.isSome = cparams[i]!.isSome :=
        fun i => (hn i).2.1
    have hN := fun i => (hn i).2.2
    have hhon : AbstractRelayedVote.seqHonest st.nodes =
        EnumeratedNetwork.honestNodes cparams := by
      apply List.ext_getElem
      · simp [AbstractRelayedVote.seqHonest, EnumeratedNetwork.honestNodes,
            EnumeratedNetwork.honestNodes, hlen]
      · intro i h h'
        have hi : i < st.nodes.length := by
          simpa [AbstractRelayedVote.seqHonest,
              EnumeratedNetwork.honestNodes] using h
        have := hS i
        rw [getElem!_pos _ i hi, getElem!_pos _ i (by omega)] at this
        simpa [AbstractRelayedVote.seqHonest, EnumeratedNetwork.honestNodes,
            EnumeratedNetwork.honestNodes] using this
    have hsup' : Quorum.supermajority st.nodes.length
        (Partition.count (AbstractRelayedVote.seqHonest st.nodes)) = true := by
      rw [hhon]
      have : (EnumeratedNetwork.honestNodes cparams).length =
          st.nodes.length := by
        simp [EnumeratedNetwork.honestNodes,
            EnumeratedNetwork.honestNodes, hlen]
      rw [← this]; exact hsup
    have hview : interpretParams st.nodes =
        cparams[id0]!.get!.toPublicParameters := by
      have hs0 : st.nodes[id0]!.isSome = true := by rw [hS]; exact hid0s
      set f := SeqUtil.find (AbstractRelayedVote.seqHonest st.nodes) with hf
      have hsl : (AbstractRelayedVote.seqHonest st.nodes).length =
          st.nodes.length := by
        simp [AbstractRelayedVote.seqHonest, EnumeratedNetwork.honestNodes]
      have hfl : f ≤ id0 := by
        apply SeqUtil.find_le_of_getElem! _ _ (by omega)
        rw [getElem!_pos _ id0 (by omega)]
        have := hs0
        rw [getElem!_pos _ id0 (by omega)] at this
        simpa [AbstractRelayedVote.seqHonest,
            EnumeratedNetwork.honestNodes] using this
      have hfs : st.nodes[f]!.isSome = true := by
        have := (SeqUtil.find_spec (AbstractRelayedVote.seqHonest st.nodes)).2
            (by omega)
        rw [getElem!_pos _ f (by omega)]
        simp only [AbstractRelayedVote.seqHonest, EnumeratedNetwork.honestNodes,
            List.getElem_map] at this
        exact this
      simp only [interpretParams, ← hf]
      rw [ite_eq_left ⟨by omega, hfs⟩, hN f hfs]
      have := (hpinit.get f ⟨by omega, by rw [← hS]; exact hfs⟩).1
      simpa [RelayedVoteImplementation.init] using this
    have hinv : Invar crypto addr codec cparams st := by
      refine ⟨?_, ?_, ?_, hsup', init_sigsSigned _ _ hsched,
        fun _ hLs hc => by
          rw [hN _ hLs] at hc
          simp [RelayedVoteImplementation.init] at hc,
        fun _ _ _ _ his _ hc => by
          rw [hN _ his] at hc
          simp [RelayedVoteImplementation.init] at hc⟩
      · intro id ⟨hid, hids⟩
        have hp := hpinit.get id ⟨by omega, by rw [← hS]; exact hids⟩
        rw [hN id hids]
        have hhn : HonestNode cparams id cparams[id]!.get! :=
          honestNode_iff_get!.2 ⟨by omega, by rw [← hS]; exact hids, rfl⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [RelayedVoteImplementation.init]; rw [hview]
          exact hp.1
        · simp only [RelayedVoteImplementation.init]; rw [hp.2.1, hlen]
        · exact hp.2.2
        · intro _; rfl
        · intro _ data hd; exact absurd hd (Dafny.Map.not_mem_empty _)
        · intro hs; simp [RelayedVoteImplementation.init] at hs
        · intro src hsrc; exact absurd hsrc (Dafny.Map.not_mem_empty _)
        · intro data hd; exact absurd hd (Dafny.Map.not_mem_empty _)
        · intro hc; simp [RelayedVoteImplementation.init] at hc
        · intro hc; simp [RelayedVoteImplementation.init] at hc
        · simp only [RelayedVoteImplementation.init]
          exact h3 id _ hhn
        · simp only [RelayedVoteImplementation.init]
          refine ⟨h4 id _ hhn, ?_⟩
          intro src hs
          simp [Dafny.Map.empty] at hs
      · intro env ⟨henv, _⟩
        have := hsched.2.1
        rw [Finset.card_eq_zero] at this
        rw [this] at henv; simp at henv
      · intro evt hevt
        have := hsched.2.2.1
        rw [Finset.card_eq_zero] at this
        rw [this] at hevt; simp at hevt
    refine ⟨hinv, ?_, ?_⟩
    · intro i p hp
      have hp1 := (hpinit.get i ⟨hp.lt, hp.isSome⟩).1
      rw [honestNode_iff_getElem!.1 hp, Option.get!_some] at hp1
      exact hp1.trans hview.symm
    have hsend : ∀ i : Nat, st.nodes[i]!.isSome = true →
        st.nodes[i]!.get!.send = none := by intro i hi; rw [hN i hi]; rfl
    have hspi : SendProofInvar st.nodes := by
      intro i ⟨_, hi⟩ hs; rw [hsend i hi] at hs; simp at hs
    have hiss : ∀ i : Nat,
        (ProofBuilder.interpretNodes interpretNode codec cparams st)[i]!.isSome
        = st.nodes[i]!.isSome := fun i => (interp_nodesAt codec cparams st i).1
    have hsig0 : st.sched.signed = ∅ := Finset.card_eq_zero.1 hsched.2.1
    have hpend0 : st.sched.pendingm = ∅ := Finset.card_eq_zero.1 hsched.2.2.1
    have hch : ∀ i : Nat, chooseVote codec (signedBy st i) i = none := by
      intro i
      simp [chooseVote, signedBy, hsig0]
    have hget : ∀ i : Nat, st.nodes[i]!.isSome = true →
        (ProofBuilder.interpretNodes interpretNode codec cparams st)[i]!.get! =
          { vproof := none, send := none, recv := none, retired := false } := by
      intro i hi
      rw [(interp_nodesAt codec cparams st i).2 hi, hN i hi]
      simp [interpretNodeHelper, sendOf, RetiredOf, hch,
          RelayedVoteImplementation.init]
    simp only [AbstractRelayedVote.Init, AbstractRelayedVote.initNodes_iff,
        ProofBuilder.interpretStateExtra, interpretExtra]
    have hsvi : SignedVotesInvar codec st := by
      intro e1 e2 ⟨h, _⟩; rw [hsig0] at h; simp at h
    refine ⟨?_, ?_, ?_, ?_, ?_, validator_initCheckDecodes crypto⟩
    · intro i ⟨_, hi⟩
      rw [hiss] at hi
      rw [hget i hi]
      simp
    · simp only [decide_eq_true_eq]
      refine ⟨hspi, hsvi, fun i _ hr => ?_⟩
      exact absurd hr.2 (by rw [hch]; simp)
    · simp only [decide_eq_true_eq]
      refine ⟨⟨fun src ⟨_, hs, _, _, hss, _⟩ => ?_,
        fun dest ⟨_, hls, _, _, hlc⟩ => ?_⟩, fun e ⟨h, _⟩ => ?_,
        fun e ⟨h, _⟩ => ?_, fun e ⟨h, _⟩ => ?_⟩
      · rw [hsend src hs] at hss; simp at hss
      · rw [hN _ hls] at hlc; simp [RelayedVoteImplementation.init] at hlc
      · rw [hsig0] at h; simp at h
      · rw [hpend0] at h; simp at h
      · rw [hpend0] at h; simp at h
    · simp only [interpretDeadline]
      split_ifs with hA hB hC
      all_goals first
        | rfl
        | (exfalso
           obtain ⟨_, _, hc, _⟩ := hC
           simp only [AbstractRelayedVote.computeSend_eq] at hc
           split_ifs at hc with hcc
           · rw [hiss] at hcc
             rw [hget _ hcc.2] at hc
             simp at hc
           · simp at hc)
    · simp [hsvi]

noncomputable def stepsInput {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : EnumeratedNetwork.State SNode) (dest : Nat)
        (ctx : RelayedVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    Runtime.Input Buffer RelayedVoteAPI.Context LazySignature :=
  { sys := EnumeratedNetwork.procedures crypto
      (EnumeratedNetwork.honestNodes st.nodes)
      st.sched.signed
      (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
    env := ∅, ctx := ctx,
    evt := EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ dest ctx l :
          EnumeratedNetwork.Transition
          RelayedVoteAPI.Context Nonce) }

theorem stepsNextLocal {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler SNode RelayedVoteAPI.Context Nonce)
    (st : EnumeratedNetwork.State SNode) (dest : Nat)
        (ctx : RelayedVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
        (hok : EnumeratedNetwork.TransitionOk st
      (EnumeratedNetwork.Transition.local_ dest ctx l :
          EnumeratedNetwork.Transition
          RelayedVoteAPI.Context Nonce)) :
    EnumeratedNetwork.nextState crypto addr handle st (.local_ dest ctx l) =
      { st with
        sched := EnumeratedNetwork.schedTransmit crypto addr
          (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l))
          (handle st.nodes[dest]!.get! (stepsInput crypto st dest ctx l)).2
            dest,
        nodes := st.nodes.set dest (some
              (handle st.nodes[dest]!.get! (stepsInput crypto st dest ctx l)).1)
            } :=
  stepsNextStateLocal crypto (addr := addr) handle st dest ctx l hok

theorem stepsNodeAt {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler SNode RelayedVoteAPI.Context Nonce)
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) (i : Nat) :
    (EnumeratedNetwork.nextState crypto addr handle st tr).nodes[i]! = st.nodes[i]! ∨
      ∃ ctx l, tr = .local_ i ctx l ∧ EnumeratedNetwork.TransitionOk st tr ∧
        i < st.nodes.length ∧
        (EnumeratedNetwork.nextState crypto addr handle st tr).nodes[i]! =
          some (handle st.nodes[i]!.get! (stepsInput crypto st i ctx l)).1 := by
  rcases stepsNextStateCases crypto (addr := addr) handle st
      tr with h | h | h | h | ⟨dest, ctx, l, rfl, hok, h⟩
  · left; rw [h]
  · left; rw [h]
  · left; rw [h]
  · left; rw [h]
  · rw [stepsNextLocal crypto (addr := addr) handle st dest ctx l hok]
    by_cases hi : i = dest
    · subst hi
      right
      refine ⟨ctx, l, rfl, hok, hok.1, ?_⟩
      rw [getElem!_pos _ i (by simpa using hok.1)]
      simp
    · left
      simp only
      by_cases hl : i < st.nodes.length
      · rw [getElem!_pos _ i (by simpa using hl), getElem!_pos _ i hl]
        simp [Ne.symm hi]
      · rw [getElem!_neg _ i (by simpa using hl), getElem!_neg _ i hl]

theorem stepsIsSomeAt {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler SNode RelayedVoteAPI.Context Nonce)
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) (i : Nat) :
    (EnumeratedNetwork.nextState crypto addr handle st tr).nodes[i]!.isSome =
      st.nodes[i]!.isSome := by
  rcases stepsNodeAt crypto (addr := addr) handle st tr i with h | ⟨ctx, l, rfl, hok, -, h⟩
  · rw [h]
  · rw [h, hok.2.1]; rfl

theorem stepsSchedDelay {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler SNode RelayedVoteAPI.Context Nonce)
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :
    (EnumeratedNetwork.nextState crypto addr handle st tr).sched.delay =
        st.sched.delay ∧
    (EnumeratedNetwork.nextState crypto addr handle st tr).sched.signed ⊇
        st.sched.signed := by
  have hsh : ∀ (s : EnumeratedNetwork.Schedule)
      (t : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce),
      (EnumeratedNetwork.schedHandle s t).delay = s.delay ∧
        (EnumeratedNetwork.schedHandle s t).signed = s.signed ∧
      (EnumeratedNetwork.schedHandle s t).time = s.time ∧
        (EnumeratedNetwork.schedHandle s t).stable = s.stable := by
    intro s t
    unfold EnumeratedNetwork.schedHandle
    split
    · simp
    · split <;> (try split) <;> simp
    · simp
  rcases stepsNextStateCases crypto (addr := addr) handle st
      tr with h | h | h | h | ⟨dest, ctx, l, rfl, hok, h⟩
  · rw [h]; simp
  · rw [h]; simp [hsh]
  · rw [h]; simp
  · rw [h]; simp
  · rw [h, stepsNextLocal crypto (addr := addr) handle st dest ctx l hok]
    simp only [EnumeratedNetwork.schedTransmit]
    split <;> simp [hsh]

theorem stepsNewPending {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler SNode RelayedVoteAPI.Context Nonce)
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (e : EnumeratedNetwork.MessageEvent)
    (h1 : e ∈ (EnumeratedNetwork.nextState crypto addr handle st tr).sched.pendingm)
    (h2 : e ∉ st.sched.pendingm) : e.created = st.sched.time ∧
    ∃ ctx l, tr = .local_ e.src ctx l ∧ EnumeratedNetwork.TransitionOk st tr ∧
      ∃ tx ∈ (handle st.nodes[e.src]!.get!
            (stepsInput crypto st e.src ctx l)).2,
        ((crypto.directory addr).keyOfAddress? tx.dest).bind crypto.members.rank? =
          some e.dest ∧ tx.msg = e.msg ∧ tx.sigs = e.sigs := by
  have hsp : ∀ (s : EnumeratedNetwork.Schedule)
      (t : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce),
      (EnumeratedNetwork.schedHandle s t).pendingm ⊆ s.pendingm ∧
      (EnumeratedNetwork.schedHandle s t).time = s.time ∧
        (EnumeratedNetwork.schedHandle s t).stable = s.stable := by
    intro s t
    unfold EnumeratedNetwork.schedHandle
    split
    · simp [Finset.sdiff_subset]
    · split <;> (try split) <;> simp
    · simp
  rcases stepsNextStateCases crypto (addr := addr) handle st
      tr with h | h | h | h | ⟨dest, ctx, l, rfl, hok, h⟩
  · rw [h] at h1; exact absurd h1 h2
  · rw [h] at h1; exact absurd ((hsp _ _).1 h1) h2
  · rw [h] at h1; exact absurd h1 h2
  · rw [h] at h1; exact absurd h1 h2
  · rw [h, stepsNextLocal crypto (addr := addr) handle st dest ctx l hok] at h1
    simp only [EnumeratedNetwork.schedTransmit] at h1
    split at h1
    · simp only [Finset.mem_union, EnumeratedNetwork.mem_transmitMessages] at h1
      rcases h1 with h1 | ⟨x, hx, xd, hxd, rfl⟩
      · exact absurd ((hsp _ _).1 h1) h2
      · exact ⟨(hsp _ _).2.1, ctx, l, rfl, hok, x, by simpa using hx, hxd, rfl,
          rfl⟩
    · exact absurd ((hsp _ _).1 h1) h2

theorem stepsTransmitAll {tm : NodeRuntime.Transmitter Buffer LazySignature}
    (htm : TransmitAdds tm ∧ TransmitSends tm) (env : Buffer)
    (msg : Runtime.Message)
    (sigs : List LazySignature) (n : Nat) (t : EnumeratedNetwork.Transmission)
    (h : t ∈ RuntimeLibrary.transmitAll tm env msg sigs n) :
    t ∈ env ∨ t.msg = msg :=
  (mem_transmitAll_of htm.1 htm.2 env msg sigs n t h).imp_right And.left

theorem stepsInputTransmit {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : EnumeratedNetwork.State SNode) (dest : Nat)
    (ctx : RelayedVoteAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (d : Runtime.Directory.Indexed) :
    TransmitAdds ((stepsInput crypto st dest ctx l).atNodes d).sys.transmit ∧
      TransmitSends
          ((stepsInput crypto st dest ctx l).atNodes d).sys.transmit :=
  ⟨EnumeratedNetwork.transmitter_union d, EnumeratedNetwork.transmitter_mem d⟩

theorem stepsHandleFacts
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Buffer RelayedVoteAPI.Context
        LazySignature) (hr : rt.ctx.retire () = false) :
    let r := RelayedVoteImplementation.handleHelper codec node rt
    (∀ k, k ∈ node.votes → k ∈ r.1.votes) ∧
    (r.1.params = node.params) ∧
    (node.vproof.isSome = true → r.1.vproof = node.vproof) ∧
    (node.send.isSome = true → r.1.send = node.send) ∧
    (node.cert.isSome = true → r.1.cert = node.cert) := by
  intro r
  refine ⟨fun k hk => ?_, handle_params codec node rt,
    handle_vproof codec node rt hr,
    handle_send codec node rt hr, handle_cert codec node rt hr⟩
  rcases handle_votes codec node rt
      hr with ⟨hv, -⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hv, -⟩ |
        ⟨_, _, _, _, _, _, -, -, -, -, -, hv, -⟩
  · rw [hv]; exact hk
  · rw [hv, Dafny.Map.mem_insert]; exact Or.inr hk
  · rw [hv]; exact hk

theorem stepsInsertVoters {V : Type} (m : Dafny.Map Runtime.Message (List V))
    (d data : Runtime.Message) (x : V) :
    ((m.insert d ((m.get? d).getD [] ++ [x])).get? data).getD [] =
      (m.get? data).getD [] ∨
      ∃ y, ((m.insert d ((m.get? d).getD [] ++ [x])).get? data).getD [] =
        (m.get? data).getD [] ++ [y] := by
  by_cases h : data = d
  · subst h; right; exact ⟨x, by simp⟩
  · left; rw [Dafny.Map.get?_insert_of_ne _ _ _ _ h]

theorem stepsHandleVoters
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Buffer RelayedVoteAPI.Context LazySignature)
    (data : Runtime.Message) (hr : rt.ctx.retire () = false) :
    let r := RelayedVoteImplementation.handleHelper codec node rt
    (r.1.voters.get? data).getD [] = (node.voters.get? data).getD [] ∨
      ∃ x, (r.1.voters.get? data).getD [] =
        (node.voters.get? data).getD [] ++ [x] := by
  intro r
  rcases handle_votes codec node rt
      hr with ⟨-, hv, -⟩ |
        ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, hv, -⟩ |
        ⟨_, _, _, _, _, _, -, -, -, -, -, -, hv, -⟩
  · left; rw [hv]
  · rw [hv, stepsDiteGet]; exact stepsInsertVoters _ _ _ _
  · left; rw [hv]

theorem stepsHandleTransmits
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Buffer RelayedVoteAPI.Context LazySignature)
    (h1 : rt.env = ∅)
    (h2 : TransmitAdds rt.sys.transmit ∧ TransmitSends rt.sys.transmit)
    (h3 : node.vproof.isSome = true) :
    ∀ t ∈ (RelayedVoteImplementation.handleHelper codec node rt).2,
      (∃ s d p, t.msg = codec.enc (.vote s d p)) ∨
      ∃ vd vs p, t.msg = codec.enc (.certificate vd vs p) := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at h1 h2
  subst h1
  intro t ht
  cases hr : ctx.retire ()
  case true => simp [RelayedVoteImplementation.handleHelper, hr] at ht
  rw [stepsHandleActive codec node _ hr] at ht
  have h3' : node.vproof.isNone = false := by
    simpa [Option.isNone_iff_eq_none, ← Option.isSome_iff_ne_none] using h3
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rcases hc : ctx.interrupt () with _ | _ | _ <;>
      simp only [RelayedVoteImplementation.handleActive, hc] at ht
    · split_ifs at ht <;> simp at ht
    · split_ifs at ht
      · simp at ht
      · obtain ⟨hm1, -⟩ := h2.2 _ _ _ _ ht
        rw [hm1]
        exact Or.inl ⟨_, _, _, rfl⟩
    · simp at ht
  · simp [RelayedVoteImplementation.handleActive] at ht
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src |
        ⟨vd, vs, proof⟩)
    · simp [RelayedVoteImplementation.handleActive, hm] at ht
    · simp [RelayedVoteImplementation.handleActive, hm] at ht
    ·
      rcases hd : codec.dec data with _ | (val | _ | _ | _) <;>
        simp only [RelayedVoteImplementation.handleActive, hm, hd, h3',
          Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ht <;>
        split_ifs at ht
      all_goals first
        | (simp at ht; done)
        | (rcases stepsTransmitAll h2 _ _ _ _ t ht with h | h
           · simp at h
           · exact Or.inr ⟨_, _, _, h⟩)
    · simp only [RelayedVoteImplementation.handleActive, hm] at ht
      split at ht
      · obtain ⟨hm1, -⟩ := h2.2 _ _ _ _ ht
        rw [hm1]
        exact Or.inr ⟨_, _, _, rfl⟩
      · split_ifs at ht
        · obtain ⟨hm1, -⟩ := h2.2 _ _ _ _ ht
          rw [hm1]
          exact Or.inl ⟨_, _, _, rfl⟩
        · simp at ht
    · simp only [RelayedVoteImplementation.handleActive, hm, h3',
        Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ht
      split_ifs at ht <;> (try split at ht) <;> (try split_ifs at ht)
      all_goals first
        | (simp at ht; done)
        | (rcases stepsTransmitAll h2 _ _ _ _ t ht with h | h
           · simp at h
           · exact Or.inr ⟨_, _, _, h⟩)

theorem stepsHandleEq (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (node : SNode)
    (rt : Runtime.Input Buffer RelayedVoteAPI.Context LazySignature) :
    (RelayedVoteImplementation.program).handle codec node rt =
      RelayedVoteImplementation.handleHelper codec node
        (rt.atNodes node.params.dir) := rfl

theorem stepsNodeFacts {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) (i : Nat)
    (hr : ∀ ctx l, tr = .local_ i ctx l → EnumeratedNetwork.TransitionOk st tr →
        ctx.retire () = false) :
    let st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr
    let node := st.nodes[i]!.get!
    let node' := st'.nodes[i]!.get!
    (∀ k, k ∈ node.votes → k ∈ node'.votes) ∧
    (node'.params = node.params) ∧
    (node.vproof.isSome = true → node'.vproof = node.vproof) ∧
    (node.send.isSome = true → node'.send = node.send) ∧
    (node.cert.isSome = true → node'.cert = node.cert) ∧
    (∀ data, (node'.voters.get? data).getD [] =
      (node.voters.get? data).getD [] ∨
      ∃ x, (node'.voters.get? data).getD [] =
        (node.voters.get? data).getD [] ++ [x]) := by
  intro st' node node'
  rcases stepsNodeAt crypto (addr := addr) _ st tr i with h | ⟨ctx, l, htr, hok, -, h⟩
  · have h' : st'.nodes[i]! = st.nodes[i]! := h
    simp only [node', h']
    exact ⟨fun _ hk => hk, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ => Or.inl rfl⟩
  · have h' : st'.nodes[i]! = _ := h
    simp only [node', h', Option.get!_some, stepsHandleEq]
    have hr' : ((stepsInput crypto st i ctx l).atNodes
        node.params.dir).ctx.retire () = false :=
      hr ctx l htr hok
    have := stepsHandleFacts codec node
      ((stepsInput crypto st i ctx l).atNodes node.params.dir) hr'
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2,
      fun data => stepsHandleVoters codec node _ data hr'⟩

theorem stepsNewPendingVote {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (e : EnumeratedNetwork.MessageEvent) (h1 : e ∈
        (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st
        tr).sched.pendingm) (h2 : e ∉ st.sched.pendingm)
    (h3 : st.nodes[e.src]!.get!.vproof.isSome = true) :
    e.created = st.sched.time ∧ ((∃ s d p, e.msg = codec.enc (.vote s d p)) ∨
      ∃ vd vs p, e.msg = codec.enc (.certificate vd vs p)) := by
  obtain ⟨hc, ctx, l, -, -, tx, ht, -, hmsg, -⟩ :=
    stepsNewPending crypto (addr := addr) _ st tr e h1 h2
  refine ⟨hc, ?_⟩
  rw [stepsHandleEq] at ht
  rw [← hmsg]
  exact stepsHandleTransmits codec _ _ rfl (stepsInputTransmit _ _ _ _ _ _) h3
    _ ht

theorem stepsCertBroadcastPending {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : NodesInvar crypto addr codec st)
    (i : NodeID) (hi : i < st.nodes.length) (his : st.nodes[i]!.isSome = true)
    (hc : st.nodes[i]!.get!.cert = none) (hc' :
        (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st
        tr).nodes[i]!.get!.cert.isSome = true)
    (hstable : st.sched.stable = true)
    (hvote : match tr with
      | .local_ dest _ (.message _ _ msg _) =>
        dest = i ∧ ∃ s d p, codec.dec msg = some (.vote s d p)
      | _ => False)
    (dest : NodeID) (hd : dest < st.nodes.length) :
    let st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr
    ({ created := st.sched.time, dest := dest, src := i,
       msg := codec.enc (.certificate st'.nodes[i]!.get!.cert.get!.1.votedata
         st'.nodes[i]!.get!.cert.get!.1.voters none),
       sigs := [codec.enc (.certificate st'.nodes[i]!.get!.cert.get!.1.votedata
         st'.nodes[i]!.get!.cert.get!.1.voters none)] } : EnumeratedNetwork.MessageEvent) ∈ st'.sched.pendingm ∧
    (pendingCertificatesBetween codec st'.sched.pendingm dest i).card > 0 := by
  cases tr with
  | global g => exact hvote.elim
  | local_ d ctx l =>
  cases l with
  | interrupt => exact hvote.elim
  | timeout t => exact hvote.elim
  | message created src msg presigs =>
  obtain ⟨hd', s0, d0, p0, hdm⟩ := hvote
  subst hd'
  intro st'
  have hok : EnumeratedNetwork.TransitionOk st
      (EnumeratedNetwork.Transition.local_ d ctx
      (.message created src msg presigs) :
        EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :=
            ⟨hi, his, trivial⟩
  have hstep := stepsNextLocal crypto (addr := addr)
    ((RelayedVoteImplementation.program).handle codec) st d ctx _ hok
  simp only [stepsHandleEq] at hstep
  set node := st.nodes[d]!.get! with hnode
  set rt := (stepsInput crypto st d ctx
    (.message created src msg presigs)).atNodes node.params.dir with hrt
  have hnd : st'.nodes[d]!.get! =
      (RelayedVoteImplementation.handleHelper codec node rt).1 := by
    simp only [st']; rw [hstep, stepsSetGet _ _ _ hi]
  have hc'' : (RelayedVoteImplementation.handleHelper codec node
      rt).1.cert.isSome = true := by
    rw [← hnd]; exact hc'
  have hsz : dest < node.params.size := by rw [(h2 d ⟨hi, his⟩).2.1]; exact hd
  have htx := handle_cert_broadcast_tx codec node rt
    (EnumeratedNetwork.transmitter_transmit node.params.dir) (le_refl _) rfl hc
    hc'' msg (EnumeratedNetwork.signMessages crypto presigs src) s0 d0 p0 rfl
    hdm dest hsz
  have hsh : (EnumeratedNetwork.schedHandle st.sched
      (.local_ d ctx (.message created src msg presigs) :
        EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)).stable =
        st.sched.stable ∧
      (EnumeratedNetwork.schedHandle st.sched
      (.local_ d ctx (.message created src msg presigs) :
        EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)).time =
        st.sched.time := by
    unfold EnumeratedNetwork.schedHandle
    split <;> (try split) <;> (try split) <;> simp
  set r := RelayedVoteImplementation.handleHelper codec node rt with hr
  have hmem0 : EnumeratedNetwork.MessageEvent.mk st.sched.time dest d
      (codec.enc (.certificate r.1.cert.get!.1.votedata
        r.1.cert.get!.1.voters none)) [codec.enc (.certificate
          r.1.cert.get!.1.votedata r.1.cert.get!.1.voters none)] ∈
        st'.sched.pendingm := by
    simp only [st']
    rw [hstep]
    simp only [EnumeratedNetwork.schedTransmit, hsh.1, hstable, ↓reduceIte,
      Finset.mem_union, EnumeratedNetwork.mem_transmitMessages]
    right
    refine ⟨_, htx, dest, EnumeratedNetwork.resolve_address! crypto addr _
      (nodeInvar_dir (h2 d ⟨hi, his⟩)).symm hsz, ?_⟩
    rw [hsh.2]
  have hmem : EnumeratedNetwork.MessageEvent.mk st.sched.time dest d
      (codec.enc (.certificate st'.nodes[d]!.get!.cert.get!.1.votedata
        st'.nodes[d]!.get!.cert.get!.1.voters none))
        [codec.enc (.certificate st'.nodes[d]!.get!.cert.get!.1.votedata
          st'.nodes[d]!.get!.cert.get!.1.voters none)] ∈
        st'.sched.pendingm := by
    rw [hnd]; exact hmem0
  refine ⟨hmem, Finset.card_pos.2 ⟨_, Finset.mem_filter.2
    ⟨hmem, rfl, rfl, ?_, ?_⟩⟩⟩
  · simp [stepsInv codec h1]
  · simp [stepsInv codec h1]

theorem stepsLeaderCertRelayPending {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : NodesInvar crypto addr codec st)
    (hnr : ∀ i ctx l,
        tr = .local_ i ctx l → EnumeratedNetwork.TransitionOk st tr →
        ctx.retire () = false) (hi : interpretLeader st.nodes < st.nodes.length)
    (his : st.nodes[interpretLeader st.nodes]!.isSome = true)
    (hc : st.nodes[interpretLeader st.nodes]!.get!.cert = none)
    (hc' : (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st
        tr).nodes[interpretLeader st.nodes]!.get!.cert.isSome = true)
    (hstable : st.sched.stable = true)
    (dest : NodeID) (hd : dest < st.nodes.length) :
    (pendingCertificatesBetween codec (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr).sched.pendingm
      dest (interpretLeader st.nodes)).card > 0 := by
  set L := interpretLeader st.nodes with hLdef
  have hinv := h2 L ⟨hi, his⟩
  rcases nextNode_at crypto (addr := addr) codec st tr L with h | ⟨ctx, l, htr, -, -, hok, h⟩
  · rw [h, hc] at hc'; simp at hc'
  have hr : ctx.retire () = false := hnr L ctx l htr hok
  set node := st.nodes[L]!.get! with hnode
  set rt := stepRt crypto st tr L ctx with hrt
  have hcs : (RelayedVoteImplementation.handleHelper codec node
      rt).1.cert.isSome = true := by
    rw [h] at hc'; simpa using hc'
  obtain ⟨-, -, -, hctx, hev⟩ := stepRt_facts crypto st tr L ctx
  have ht := (stepRt_node crypto (addr := addr) st tr L ctx (nodeInvar_dir hinv)
    hinv.2.1).1
  have hsz : dest < node.params.size := by rw [hinv.2.1]; exact hd
  have htx : EnumeratedNetwork.Transmission.mk (node.params.dir.address! dest)
      (codec.enc (.certificate
        (RelayedVoteImplementation.handleHelper codec node
            rt).1.cert.get!.1.votedata
        (RelayedVoteImplementation.handleHelper codec node
            rt).1.cert.get!.1.voters
        none)) [codec.enc (.certificate
        (RelayedVoteImplementation.handleHelper codec node
            rt).1.cert.get!.1.votedata
        (RelayedVoteImplementation.handleHelper codec node
            rt).1.cert.get!.1.voters
        none)] ∈
      (RelayedVoteImplementation.handleHelper codec node rt).2 := by
    rcases handle_votes codec node rt (by rw [hctx]; exact hr) with
      ⟨-, -, hce⟩ |
      ⟨emsg, esigs, vs, data, proof, val, hevt, hdm, -⟩ |
      ⟨emsg, esigs, vd, vvs, proof, val, hevt, hdm, -⟩
    · rw [hce, hc] at hcs; simp at hcs
    · exact handle_cert_broadcast_tx codec node rt ht (le_refl _) rfl hc hcs emsg
        esigs vs data proof hevt hdm dest hsz
    · exact handle_cert_adopt_broadcast_tx codec node rt ht (le_refl _) rfl hc hcs
        ((stepsIsLeaderIff crypto (addr := addr) codec st L node hinv).2 rfl) emsg esigs vd
        vvs proof hevt hdm dest hsz
  have hsh : ∀ (t : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce),
      (EnumeratedNetwork.schedHandle st.sched t).stable = st.sched.stable ∧
      (EnumeratedNetwork.schedHandle st.sched t).time = st.sched.time := by
    intro t
    unfold EnumeratedNetwork.schedHandle
    split <;> (try split) <;> (try split) <;> simp
  subst htr
  rcases nextState_step crypto (addr := addr) codec st (.local_ L ctx l) with ⟨hn, -⟩ |
      ⟨dest', ctx', l', htr', -, -, -, -, hsch⟩
  · rw [hn, hc] at hc'; simp at hc'
  simp only [EnumeratedNetwork.Transition.local_.injEq] at htr'
  obtain ⟨rfl, rfl, rfl⟩ := htr'
  apply Finset.card_pos.2
  refine ⟨⟨st.sched.time, dest, L, codec.enc (.certificate
    (RelayedVoteImplementation.handleHelper codec node
        rt).1.cert.get!.1.votedata
    (RelayedVoteImplementation.handleHelper codec node rt).1.cert.get!.1.voters
    none), [codec.enc (.certificate
    (RelayedVoteImplementation.handleHelper codec node
        rt).1.cert.get!.1.votedata
    (RelayedVoteImplementation.handleHelper codec node rt).1.cert.get!.1.voters
    none)]⟩, Finset.mem_filter.2 ⟨?_, rfl, rfl,
      by simp [stepsInv codec h1], by simp [stepsInv codec h1]⟩⟩
  rw [hsch]
  simp only [EnumeratedNetwork.schedTransmit, (hsh _).1, hstable, ↓reduceIte,
    Finset.mem_union, EnumeratedNetwork.mem_transmitMessages]
  right
  exact ⟨_, htx, dest, EnumeratedNetwork.resolve_address! crypto addr _
    (nodeInvar_dir hinv).symm hsz, by simp [(hsh _).2]⟩

theorem stepsFirstVoteCreated
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option SNode))
    (dest src : NodeID) (e : EnumeratedNetwork.MessageEvent)
    (h : firstPendingVoteBetween codec pendingm nodes dest src = some e) :
    e.created = Set_.min_
      (messageEventCreatedSet (pendingVotesBetween codec pendingm dest src)) :=
      by
  simp only [firstPendingVoteBetween] at h
  split_ifs at h <;> (cases h; rfl)

theorem stepsFirstRetryCreated
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (nodes : List
        (Option SNode))
    (dest src : NodeID) (e : EnumeratedNetwork.MessageEvent)
    (h : firstPendingRetryBetween codec pendingm nodes dest src = some e) :
    e.created = Set_.min_ (messageEventCreatedSet
          (pendingRetriesBetween codec pendingm dest src)) := by
  simp only [firstPendingRetryBetween] at h
  split_ifs at h
  cases h; rfl

theorem stepsMinMono (A B : Finset Nat) (h1 : A ⊆ B) (h2 : A.card > 0) :
    Set_.min_ B ≤ Set_.min_ A := by
  have hb : B.card > 0 := lt_of_lt_of_le h2 (Finset.card_le_card h1)
  obtain ⟨hA, -⟩ := stepsMinMem A h2
  obtain ⟨-, hB⟩ := stepsMinMem B hb
  exact hB _ (h1 hA)

theorem stepsCreatedMono
    (A B : Finset EnumeratedNetwork.MessageEvent) (h1 : A ⊆ B)
    (h2 : A.card > 0) : Set_.min_ (messageEventCreatedSet B) ≤
      Set_.min_ (messageEventCreatedSet A) := by
  apply stepsMinMono
  · exact Finset.image_subset_image h1
  · simp only [messageEventCreatedSet]
    rw [gt_iff_lt, Finset.card_pos] at h2 ⊢
    exact h2.image _

theorem stepsCreatedMin (A : Finset EnumeratedNetwork.MessageEvent)
    (e : EnumeratedNetwork.MessageEvent)
    (h : e ∈ A) : Set_.min_ (messageEventCreatedSet A) ≤ e.created := by
  have hc : (messageEventCreatedSet A).card > 0 := by
    simp only [messageEventCreatedSet]
    exact Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ h⟩
  exact (stepsMinMem _ hc).2 _ (Finset.mem_image_of_mem _ h)

theorem stepsCountedVoter {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (st' : RelayedNetwork.State) (dest src : NodeID)
    (data : Runtime.Message) (hlen : st'.nodes.length = st.nodes.length)
    (hsrc : src < st.nodes.length) (hsrcs : st.nodes[src]!.isSome = true)
    (hinv : NodeInvar crypto addr codec st' dest st'.nodes[dest]!.get!)
    (h : ¬ (Partition.compl_
      (Partition.and_ (AbstractRelayedVote.seqHonest st.nodes)
      (voterPartition st'.nodes.length
        (if h : data ∈ st'.nodes[dest]!.get!.voters then
            st'.nodes[dest]!.get!.voters.get data h
          else []))) (AbstractRelayedVote.seqHonest st.nodes))[src]! = true) :
    src ∈ st'.nodes[dest]!.get!.votes := by
  rw [stepsDiteGet] at h
  have hl : (AbstractRelayedVote.seqHonest st.nodes).length =
      (voterPartition st'.nodes.length
        ((st'.nodes[dest]!.get!.voters.get? data).getD [])).length := by
    simp [AbstractRelayedVote.seqHonest, EnumeratedNetwork.honestNodes,
        voterPartition, hlen]
  obtain ⟨-, hat⟩ := stepsNhvpartAt _ _ hl src
      (by simpa [AbstractRelayedVote.seqHonest, EnumeratedNetwork.honestNodes])
  rw [hat, stepsSeqHonestAt _ _ hsrc, hsrcs,
    stepsVoterPartitionAt _ _ _ (by rw [hlen]; exact hsrc)] at h
  simp only [Bool.true_and, Bool.and_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_not] at h
  have hd : data ∈ st'.nodes[dest]!.get!.voters := by
    by_contra hd
    rw [(Dafny.Map.get?_eq_none_iff _ _).2 hd] at h
    simp [RelayedVoteImplementation.voterIDs] at h
  have hc := (hinv.2.2.2.2.2.2.2.1 data hd).1
  rw [Dafny.Map.get_eq_get? _ _ hd] at h
  simp only [Option.getD_some] at h
  have := hc (by rw [← Dafny.Map.get_eq_get! _ _ hd]; exact h)
  simpa using this

theorem stepsConsumedVote {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (e : EnumeratedNetwork.MessageEvent) (dest src : NodeID)
    (h1 : Codec.Invertible codec) (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ d _ _ => d = dest | .global _ => False)))
    (h2 : Invar crypto addr codec cparams st)
    (h2' : Invar crypto addr codec cparams (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr))
    (hspi : SendProofInvar st.nodes) (hpv : PendingVotesInvar codec st)
    (he : e ∈ pendingVotesBetween codec st.sched.pendingm dest src)
    (hout : e ∉ (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr).sched.pendingm)
    (hd : dest < st.nodes.length) (hds : st.nodes[dest]!.isSome = true)
    (hdv : st.nodes[dest]!.get!.vproof.isSome = true)
    (hs : src < st.nodes.length) (hss : st.nodes[src]!.isSome = true)
    (hssend : st.nodes[src]!.get!.send.isSome = true)
    (hnv : src ∉ st.nodes[dest]!.get!.votes)
    (hnc : st.nodes[dest]!.get!.cert.isSome = false)
    (hlead : dest = interpretLeader st.nodes) :
    src ∈ (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st
        tr).nodes[dest]!.get!.votes := by
  have hrv :=
    receive_pending_vote crypto (addr := addr) codec cparams st tr e dest src h1 hret h2.1
    h2.2.2.1 hpv hspi he
    (by
      intro _ hm
      simp only [pendingVotesBetween, Finset.mem_filter] at hm
      exact hout hm.1) hd hds hdv hs hss hssend hnv hnc hlead
  have hlen := stepsNodesLength crypto (addr := addr)
      ((RelayedVoteImplementation.program).handle codec) st tr
  have hinv' := h2'.1 dest ⟨by rw [hlen]; exact hd, by
    rw [stepsIsSomeAt]; exact hds⟩
  cases tr with
  | global g => exact hrv.elim
  | local_ dest' ctx l =>
    cases l with
    | message created lsrc msg presigs =>
      obtain ⟨hd', hs', hc⟩ := hrv
      subst hd' hs'
      exact stepsCountedVoter crypto (addr := addr) codec st _ dest src _ hlen
          hs hss hinv' hc.2
    | _ => exact hrv.elim

theorem stepsNotRetiringAt {Nonce : Type} (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (hnr : ∀ i ctx l,
        tr = .local_ i ctx l → EnumeratedNetwork.TransitionOk st tr →
        ctx.retire () = false)
    (id : Nat) (hd : id < st.nodes.length) (hds : st.nodes[id]!.isSome = true) :
    ¬ (CRetiring st tr ∧ (match (generalizing := false)
          tr with | .local_ d _ _ => d = id | .global _ => False)) := by
  rintro ⟨hc, hm⟩
  cases tr with
  | global g => exact hc
  | local_ d ctx l =>
    simp only at hm
    subst hm
    obtain ⟨hr, ht⟩ := hc
    have hok : EnumeratedNetwork.TransitionOk st
        (EnumeratedNetwork.Transition.local_ d ctx l :
        EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :=
      ⟨hd, hds, by cases l <;> simp_all⟩
    have := hnr d ctx l rfl hok
    rw [hr] at this; exact absurd this (by simp)

theorem stepsRetireFalse {Nonce : Type} (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) (id : Nat)
    (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ d _ _ => d = id | .global _ => False))) :
    ∀ ctx l, tr = .local_ id ctx l → EnumeratedNetwork.TransitionOk st tr →
      ctx.retire () = false := by
  intro ctx l htr hok
  subst htr
  cases hc : ctx.retire ()
  · rfl
  · exfalso; apply hret
    simp only [EnumeratedNetwork.TransitionOk] at hok
    refine ⟨⟨hc, ?_⟩, rfl⟩
    cases l <;> simp_all

theorem stepsHandleTransmitsCertProof
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Buffer RelayedVoteAPI.Context LazySignature)
    (h1 : rt.env = ∅)
    (h2 : TransmitAdds rt.sys.transmit ∧ TransmitSends rt.sys.transmit)
    (h3 : node.cert.isSome = true) (h4 : node.send.isSome = true)
    (h5 : node.vproof.isSome = true) :
    ∀ t ∈ (RelayedVoteImplementation.handleHelper codec node rt).2,
      ∃ vd vs p, t.msg = codec.enc (.certificate vd vs (some p)) := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at h1 h2
  subst h1
  intro t ht
  cases hr : ctx.retire ()
  case true => simp [RelayedVoteImplementation.handleHelper, hr] at ht
  rw [stepsHandleActive codec node _ hr] at ht
  have h5' : node.vproof.isNone = false := by
    simpa [Option.isNone_iff_eq_none, ← Option.isSome_iff_ne_none] using h5
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rcases hc : ctx.interrupt () with _ | _ | _ <;>
      simp [RelayedVoteImplementation.handleActive, hc, h4, h5'] at ht
  · simp [RelayedVoteImplementation.handleActive] at ht
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src |
        ⟨vd, vs, proof⟩)
    · simp [RelayedVoteImplementation.handleActive, hm] at ht
    · simp [RelayedVoteImplementation.handleActive, hm] at ht
    · simp only [RelayedVoteImplementation.handleActive, hm, h3, h5',
        Bool.false_and, Bool.false_eq_true, apply_ite Prod.snd, ite_self,
        ↓reduceIte] at ht
      exact absurd ht (Finset.notMem_empty _)
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h3
      obtain ⟨vp, hvp⟩ := Option.isSome_iff_exists.1 h5
      simp only [RelayedVoteImplementation.handleActive, hm, hc, hvp] at ht
      obtain ⟨hm1, -⟩ := h2.2 _ _ _ _ ht
      rw [hm1]
      exact ⟨_, _, _, rfl⟩
    · simp [RelayedVoteImplementation.handleActive, hm, h3] at ht

theorem stepsPairDecreases {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
        (dest src : NodeID)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h2' : Invar crypto addr codec cparams (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr))
    (hlive : AllHonestNodesTransmissionLive codec st.nodes st.sched.pendingm)
    (hspi : SendProofInvar st.nodes) (hpv : PendingVotesInvar codec st)
    (hpv' : PendingVotesInvar codec (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr))
    (hnr : ∀ i ctx l,
        tr = .local_ i ctx l → EnumeratedNetwork.TransitionOk st tr →
        ctx.retire () = false)
    (hsendall : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome = true →
      st.nodes[i]!.get!.send.isSome = true)
    (hd : dest < st.nodes.length) (hds : st.nodes[dest]!.isSome = true)
    (hs : src < st.nodes.length) (hss : st.nodes[src]!.isSome = true)
    (hlead : dest = interpretLeader st.nodes)
    (hpc : PendingCertificatesInvar codec st)
    (hpc' : PendingCertificatesInvar codec (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr))
    (hpls : SchedSigsSigned st.sched) :
    let st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr
    honestDeadlineBetween codec st'.sched.delay st'.sched.pendingm
      st'.nodes dest src ≤
      honestDeadlineBetween codec st.sched.delay st.sched.pendingm
        st.nodes dest src := by
  intro st'
  have hlen : st'.nodes.length = st.nodes.length :=
    stepsNodesLength crypto (addr := addr) ((RelayedVoteImplementation.program).handle codec)
      st tr
  have hds' : st'.nodes[dest]!.isSome = true := by
    simp only [st']; rw [stepsIsSomeAt]; exact hds
  have hss' : st'.nodes[src]!.isSome = true := by
    simp only [st']; rw [stepsIsSomeAt]; exact hss
  have hdelay : st'.sched.delay = st.sched.delay :=
    (stepsSchedDelay crypto (addr := addr) ((RelayedVoteImplementation.program).handle codec)
        st tr).1
  have hdf := stepsNodeFacts crypto (addr := addr) codec st tr dest (hnr dest)
  have hsf := stepsNodeFacts crypto (addr := addr) codec st tr src (hnr src)
  have hdsend := hsendall dest hd hds
  have hssend := hsendall src hs hss
  have hdv := hspi dest ⟨hd, hds⟩ hdsend
  have hsv := hspi src ⟨hs, hss⟩ hssend
  have hssend' : st'.nodes[src]!.get!.send.isSome = true := by
    have :=
        hsf.2.2.2.1 hssend; simp only [st'] at this ⊢; rw [this]; exact hssend
  have hsv' : st'.nodes[src]!.get!.vproof.isSome = true := by
    have := hsf.2.2.1 hsv; simp only [st'] at this ⊢; rw [this]; exact hsv
  have hpmi := h2.2.2.1
  have hpmi' := h2'.2.2.1
  by_cases hv' : src ∈ st'.nodes[dest]!.get!.votes ∨
      st'.nodes[dest]!.get!.cert.isSome = true
  · simp only [honestDeadlineBetween, hv', hds', and_true, hlen, hd, ↓reduceIte]
    exact Nat.zero_le _
  have hv : src ∉ st.nodes[dest]!.get!.votes :=
      fun h => hv' (Or.inl (hdf.1 _ h))
  have hc : st.nodes[dest]!.get!.cert.isSome = false := by
    cases hcs : st.nodes[dest]!.get!.cert.isSome
    · rfl
    · exfalso; apply hv'; right
      have hce : st'.nodes[dest]!.get!.cert = st.nodes[dest]!.get!.cert :=
        hdf.2.2.2.2.1 hcs
      rw [hce]; exact hcs
  have hdv' : st'.nodes[dest]!.get!.vproof.isSome = true := by
    have := hdf.2.2.1 hdv; simp only [st'] at this ⊢; rw [this]; exact hdv
  set V := firstPendingVoteBetween codec st.sched.pendingm st.nodes dest src
    with hV
  set C := firstPendingCertificateBetween codec st.sched.pendingm st.nodes dest
    src with hC
  set R := firstPendingRetryBetween codec st.sched.pendingm st.nodes src dest
    with hR
  set V' := firstPendingVoteBetween codec st'.sched.pendingm st'.nodes dest
    src with hV'
  set C' := firstPendingCertificateBetween codec st'.sched.pendingm st'.nodes
    dest src with hC'
  set R' := firstPendingRetryBetween codec st'.sched.pendingm st'.nodes src
    dest with hR'
  have hrw : honestDeadlineBetween codec st.sched.delay st.sched.pendingm
      st.nodes dest src =
      (if V.isSome then V.get!.created + st.sched.delay + 1
       else if C.isSome then C.get!.created + st.sched.delay + 1
       else if R.isSome then R.get!.created + st.sched.delay +
         st.sched.delay + 2 else 0) := by
    simp only [honestDeadlineBetween, hv, hc, Bool.false_eq_true, or_self,
      and_false, ↓reduceIte, hV, hC, hR]
  have hrw' : honestDeadlineBetween codec st'.sched.delay st'.sched.pendingm
      st'.nodes dest src =
      (if V'.isSome then V'.get!.created + st.sched.delay + 1
       else if C'.isSome then C'.get!.created + st.sched.delay + 1
       else if R'.isSome then R'.get!.created + st.sched.delay +
         st.sched.delay + 2 else 0) := by
    simp only [honestDeadlineBetween, hv', and_false, ↓reduceIte, hV', hC',
      hR', hdelay]
  rw [hrw', hrw]
  have hstay : ∀ e ∈ pendingVotesBetween codec st.sched.pendingm dest src,
      e ∈ pendingVotesBetween codec st'.sched.pendingm dest src := by
    intro e he
    by_contra hout
    have hout' : e ∉ st'.sched.pendingm := by
      intro hm
      simp only [pendingVotesBetween, Finset.mem_filter] at he hout
      exact hout ⟨hm, he.2⟩
    exact hv' (Or.inl (stepsConsumedVote crypto (addr := addr) codec cparams st tr e dest src
      h1 (stepsNotRetiringAt st tr hnr dest hd hds) h2 h2' hspi hpv he hout'
      hd hds hdv hs hss hssend hv hc hlead))
  have hstayC : ∀ e ∈ pendingCertificatesBetween codec st.sched.pendingm dest
      src, e ∈ pendingCertificatesBetween codec
        st'.sched.pendingm dest src := by
    intro e he
    by_contra hout
    have := receive_pending_certificate_adopt crypto (addr := addr) codec cparams st tr e dest
      src h1 (stepsNotRetiringAt st tr hnr dest hd hds) h2.1 hpc he hout hd hds
      hs hss hc (Or.inl hdv) (Or.inl hlead) (fun _ => hdv)
    cases tr with
    | global g => exact this.elim
    | local_ d ctx l =>
      cases l with
      | message created lsrc msg presigs =>
        obtain ⟨hdd, -, hcc⟩ := this
        subst hdd
        exact hv' (Or.inr hcc)
      | _ => exact this.elim
  have hstayR : ∀ r ∈ pendingRetriesBetween codec st.sched.pendingm src dest,
      r ∈ pendingRetriesBetween codec st'.sched.pendingm src dest ∨
        V'.isSome = true ∨ C'.isSome = true := by
    intro r hr
    by_cases hin : r ∈ pendingRetriesBetween codec st'.sched.pendingm src dest
    · exact Or.inl hin
    · right
      exact receive_pending_retry crypto (addr := addr) codec cparams st tr r dest src h1
        (stepsNotRetiringAt st tr hnr src hs hss) h2.1 hpmi hpv hspi hpc hr hin
        hd hds hdv hs hss hssend hv
  have hVcard' : V'.isSome = false →
      (pendingVotesBetween codec st'.sched.pendingm dest src).card = 0 :=
    fun h => no_firstPendingVoteBetween codec st' dest src h1 hpmi' hpv'
      (by simpa using h) ⟨by rw [hlen]; exact hs, hss', hssend'⟩ hsv'
      ⟨by rw [hlen]; exact hd, hds'⟩
  have hVcard : V.isSome = false →
      (pendingVotesBetween codec st.sched.pendingm dest src).card = 0 :=
    fun h => no_firstPendingVoteBetween codec st dest src h1 hpmi hpv
      (by simpa using h) ⟨hs, hss, hssend⟩ hsv ⟨hd, hds⟩
  have hRcard : R.isSome = false →
      (pendingRetriesBetween codec st.sched.pendingm src dest).card = 0 :=
    fun h => no_firstPendingRetryBetween codec st src dest h1 hpmi hpv
      (by simpa using h) ⟨hd, hds⟩
  have hCcard : ∀ (s0 : RelayedNetwork.State),
      PendingCertificatesInvar codec s0 → PendingMessagesInvar codec s0 →
      src < s0.nodes.length → s0.nodes[src]!.isSome = true →
      dest < s0.nodes.length → s0.nodes[dest]!.isSome = true →
      s0.nodes[src]!.get!.vproof.isSome = true →
      (firstPendingCertificateBetween codec s0.sched.pendingm s0.nodes dest
        src).isSome = false →
      (pendingCertificatesBetween codec s0.sched.pendingm dest src).card =
        0 := by
    intro s0 hpc0 hpm0 hs0 hss0 hd0 hds0 hsv0 hn
    by_cases hsc : s0.nodes[src]!.get!.cert.isSome = true
    · exact no_firstPendingCertificateBetween codec s0 dest src h1 hpm0 hpc0
        (by simpa using hn) ⟨hs0, hss0, hsc⟩ hsv0 ⟨hd0, hds0⟩
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      simp only [pendingCertificatesBetween, Finset.mem_filter] at he
      obtain ⟨hmem, hes, hed, hdec, hev⟩ := he
      obtain ⟨hsc', -, -⟩ := hpc0 e ⟨hmem, by rw [hes]; exact hs0,
        by rw [hes]; exact hss0, by rw [hed]; exact hd0,
        by rw [hed]; exact hds0, hdec⟩ hev
      rw [hes] at hsc'
      exact hsc hsc'
  have hCcard' := hCcard st' hpc' hpmi' (by rw [hlen]; exact hs) hss'
    (by rw [hlen]; exact hd) hds' hsv'
  have hCcard0 := hCcard st hpc hpmi hs hss hd hds hsv
  have hlive0 : V.isSome = true ∨ C.isSome = true ∨ R.isSome = true := by
    by_contra hn
    simp only [not_or, Bool.not_eq_true] at hn
    obtain ⟨n1, n2, n3⟩ := hn
    have hl := hlive.1 src
    rw [← hlead] at hl
    rcases hl ⟨hs, hss, hd, hds, hssend, hsv⟩ with h | h | h | h | h
    · rw [hVcard n1] at h; omega
    · rw [hRcard n3] at h; omega
    · rw [hCcard0 n2] at h; omega
    · exact hv h
    · rw [hc] at h; exact Bool.false_ne_true h
  have hcrV : ∀ e, V = some e → e ∈ pendingVotesBetween codec st.sched.pendingm
      dest src ∧ e.created = Set_.min_ (messageEventCreatedSet
        (pendingVotesBetween codec st.sched.pendingm dest src)) :=
    fun e he => ⟨stepsFirstPendingVoteMem codec _ _ _ _ e he,
      stepsFirstVoteCreated codec _ _ _ _ e he⟩
  have hcrC : ∀ (P : Finset EnumeratedNetwork.MessageEvent)
      (N : List (Option SNode)) (e : EnumeratedNetwork.MessageEvent),
      firstPendingCertificateBetween codec P N dest src = some e →
      e ∈ pendingCertificatesBetween codec P dest src ∧
      e.created = Set_.min_ (messageEventCreatedSet
        (pendingCertificatesBetween codec P dest src)) := by
    intro P N e he
    refine ⟨stepsFirstPendingCertificateMem codec _ _ _ _ e he, ?_⟩
    simp only [firstPendingCertificateBetween] at he
    split_ifs at he <;> (cases he; rfl)
  have hbnd : ∀ e ∈ st.sched.pendingm, e.dest < st.nodes.length →
      st.sched.time ≤ e.created + st.sched.delay + 1 :=
    fun e he hd' => (hpmi e he).2.2.1 hd'
  have hnew : ∀ e ∈ st'.sched.pendingm, e ∉ st.sched.pendingm →
      e.created = st.sched.time :=
    fun e h h' => (stepsNewPending crypto (addr := addr) _ st tr e h h').1
  have hRbig : R.isSome = true → st.sched.time + st.sched.delay + 1 ≤
      R.get!.created + st.sched.delay + st.sched.delay + 2 := by
    intro hRs
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hRs
    have hrm := stepsFirstPendingRetryMem codec _ _ _ _ r hr
    have := hbnd r (Finset.mem_filter.1 hrm).1
      (by rw [(Finset.mem_filter.1 hrm).2.2.1]; exact hs)
    rw [hr, Option.get!_some]
    unfold Time at *
    omega
  by_cases hV's : V'.isSome = true
  · obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 hV's
    rw [if_pos hV's, he', Option.get!_some]
    obtain ⟨he'm, he'c⟩ := stepsFirstPendingVoteMem codec _ _ _ _ e' he',
      stepsFirstVoteCreated codec _ _ _ _ e' he'
    by_cases hVs : V.isSome = true
    · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hVs
      rw [if_pos hVs, he, Option.get!_some]
      have := stepsCreatedMin _ e (hstay e (hcrV e he).1)
      rw [← he'c] at this
      unfold Time at *
      omega
    · rw [if_neg hVs]
      have hz := hVcard (by simpa using hVs)
      have hnew' : e' ∉ st.sched.pendingm := by
        intro hm
        have : e' ∈ pendingVotesBetween codec st.sched.pendingm dest src := by
          simp only [pendingVotesBetween, Finset.mem_filter] at he'm ⊢
          exact ⟨hm, he'm.2⟩
        rw [Finset.card_eq_zero] at hz; rw [hz] at this; simp at this
      have hcr := hnew e' (Finset.mem_filter.1 he'm).1 hnew'
      by_cases hCs : C.isSome = true
      ·
        exfalso
        obtain ⟨c, hcC⟩ := Option.isSome_iff_exists.1 hCs
        have hsc : st.nodes[src]!.get!.cert.isSome = true := by
          simp only [hC, firstPendingCertificateBetween] at hcC
          split_ifs at hcC with hh
          all_goals exact hh.2.2.1
        obtain ⟨-, ctx, l, -, -, tx, ht, -, htxm, -⟩ :=
          stepsNewPending crypto (addr := addr) _ st tr e' (Finset.mem_filter.1 he'm).1 hnew'
        rw [stepsHandleEq] at ht
        have hes : e'.src = src := (Finset.mem_filter.1 he'm).2.1
        rw [hes] at ht
        obtain ⟨vd, vs, p, hm'⟩ := stepsHandleTransmitsCertProof codec _ _ rfl
          (stepsInputTransmit _ _ _ _ _ _) hsc hssend hsv _ ht
        have hvm := (Finset.mem_filter.1 he'm).2.2.2
        rw [htxm] at hm'
        rw [hm', stepsInv codec h1] at hvm
        simp at hvm
      · rw [if_neg hCs]
        have hRs : R.isSome = true := by
          rcases hlive0 with h | h | h
          · exact absurd h hVs
          · exact absurd h hCs
          · exact h
        rw [if_pos hRs]
        have := hRbig hRs
        rw [hcr]
        unfold Time at *
        omega
  · rw [if_neg hV's]
    have hz' := hVcard' (by simpa using hV's)
    have hVs : ¬ V.isSome = true := by
      intro hVs
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hVs
      have := hstay e (hcrV e he).1
      rw [Finset.card_eq_zero] at hz'; rw [hz'] at this; simp at this
    rw [if_neg hVs]
    by_cases hC's : C'.isSome = true
    · obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hC's
      rw [if_pos hC's, hc', Option.get!_some]
      obtain ⟨hc'm, hc'c⟩ := hcrC _ _ c' hc'
      by_cases hCs : C.isSome = true
      · obtain ⟨c, hcC⟩ := Option.isSome_iff_exists.1 hCs
        rw [if_pos hCs, hcC, Option.get!_some]
        obtain ⟨hcm, hcc⟩ := hcrC _ _ c hcC
        have := stepsCreatedMin _ c (hstayC c hcm)
        rw [← hc'c] at this
        unfold Time at *
        omega
      · rw [if_neg hCs]
        have hz := hCcard0 (by simpa using hCs)
        have hnew' : c' ∉ st.sched.pendingm := by
          intro hm
          have : c' ∈ pendingCertificatesBetween codec st.sched.pendingm dest
              src := by
            simp only [pendingCertificatesBetween, Finset.mem_filter] at hc'm ⊢
            exact ⟨hm, hc'm.2⟩
          rw [Finset.card_eq_zero] at hz; rw [hz] at this; simp at this
        have hcr := hnew c' (Finset.mem_filter.1 hc'm).1 hnew'
        have hRs : R.isSome = true := by
          rcases hlive0 with h | h | h
          · exact absurd h hVs
          · exact absurd h hCs
          · exact h
        rw [if_pos hRs]
        have := hRbig hRs
        rw [hcr]
        unfold Time at *
        omega
    · rw [if_neg hC's]
      have hz'C := hCcard' (by simpa using hC's)
      have hCs : ¬ C.isSome = true := by
        intro hCs
        obtain ⟨c, hcC⟩ := Option.isSome_iff_exists.1 hCs
        have := hstayC c (hcrC _ _ c hcC).1
        rw [Finset.card_eq_zero] at hz'C; rw [hz'C] at this; simp at this
      rw [if_neg hCs]
      by_cases hR's : R'.isSome = true
      · obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hR's
        rw [if_pos hR's, hr', Option.get!_some]
        have hr'c := stepsFirstRetryCreated codec _ _ _ _ r' hr'
        have hRs : R.isSome = true := by
          rcases hlive0 with h | h | h
          · exact absurd h hVs
          · exact absurd h hCs
          · exact h
        rw [if_pos hRs]
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hRs
        rw [hr, Option.get!_some]
        have hrc := stepsFirstRetryCreated codec _ _ _ _ r hr
        have hpos : (pendingRetriesBetween codec st.sched.pendingm src
            dest).card > 0 :=
          Finset.card_pos.2 ⟨r, stepsFirstPendingRetryMem codec _ _ _ _ r hr⟩
        have hsub : pendingRetriesBetween codec st.sched.pendingm src dest ⊆
            pendingRetriesBetween codec st'.sched.pendingm src dest := by
          intro x hx
          rcases hstayR x hx with h | h | h
          · exact h
          · exact absurd h hV's
          · exact absurd h hC's
        have := stepsCreatedMono _ _ hsub hpos
        rw [← hrc, ← hr'c] at this
        unfold Time at *
        omega
      · rw [if_neg hR's]; exact Nat.zero_le _

theorem stepsSendAll (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (hsig : SignedEnvelopesInvar codec st)
    (hsend : (AbstractRelayedVote.computeSend
      (ProofBuilder.interpretNodes interpretNode codec cparams st)).isSome =
        true) (huna : AbstractRelayedVote.UnanimousSend
      (ProofBuilder.interpretNodes interpretNode codec cparams st)
      (AbstractRelayedVote.computeSend
        (ProofBuilder.interpretNodes interpretNode codec cparams st))) :
    ∀ i, i < st.nodes.length → st.nodes[i]!.isSome = true →
      st.nodes[i]!.get!.send = AbstractRelayedVote.computeSend
        (ProofBuilder.interpretNodes interpretNode codec cparams st) ∧
      st.nodes[i]!.get!.send.isSome = true := by
  intro i hi his
  have := (AbstractRelayedVote.unanimousSend_iff _ _).1 huna i
      ⟨by rw [stepsInterpLen]; exact hi, by
    rw [stepsInterpAt _ _ _ _ hi]; simpa using his⟩
  rw [stepsInterpAt _ _ _ _ hi] at this
  have hso := sendOf_held codec st i hsig hi his
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 his
  rw [hn] at this hso ⊢
  simp only [Option.get!_some] at hso
  simp only [Option.map_some, Option.get!_some, interpretNodeHelper, hso]
      at this ⊢
  exact ⟨this, by rw [this]; exact hsend⟩

theorem step_keeps_vote {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context
        Nonce) (id : NodeID)
    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h2 : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = id | .global _ => False))) :
    let st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr
    st'.nodes.length = st.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
    (st.nodes[id]!.get!.send.isSome = true → st'.nodes[id]!.get!.send =
        st.nodes[id]!.get!.send) ∧
    (st.nodes[id]!.get!.vproof.isSome = true →
      st'.nodes[id]!.get!.vproof = st.nodes[id]!.get!.vproof) := by
  intro st'
  have hr : ∀ ctx l,
      tr = .local_ id ctx l → EnumeratedNetwork.TransitionOk st tr →
      ctx.retire () = false := by
    intro ctx l htr hok
    subst htr
    cases hc : ctx.retire ()
    · rfl
    · exfalso; apply h2
      simp only [EnumeratedNetwork.TransitionOk] at hok
      refine ⟨⟨hc, ?_⟩, rfl⟩
      cases l <;> simp_all
  obtain ⟨-, m2, m3, -⟩ := nextNode_mono crypto (addr := addr) codec st tr id hr
  exact
      ⟨next_length crypto (addr := addr) codec st tr, by rw [next_is_some]; exact h1.2, m2, m3⟩

theorem stepsInterpLeaderEq {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :
    interpretLeader (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr).nodes =
      interpretLeader st.nodes := by
  simp only [interpretLeader, next_length crypto (addr := addr) codec st tr,
    invBInterpretParams crypto (addr := addr) codec st tr]

theorem stepsVoteMaxGe {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State)
    (h2 : Invar crypto addr codec cparams st) (hspi : SendProofInvar st.nodes)
    (hst : StableOk codec st) (hlh : LeaderHonestNodes st.nodes)
    (hsend : (AbstractRelayedVote.computeSend
      (ProofBuilder.interpretNodes interpretNode codec cparams st)).isSome =
        true) (huna : AbstractRelayedVote.UnanimousSend
      (ProofBuilder.interpretNodes interpretNode codec cparams st)
      (AbstractRelayedVote.computeSend
        (ProofBuilder.interpretNodes interpretNode codec cparams st)))
    (hlc : st.nodes[interpretLeader st.nodes]!.get!.cert.isSome = false) :
    st.sched.time ≤ Set_.max_
      (voteDeadlineSet codec st.sched.delay st.sched.pendingm st.nodes) := by
  obtain ⟨hlive, hsig, hpv, hpc⟩ := hst
  obtain ⟨hll, hls⟩ := hlh
  obtain ⟨src, hsrc, hsrcs, hssend, hnv⟩ :=
    stepsMissingVoter crypto (addr := addr) codec cparams st _ h2 hsig rfl hll hls hlc hsend huna
  have hpos := stepsHonestDeadlinePositive crypto (addr := addr) codec cparams st _
    src h2 hpv hlive hspi hll hls hsrc hsrcs hssend hnv hlc rfl hpc
  have hge := (honest_deadline_nonzero crypto (addr := addr) codec cparams st src _
    hlive h2 hsrc hll hpos).1
  have hmem : honestDeadlineBetween codec st.sched.delay st.sched.pendingm
      st.nodes (interpretLeader st.nodes) src ∈
      voteDeadlineSet codec st.sched.delay st.sched.pendingm st.nodes := by
    simp only [voteDeadlineSet, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range]
    exact ⟨src, ⟨hsrc, hsrcs⟩, rfl⟩
  exact le_trans hge (stepsLeMax _ _ hmem)

theorem stepsRelayDecreases {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h2' : Invar crypto addr codec cparams (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr))
    (hst : StableOk codec st)
    (hpv' : PendingVotesInvar codec (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr))
    (hpc' : PendingCertificatesInvar codec (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr))
    (hspi : SendProofInvar st.nodes)
    (hnr : ∀ i ctx l,
        tr = .local_ i ctx l → EnumeratedNetwork.TransitionOk st tr →
        ctx.retire () = false)
    (hdvall : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome = true →
      st.nodes[i]!.get!.vproof.isSome = true) (hlh : LeaderHonestNodes st.nodes)
    (hsend : (AbstractRelayedVote.computeSend
      (ProofBuilder.interpretNodes interpretNode codec cparams st)).isSome =
        true) (hready : AbstractRelayedVote.UnanimousSend
      (ProofBuilder.interpretNodes interpretNode codec cparams st)
      (AbstractRelayedVote.computeSend
        (ProofBuilder.interpretNodes interpretNode codec cparams st)) ∨
      LeaderHoldsNodes st.nodes)
    (dest : NodeID) (hd : dest < st.nodes.length)
    (hds : st.nodes[dest]!.isSome = true)
    (hpls : SchedSigsSigned st.sched) :
    let st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr
    honestRelayDeadline codec st'.sched.delay st'.sched.pendingm st'.nodes
      dest ≤
      honestRelayDeadline codec st.sched.delay st.sched.pendingm st.nodes
        dest := by
  intro st'
  have hst0 := hst
  obtain ⟨hlive, hsig, hpv, hpc⟩ := hst0
  have hpmi := h2.2.2.1
  have hpmi' := h2'.2.2.1
  have hlen : st'.nodes.length = st.nodes.length :=
    next_length crypto (addr := addr) codec st tr
  have hiss := next_is_some crypto (addr := addr) codec st tr
  have hdelay : st'.sched.delay = st.sched.delay :=
    (stepsSchedDelay crypto (addr := addr) ((RelayedVoteImplementation.program).handle codec)
        st tr).1
  have hL : interpretLeader st'.nodes = interpretLeader st.nodes :=
    stepsInterpLeaderEq crypto (addr := addr) codec st tr
  obtain ⟨hll, hls⟩ := hlh
  set L := interpretLeader st.nodes with hLdef
  have hds' : st'.nodes[dest]!.isSome = true := by rw [hiss]; exact hds
  have hls' : st'.nodes[L]!.isSome = true := by rw [hiss]; exact hls
  have hdf := stepsNodeFacts crypto (addr := addr) codec st tr dest (hnr dest)
  have hlf := stepsNodeFacts crypto (addr := addr) codec st tr L (hnr L)
  have hdv := hdvall dest hd hds
  have hunaOf : ¬ (L < st.nodes.length ∧ st.nodes[L]!.isSome = true ∧
      st.nodes[L]!.get!.cert.isSome = true) →
      AbstractRelayedVote.UnanimousSend
        (ProofBuilder.interpretNodes interpretNode codec cparams st)
        (AbstractRelayedVote.computeSend
          (ProofBuilder.interpretNodes interpretNode codec cparams st)) :=
    fun hlc => hready.resolve_right (fun h => hlc ⟨h.1.1, h.1.2, h.2.1⟩)
  by_cases hdc' : st'.nodes[dest]!.get!.cert.isSome = true
  · simp only [honestRelayDeadline, hL, hlen, hd, hds', hdc', and_self,
      ↓reduceIte]
    exact Nat.zero_le _
  have hdc : st.nodes[dest]!.get!.cert.isSome = false := by
    cases h : st.nodes[dest]!.get!.cert.isSome
    · rfl
    · exfalso; apply hdc'
      have := hdf.2.2.2.2.1 h; simp only [st'] at this ⊢; rw [this]; exact h
  have hdc2 : ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
      st.nodes[dest]!.get!.cert.isSome = true) := fun h => by
    rw [hdc] at h; exact Bool.false_ne_true h.2.2
  have hdc3 : ¬ (dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
      st'.nodes[dest]!.get!.cert.isSome = true) := fun h => hdc' h.2.2
  set C := firstPendingCertificateBetween codec st.sched.pendingm st.nodes dest
    L with hC
  set C' := firstPendingCertificateBetween codec st'.sched.pendingm st'.nodes
    dest L with hC'
  set R := firstPendingRetryBetween codec st.sched.pendingm st.nodes L dest
    with hR
  set R' := firstPendingRetryBetween codec st'.sched.pendingm st'.nodes L dest
    with hR'
  have hrw : honestRelayDeadline codec st.sched.delay st.sched.pendingm
      st.nodes dest =
      (if C.isSome then C.get!.created + st.sched.delay + 1
       else if ¬ (L < st.nodes.length ∧ st.nodes[L]!.isSome = true ∧
          st.nodes[L]!.get!.cert.isSome = true) then
         Set_.max_ (voteDeadlineSet codec st.sched.delay st.sched.pendingm
           st.nodes) + st.sched.delay + 1
       else if R.isSome then R.get!.created + st.sched.delay +
         st.sched.delay + 2 else 0) := by
    unfold honestRelayDeadline
    dsimp only
    rw [if_neg hdc2]
  have hrw' : honestRelayDeadline codec st'.sched.delay st'.sched.pendingm
      st'.nodes dest =
      (if C'.isSome then C'.get!.created + st.sched.delay + 1
       else if ¬ (L < st.nodes.length ∧ st'.nodes[L]!.isSome = true ∧
          st'.nodes[L]!.get!.cert.isSome = true) then
         Set_.max_ (voteDeadlineSet codec st'.sched.delay st'.sched.pendingm
           st'.nodes) + st.sched.delay + 1
       else if R'.isSome then R'.get!.created + st.sched.delay +
         st.sched.delay + 2 else 0) := by
    unfold honestRelayDeadline
    dsimp only
    rw [hL, if_neg hdc3, hdelay]
    simp only [hlen]
    rfl
  rw [hrw', hrw]
  have hcrC : ∀ (P : Finset EnumeratedNetwork.MessageEvent)
      (N : List (Option SNode)) (e : EnumeratedNetwork.MessageEvent),
      firstPendingCertificateBetween codec P N dest L = some e →
      e ∈ pendingCertificatesBetween codec P dest L ∧
      e.created = Set_.min_ (messageEventCreatedSet
        (pendingCertificatesBetween codec P dest L)) := by
    intro P N e he
    refine ⟨stepsFirstPendingCertificateMem codec _ _ _ _ e he, ?_⟩
    simp only [firstPendingCertificateBetween] at he
    split_ifs at he <;> (cases he; rfl)
  have hstayC : ∀ e ∈ pendingCertificatesBetween codec st.sched.pendingm dest
      L, e ∈ pendingCertificatesBetween codec st'.sched.pendingm dest L := by
    intro e he
    by_contra hout
    have := receive_pending_certificate_adopt crypto (addr := addr) codec cparams st tr e dest
      L h1 (stepsNotRetiringAt st tr hnr dest hd hds) h2.1 hpc he hout hd hds
      hll hls hdc (Or.inl hdv) (Or.inr ⟨hLdef, hpls⟩) (fun _ => hdv)
    cases tr with
    | global g => exact this.elim
    | local_ d ctx l =>
      cases l with
      | message created lsrc msg presigs =>
        obtain ⟨hdd, -, hcc⟩ := this
        subst hdd
        exact hdc' hcc
      | _ => exact this.elim
  have hCcard : ∀ (s0 : RelayedNetwork.State),
      (∀ i, i < s0.nodes.length → s0.nodes[i]!.isSome = true →
        s0.nodes[i]!.get!.cert.isSome = true →
        s0.nodes[i]!.get!.vproof.isSome = true) →
      PendingCertificatesInvar codec s0 → PendingMessagesInvar codec s0 →
      L < s0.nodes.length → s0.nodes[L]!.isSome = true →
      dest < s0.nodes.length → s0.nodes[dest]!.isSome = true →
      (firstPendingCertificateBetween codec s0.sched.pendingm s0.nodes dest
        L).isSome = false →
      (pendingCertificatesBetween codec s0.sched.pendingm dest L).card = 0 := by
    intro s0 hcv hpc0 hpm0 hl0 hls0 hd0 hds0 hn
    by_cases hsc : s0.nodes[L]!.get!.cert.isSome = true
    · exact no_firstPendingCertificateBetween codec s0 dest L h1 hpm0 hpc0
        (by simpa using hn) ⟨hl0, hls0, hsc⟩ (hcv L hl0 hls0 hsc) ⟨hd0, hds0⟩
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      simp only [pendingCertificatesBetween, Finset.mem_filter] at he
      obtain ⟨hmem, hes, hed, hdec, hev⟩ := he
      obtain ⟨hsc', -, -⟩ := hpc0 e ⟨hmem, by rw [hes]; exact hl0,
        by rw [hes]; exact hls0, by rw [hed]; exact hd0,
        by rw [hed]; exact hds0, hdec⟩ hev
      rw [hes] at hsc'
      exact hsc hsc'
  have hcv0 : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome = true →
      st.nodes[i]!.get!.cert.isSome = true →
      st.nodes[i]!.get!.vproof.isSome = true :=
    fun i hi his => (h2.1 i ⟨hi, his⟩).2.2.2.2.2.2.2.2.1
  have hcv0' : ∀ i, i < st'.nodes.length → st'.nodes[i]!.isSome = true →
      st'.nodes[i]!.get!.cert.isSome = true →
      st'.nodes[i]!.get!.vproof.isSome = true :=
    fun i hi his => (h2'.1 i ⟨hi, his⟩).2.2.2.2.2.2.2.2.1
  have hCc := hCcard st hcv0 hpc hpmi hll hls hd hds
  have hCc' := hCcard st' hcv0' hpc' hpmi' (by rw [hlen]; exact hll) hls'
    (by rw [hlen]; exact hd) hds'
  have hbnd : ∀ e ∈ st.sched.pendingm, e.dest < st.nodes.length →
      st.sched.time ≤ e.created + st.sched.delay + 1 :=
    fun e he hd' => (hpmi e he).2.2.1 hd'
  have hnew : ∀ e ∈ st'.sched.pendingm, e ∉ st.sched.pendingm →
      e.created = st.sched.time :=
    fun e h h' => (stepsNewPending crypto (addr := addr) _ st tr e h h').1
  have hRshape : ∀ e ∈ pendingRetriesBetween codec st.sched.pendingm L dest,
      e.msg = codec.enc (.retry dest) ∧ e.sigs = [] := by
    intro e he
    simp only [pendingRetriesBetween, Finset.mem_filter] at he
    obtain ⟨hmem, hes, -, -, hev⟩ := he
    obtain ⟨-, -, -, hpm⟩ := hpmi e hmem
    rw [hes] at hpm
    exact (hpm ⟨hd, hds⟩).2.2 hev
  have hrelay : (L < st.nodes.length ∧ st.nodes[L]!.isSome = true ∧
      st.nodes[L]!.get!.cert.isSome = true) → C.isSome = false →
      R.isSome = true := by
    intro hlc hCn
    rcases hlive.2 dest ⟨hll, hls, hd, hds, hlc.2.2⟩ with h | h | h
    · rw [hCc hCn] at h; omega
    · obtain ⟨e, he, -⟩ := stepsFirstPendingRetryEq codec _ st.nodes L dest h
        hRshape
      rw [hR, he]; rfl
    · rw [hdc] at h; exact absurd h Bool.false_ne_true
  have hRold : ∀ r ∈ pendingRetriesBetween codec st'.sched.pendingm L dest,
      r ∈ st.sched.pendingm := by
    intro r hr
    by_contra hn
    have hr' := Finset.mem_filter.1 hr
    obtain ⟨-, ctx, l, -, -, tx, ht, -, htxm, -⟩ :=
      stepsNewPending crypto (addr := addr) _ st tr r hr'.1 hn
    rw [stepsHandleEq, hr'.2.1] at ht
    have hdec := hr'.2.2.2
    rcases stepsHandleTransmits codec _ _ rfl (stepsInputTransmit _ _ _ _ _ _)
      hdv _ ht with
      ⟨a, b, c, hm⟩ | ⟨a, b, c, hm⟩ <;>
      (rw [htxm] at hm; rw [hm, stepsInv codec h1] at hdec; simp at hdec)
  have hCbig : (L < st.nodes.length ∧ st.nodes[L]!.isSome = true ∧
      st.nodes[L]!.get!.cert.isSome = true) → C.isSome = false →
      st.sched.time + st.sched.delay + 1 ≤
        R.get!.created + st.sched.delay + st.sched.delay + 2 := by
    intro hlc hCn
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (hrelay hlc hCn)
    have hrm := stepsFirstPendingRetryMem codec _ _ _ _ r hr
    have := hbnd r (Finset.mem_filter.1 hrm).1
      (by rw [(Finset.mem_filter.1 hrm).2.2.1]; exact hll)
    rw [hr, Option.get!_some]
    unfold Time at *
    omega
  have hmax : ¬ (L < st.nodes.length ∧ st.nodes[L]!.isSome = true ∧
      st.nodes[L]!.get!.cert.isSome = true) →
      st.sched.time ≤ Set_.max_ (voteDeadlineSet codec st.sched.delay
        st.sched.pendingm st.nodes) := by
    intro hlc
    exact stepsVoteMaxGe crypto (addr := addr) codec cparams st h2 hspi hst ⟨hll, hls⟩ hsend
      (hunaOf hlc) (by
        cases h : st.nodes[L]!.get!.cert.isSome
        · rfl
        · exact absurd ⟨hll, hls, h⟩ hlc)
  by_cases hC's : C'.isSome = true
  · obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hC's
    rw [if_pos hC's, hc', Option.get!_some]
    obtain ⟨hc'm, hc'c⟩ := hcrC _ _ c' hc'
    by_cases hCs : C.isSome = true
    · obtain ⟨c, hcC⟩ := Option.isSome_iff_exists.1 hCs
      rw [if_pos hCs, hcC, Option.get!_some]
      have := stepsCreatedMin _ c (hstayC c (hcrC _ _ c hcC).1)
      rw [← hc'c] at this
      unfold Time at *
      omega
    · rw [if_neg hCs]
      have hz := hCc (by simpa using hCs)
      have hnew' : c' ∉ st.sched.pendingm := by
        intro hm
        have : c' ∈ pendingCertificatesBetween codec st.sched.pendingm dest
            L := by
          simp only [pendingCertificatesBetween, Finset.mem_filter] at hc'm ⊢
          exact ⟨hm, hc'm.2⟩
        rw [Finset.card_eq_zero] at hz; rw [hz] at this; simp at this
      have hcr := hnew c' (Finset.mem_filter.1 hc'm).1 hnew'
      rw [hcr]
      split_ifs with hlc hRs
      · have := hCbig hlc (by simpa using hCs)
        unfold Time at *
        omega
      · exact absurd (hrelay hlc (by simpa using hCs)) hRs
      · have := hmax hlc
        unfold Time at *
        omega
  · rw [if_neg hC's]
    have hz' := hCc' (by simpa using hC's)
    have hCs : ¬ C.isSome = true := by
      intro hCs
      obtain ⟨c, hcC⟩ := Option.isSome_iff_exists.1 hCs
      have := hstayC c (hcrC _ _ c hcC).1
      rw [Finset.card_eq_zero] at hz'; rw [hz'] at this; simp at this
    rw [if_neg hCs]
    by_cases hlc' : L < st.nodes.length ∧ st'.nodes[L]!.isSome = true ∧
        st'.nodes[L]!.get!.cert.isSome = true
    · rw [if_neg (not_not.2 hlc')]
      by_cases hR's : R'.isSome = true
      · obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hR's
        rw [if_pos hR's, hr', Option.get!_some]
        have hr'm := stepsFirstPendingRetryMem codec _ _ _ _ r' hr'
        have hr'c := stepsFirstRetryCreated codec _ _ _ _ r' hr'
        have hr'old := hRold r' hr'm
        by_cases hlc : L < st.nodes.length ∧ st.nodes[L]!.isSome = true ∧
            st.nodes[L]!.get!.cert.isSome = true
        · rw [if_neg (not_not.2 hlc)]
          have hRs := hrelay hlc (by simpa using hCs)
          rw [if_pos hRs]
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hRs
          rw [hr, Option.get!_some]
          have hrc := stepsFirstRetryCreated codec _ _ _ _ r hr
          have hpos : (pendingRetriesBetween codec st.sched.pendingm L
              dest).card > 0 :=
            Finset.card_pos.2 ⟨r, stepsFirstPendingRetryMem codec _ _ _ _ r hr⟩
          have hsub : pendingRetriesBetween codec st.sched.pendingm L dest ⊆
              pendingRetriesBetween codec st'.sched.pendingm L dest := by
            intro x hx
            by_contra hxo
            have hf := receive_pending_retry_cert crypto (addr := addr) codec cparams st tr x
              dest L h1 (stepsNotRetiringAt st tr hnr L hll hls) h2.1 hpmi hpc
              hx hxo hd hds hll hls hlc.2.2
            exact hC's (by simpa [hC', hL] using hf)
          have := stepsCreatedMono _ _ hsub hpos
          rw [← hrc, ← hr'c] at this
          unfold Time at *
          omega
        ·
          exfalso
          have hlc0 : st.nodes[L]!.get!.cert = none := by
            cases h : st.nodes[L]!.get!.cert
            · rfl
            · exact absurd ⟨hll, hls, by rw [h]; rfl⟩ hlc
          have hstab := (hpmi r' hr'old).1
          have hb := stepsLeaderCertRelayPending crypto (addr := addr) codec st tr h1 h2.1
            hnr hll hls hlc0 hlc'.2.2 hstab dest hd
          apply hC's
          obtain ⟨e, he, -⟩ := stepsFirstPendingCertificateEq codec _ _
            dest L (by rw [hlen]; exact hll) hls' hlc'.2.2 hb (by
              intro e he
              simp only [pendingCertificatesBetween, Finset.mem_filter] at he
              obtain ⟨hmem, hes, hed, hdec, hev⟩ := he
              obtain ⟨-, hm, hs⟩ := hpc' e ⟨hmem,
                by rw [hes, hlen]; exact hll, by rw [hes]; exact hls',
                by rw [hed, hlen]; exact hd, by rw [hed]; exact hds', hdec⟩
                hev
              rw [hes] at hm
              exact ⟨hs, hm.imp_left And.right⟩)
          rw [hC', he]; rfl
      · rw [if_neg hR's]; exact Nat.zero_le _
    · rw [if_pos hlc']
      have hlc : ¬ (L < st.nodes.length ∧ st.nodes[L]!.isSome = true ∧
          st.nodes[L]!.get!.cert.isSome = true) := by
        intro hlc; apply hlc'
        refine ⟨hll, hls', ?_⟩
        have := hlf.2.2.2.2.1 hlc.2.2; simp only [st'] at this ⊢
        rw [this]; exact hlc.2.2
      rw [if_pos hlc]
      have hvle : Set_.max_ (voteDeadlineSet codec st'.sched.delay
          st'.sched.pendingm st'.nodes) ≤ Set_.max_ (voteDeadlineSet codec
            st.sched.delay st.sched.pendingm st.nodes) := by
        apply stepsMaxLe
        intro x hx
        simp only [voteDeadlineSet, Finset.mem_image, Finset.mem_filter,
          Finset.mem_range] at hx
        obtain ⟨src, ⟨hs', hss'⟩, rfl⟩ := hx
        have hs : src < st.nodes.length := by rw [← hlen]; exact hs'
        have hss : st.nodes[src]!.isSome = true := by rw [← hiss]; exact hss'
        have hle := stepsPairDecreases crypto (addr := addr) codec cparams st tr L src h1 h2
          h2' hlive hspi hpv hpv' hnr
          (fun i hi his => (stepsSendAll codec cparams st hsig hsend
            (hunaOf hlc) i hi his).2) hll hls hs hss rfl hpc hpc' hpls
        simp only at hle
        rw [hL]
        refine le_trans hle (stepsLeMax _ _ ?_)
        simp only [voteDeadlineSet, Finset.mem_image, Finset.mem_filter,
          Finset.mem_range]
        exact ⟨src, ⟨hs, hss⟩, rfl⟩
      unfold Time at *
      omega

theorem interpretDeadline_decreases {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : (interpretDeadline codec cparams st).isSome = true)
    (hpls : SchedSigsSigned st.sched) :
    let st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr
    (interpretDeadline codec cparams st').isSome = true ∧
    Invar crypto addr codec cparams st'
    →
    (interpretDeadline codec cparams st').get! ≤
      (interpretDeadline codec cparams st).get! := by
  intro st' ⟨hsome', hinv'⟩
  have hnr : ∀ i ctx l,
      tr = .local_ i ctx l → EnumeratedNetwork.TransitionOk st tr →
      ctx.retire () = false := by
    intro i ctx l htr hok
    cases hc : ctx.retire ()
    · rfl
    · exfalso
      subst htr
      have :=
        retiring_deadline_none crypto (addr := addr) codec cparams st (.local_ i ctx l) h1 h2
        ⟨hc, by cases l <;> simp_all [EnumeratedNetwork.TransitionOk]⟩
            ⟨hok.1, hok.2.1⟩
      rw [Option.isNone_iff_eq_none] at this
      simp only [st'] at hsome'
      rw [this] at hsome'; simp at hsome'
  simp only [interpretDeadline] at h3 hsome' ⊢
  split_ifs at h3 hsome' ⊢
  all_goals try (simp at h3; done)
  all_goals try (simp at hsome'; done)
  have hA : CtxOk codec st := by assumption
  obtain ⟨hst', -, -, -⟩ : StableOk codec st' ∧ LeaderHonestNodes st'.nodes ∧
      (AbstractRelayedVote.computeSend
        (ProofBuilder.interpretNodes interpretNode codec cparams st')).isSome =
          true ∧
      (AbstractRelayedVote.UnanimousSend
        (ProofBuilder.interpretNodes interpretNode codec cparams st')
        (AbstractRelayedVote.computeSend
          (ProofBuilder.interpretNodes interpretNode codec cparams st')) ∨
        LeaderHoldsNodes st'.nodes) := by
            assumption
  obtain ⟨hst, hlh, hsend, huna⟩ : StableOk codec st ∧
      LeaderHonestNodes st.nodes ∧
      (AbstractRelayedVote.computeSend
        (ProofBuilder.interpretNodes interpretNode codec cparams st)).isSome =
          true ∧
      (AbstractRelayedVote.UnanimousSend
        (ProofBuilder.interpretNodes interpretNode codec cparams st)
        (AbstractRelayedVote.computeSend
          (ProofBuilder.interpretNodes interpretNode codec cparams st)) ∨
        LeaderHoldsNodes st.nodes) := by
            assumption
  simp only [Option.get!_some]
  have hdvall : ∀ i, i < st.nodes.length → st.nodes[i]!.isSome = true →
      st.nodes[i]!.get!.vproof.isSome = true := by
    intro i hi his
    rcases huna with hu | hlh'
    · exact hA.1 i ⟨hi, his⟩
        (stepsSendAll codec cparams st hst.2.1 hsend hu i hi his).2
    · exact hlh'.2.2 i hi his
  have hiss := next_is_some crypto (addr := addr) codec st tr
  have hlen := next_length crypto (addr := addr) codec st tr
  apply stepsMaxLe
  intro x hx
  simp only [honestDeadlineSet, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range] at hx
  obtain ⟨dest, ⟨hd', hds'⟩, rfl⟩ := hx
  have hd : dest < st.nodes.length := by rw [← hlen]; exact hd'
  have hds : st.nodes[dest]!.isSome = true := by rw [← hiss]; exact hds'
  have hle := stepsRelayDecreases crypto (addr := addr) codec cparams st tr h1 h2 hinv' hst
    hst'.2.2.1 hst'.2.2.2 hA.1 hnr hdvall hlh
    hsend huna dest hd hds hpls
  simp only at hle
  refine le_trans hle (stepsLeMax _ _ ?_)
  simp only [honestDeadlineSet, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range]
  exact ⟨dest, ⟨hd, hds⟩, rfl⟩

def ExCAgree (nodes : List (Option SNode))
    (P P' : Finset EnumeratedNetwork.MessageEvent) : Prop :=
  ∀ e : EnumeratedNetwork.MessageEvent, e.dest < nodes.length →
    nodes[e.dest]!.isSome = true → (e ∈ P ↔ e ∈ P')

theorem exCVotesEq (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (nodes : List (Option SNode)) (P P' : Finset EnumeratedNetwork.MessageEvent)
    (hag : ExCAgree nodes P P') (d s : Nat) (hd : d < nodes.length)
    (hds : nodes[d]!.isSome = true) :
    pendingVotesBetween codec P d s = pendingVotesBetween codec P' d s ∧
    pendingRetriesBetween codec P d s = pendingRetriesBetween codec P' d s ∧
    pendingCertificatesBetween codec P d s =
      pendingCertificatesBetween codec P' d s := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    ext e
    simp only [pendingVotesBetween, pendingRetriesBetween,
      pendingCertificatesBetween, Finset.mem_filter]
    constructor
    · rintro ⟨h, h2⟩; exact
          ⟨(hag e (by rw [h2.2.1]; exact hd) (by rw [h2.2.1]; exact hds)).1 h,
          h2⟩
    · rintro ⟨h, h2⟩; exact
          ⟨(hag e (by rw [h2.2.1]; exact hd) (by rw [h2.2.1]; exact hds)).2 h,
          h2⟩

theorem exCLiveEq (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (nodes : List (Option SNode)) (P P' : Finset EnumeratedNetwork.MessageEvent)
    (hag : ExCAgree nodes P P') : AllHonestNodesTransmissionLive codec nodes P ↔
      AllHonestNodesTransmissionLive codec nodes P' := by
  have key : ∀ s d, TransmissionLive codec nodes P s d ↔
      TransmissionLive codec nodes P' s d := by
    intro s d
    simp only [TransmissionLive]
    constructor
    · intro h hh
      have e1 := exCVotesEq codec nodes P P' hag d s hh.2.2.1 hh.2.2.2.1
      have e2 := (exCVotesEq codec nodes P P' hag s d hh.1 hh.2.1).2.1
      rw [← e1.1, ← e1.2.2, ← e2]; exact h hh
    · intro h hh
      have e1 := exCVotesEq codec nodes P P' hag d s hh.2.2.1 hh.2.2.2.1
      have e2 := (exCVotesEq codec nodes P P' hag s d hh.1 hh.2.1).2.1
      rw [e1.1, e1.2.2, e2]; exact h hh
  have keyR : ∀ l d, RelayLive codec nodes P l d ↔
      RelayLive codec nodes P' l d := by
    intro l d
    simp only [RelayLive]
    constructor
    · intro h hh
      have e1 := (exCVotesEq codec nodes P P' hag d l hh.2.2.1 hh.2.2.2.1).2.2
      have e2 := (exCVotesEq codec nodes P P' hag l d hh.1 hh.2.1).2.1
      rw [← e1, ← e2]; exact h hh
    · intro h hh
      have e1 := (exCVotesEq codec nodes P P' hag d l hh.2.2.1 hh.2.2.2.1).2.2
      have e2 := (exCVotesEq codec nodes P P' hag l d hh.1 hh.2.1).2.1
      rw [e1, e2]; exact h hh
  simp only [AllHonestNodesTransmissionLive]
  exact ⟨fun h => ⟨fun s => (key _ _).1 (h.1 s), fun d => (keyR _ _).1 (h.2 d)⟩,
    fun h => ⟨fun s => (key _ _).2 (h.1 s), fun d => (keyR _ _).2 (h.2 d)⟩⟩

theorem exCDeadlineSetEq (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (delay : Nat) (nodes : List (Option SNode))
    (P P' : Finset EnumeratedNetwork.MessageEvent) (hag : ExCAgree nodes P P')
    (hlh : LeaderHonestNodes nodes) : honestDeadlineSet codec delay P nodes =
      honestDeadlineSet codec delay P' nodes := by
  obtain ⟨hll, hls⟩ := hlh
  have hb : ∀ d s, d < nodes.length → nodes[d]!.isSome = true →
      s < nodes.length → nodes[s]!.isSome = true →
      honestDeadlineBetween codec delay P nodes d s =
        honestDeadlineBetween codec delay P' nodes d s := by
    intro d s hd hds hs hss
    have e1 := exCVotesEq codec nodes P P' hag d s hd hds
    have e2 := exCVotesEq codec nodes P P' hag s d hs hss
    simp only [honestDeadlineBetween, firstPendingVoteBetween,
      firstPendingRetryBetween, firstPendingCertificateBetween, e1.1, e1.2.2,
      e2.2.1]
  have hv : voteDeadlineSet codec delay P nodes =
      voteDeadlineSet codec delay P' nodes := by
    simp only [voteDeadlineSet]
    apply Finset.image_congr
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
    exact hb _ _ hll hls hx.1 hx.2
  simp only [honestDeadlineSet]
  apply Finset.image_congr
  intro d hd
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hd
  have e3 := exCVotesEq codec nodes P P' hag d (interpretLeader nodes) hd.1 hd.2
  have e4 := exCVotesEq codec nodes P P' hag (interpretLeader nodes) d hll hls
  simp only [honestRelayDeadline, firstPendingCertificateBetween,
    firstPendingRetryBetween, hv, e3.2.2, e4.2.1]

theorem exCInterpNodesEq (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st st' : RelayedNetwork.State)
    (h : st'.nodes = st.nodes) (hs : st'.sched.signed = st.sched.signed) :
    ProofBuilder.interpretNodes interpretNode codec cparams st' =
      ProofBuilder.interpretNodes interpretNode codec cparams st := by
  rcases st with ⟨s, n⟩; rcases st' with ⟨s', n'⟩
  simp only at h hs; subst h
  simp only [ProofBuilder.interpretNodes, interpretNode,
    interpretNodeHelper, sendOf, RetiredOf, signedBy, hs]

theorem exCPendingVotesEq
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st st' : RelayedNetwork.State) (hn : st'.nodes = st.nodes)
    (hag : ExCAgree st.nodes st.sched.pendingm st'.sched.pendingm) :
    PendingVotesInvar codec st' ↔ PendingVotesInvar codec st := by
  have key : ∀ evt, PendingVoteInvar codec st' evt ↔
      PendingVoteInvar codec st evt := by
    intro evt
    simp only [PendingVoteInvar, hn]
    constructor
    · rintro h ⟨hin, a, b, c, d, e⟩; exact h
          ⟨(hag evt c d).1 hin, a, b, c, d, e⟩
    · rintro h ⟨hin, a, b, c, d, e⟩; exact h
          ⟨(hag evt c d).2 hin, a, b, c, d, e⟩
  exact ⟨fun h evt => (key evt).1 (h evt), fun h evt => (key evt).2 (h evt)⟩

theorem exCPendingCertificatesEq
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st st' : RelayedNetwork.State) (hn : st'.nodes = st.nodes)
    (hag : ExCAgree st.nodes st.sched.pendingm st'.sched.pendingm) :
    PendingCertificatesInvar codec st' ↔ PendingCertificatesInvar codec st := by
  have key : ∀ evt, PendingCertificateInvar codec st' evt ↔
      PendingCertificateInvar codec st evt := by
    intro evt
    simp only [PendingCertificateInvar, hn]
    constructor
    · rintro h ⟨hin, a, b, c, d, e⟩; exact h
          ⟨(hag evt c d).1 hin, a, b, c, d, e⟩
    · rintro h ⟨hin, a, b, c, d, e⟩; exact h
          ⟨(hag evt c d).2 hin, a, b, c, d, e⟩
  exact ⟨fun h evt => (key evt).1 (h evt), fun h evt => (key evt).2 (h evt)⟩

theorem exCExtraEq (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st st' : RelayedNetwork.State)
    (hn : st'.nodes = st.nodes) (hd : st'.sched.delay = st.sched.delay)
    (hs : st'.sched.signed = st.sched.signed)
    (hag : ExCAgree st.nodes st.sched.pendingm st'.sched.pendingm) :
    interpretExtra codec cparams st' = interpretExtra codec cparams st := by
  have hl := exCLiveEq codec st.nodes _ _ hag
  have hset := exCDeadlineSetEq codec st.sched.delay st.nodes _ _ hag
  have hin := exCInterpNodesEq codec cparams st st' hn hs
  have hpv := exCPendingVotesEq codec st st' hn hag
  have hpc := exCPendingCertificatesEq codec st st' hn hag
  have hso : StableOk codec st' ↔ StableOk codec st := by
    simp only [StableOk, SignedEnvelopesInvar, SignedEnvelopeInvar, hn, hs]
    rw [hl, hpv, hpc]
  have hsv : SignedVotesInvar codec st' ↔ SignedVotesInvar codec st := by
    simp only [SignedVotesInvar, SignedVoteInvar, hn, hs]
  have hctx : CtxOk codec st' ↔ CtxOk codec st := by
    simp only [CtxOk, hsv, RetiredReset, RetiredResetAt, RetiredOf,
        signedBy, hn, hs]
  by_cases hlh : LeaderHonestNodes st.nodes
  · simp only [interpretExtra, interpretPrivate, interpretDeadline, hn, hd, hs,
      hin, hset hlh, hso, hctx, hsv]
  · simp only [interpretExtra, interpretPrivate, interpretDeadline, hn, hd, hs,
      hin, hso, hctx, hsv, hlh, false_and, and_false, ↓reduceIte]

theorem exCAgreeRefl (nodes : List (Option SNode))
    (P : Finset EnumeratedNetwork.MessageEvent) :
    ExCAgree nodes P P := fun _ _ _ => Iff.rfl

theorem exCQuietStep {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h : match tr with
      | .local_ dest _ _ =>
          ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
      | .global _ => True) :
    let st' := EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr
    st'.nodes = st.nodes ∧ st'.sched.delay = st.sched.delay ∧
      st'.sched.signed = st.sched.signed ∧
        ExCAgree st.nodes st.sched.pendingm st'.sched.pendingm := by
  intro st'
  rcases nextState_step crypto (addr := addr) codec st
      tr with ⟨hn, hs⟩ | ⟨dest, ctx, l, rfl, hd, hds, -, -⟩
  · refine ⟨hn, ?_⟩
    rcases tr with g | ⟨dest, ctx, l⟩
    · cases g <;> simp only [st', hs] <;> (try split_ifs) <;>
        (refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl | exact exCAgreeRefl _ _)
    · cases l with
      | interrupt => simp only [st', hs];
                                  (refine ⟨?_, ?_, ?_⟩ <;> first
                                    | trivial | rfl | exact exCAgreeRefl _ _)
      | timeout t =>
        simp only [st', hs, EnumeratedNetwork.schedHandle]
        split_ifs <;>
            (refine ⟨?_, ?_, ?_⟩ <;>
              first | trivial | rfl | exact exCAgreeRefl _ _)
      | message created src msg presigs =>
        simp only [st', hs, EnumeratedNetwork.schedHandle]
        refine ⟨by trivial, by trivial, fun e he hes => ?_⟩
        simp only [Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · intro hm; refine ⟨hm, ?_⟩
          rintro rfl
          exact h ⟨he, hes⟩
        · exact fun h => h.1
  · exact absurd ⟨hd, hds⟩ h

theorem exCHandleRetryReply {Env : Type}
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Env RelayedVoteAPI.Context LazySignature)
    (emsg : Runtime.Message) (esigs : List LazySignature)
    (src : NodeID) (data : Runtime.Message) (pf : Option ViewProof)
    (hevt : rt.evt = .message emsg esigs) (hr : rt.ctx.retire () = false)
    (hdec : codec.dec emsg = some (.vote src data pf))
    (hnv : src ∉ node.votes) (hsz : src < node.params.size)
    (hlen : esigs.length = 1) (hvp : node.vproof = none)
    (hlead : RelayedVoteImplementation.isLeader node = true) :
    RelayedVoteImplementation.handleHelper codec node rt =
      (node, rt.sys.transmit rt.env src (codec.enc (.retry node.params.id))
          []) := by
  rw [stepsHandleActive codec node rt hr]
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at hevt
  subst hevt
  have hsz' : ¬ src ≥ node.params.size := Nat.not_le.mpr hsz
  simp [RelayedVoteImplementation.handleActive, hdec, hnv, hsz', hlen, hvp,
    hlead]

theorem exCNoProofVote {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State SNode)
    (dest : Nat) (ctx : RelayedVoteAPI.Context) (created : Nat) (s : Nat)
    (msg : Runtime.Message) (presigs : List (Runtime.Message × Nonce))
    (e : EnumeratedNetwork.MessageEvent)
    (h1 : Codec.Invertible codec) (h2 : NodesInvar crypto addr codec st)
    (h3 : PendingMessagesInvar codec st) (hpv : PendingVotesInvar codec st)
    (hr : ctx.retire () = false)
    (he : e ∈ pendingVotesBetween codec st.sched.pendingm dest s)
    (hee : e =
        ⟨created, dest, s, msg, EnumeratedNetwork.presigsMessages presigs⟩)
    (hd : dest < st.nodes.length) (hds : st.nodes[dest]!.isSome = true)
    (hdv : st.nodes[dest]!.get!.vproof = none)
    (hs : s < st.nodes.length) (hss : st.nodes[s]!.isSome = true)
    (hssend : st.nodes[s]!.get!.send.isSome = true)
    (hnv : s ∉ st.nodes[dest]!.get!.votes)
    (hnc : st.nodes[dest]!.get!.cert.isSome = false)
    (hstable : st.sched.stable = true)
    (hvc : st.nodes[s]!.get!.vproof.isSome = true →
      (ctx.unseal_ st.nodes[s]!.get!.vproof.get!.1 ()).isSome = true)
    (hlead : dest = interpretLeader st.nodes) :
    let st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st
      (.local_ dest ctx (.message created s msg presigs))
    s ∈ st'.nodes[dest]!.get!.votes ∨
      (pendingRetriesBetween codec st'.sched.pendingm s dest).card > 0 := by
  intro st'
  have he' := he
  simp only [pendingVotesBetween, Finset.mem_filter] at he'
  obtain ⟨hin, hes, hed, hdec, hvote⟩ := he'
  have hsrcinv := h2 s ⟨hs, hss⟩
  have hdinv := h2 dest ⟨hd, hds⟩
  obtain ⟨-, hmsgeq, hsigs⟩ := hpv e ⟨hin, by rw [hes]; exact hs, by rw [hes];
                                                                      exact hss,
    by rw [hed]; exact hd, by rw [hed]; exact hds, hdec⟩ hvote
  rw [hes] at hmsgeq hsigs
  set data := codec.enc (.rawVote st.nodes[s]!.get!.send.get!) with hdata
  have hmsg : msg = e.msg := by rw [hee]
  have hps : EnumeratedNetwork.presigsMessages presigs = e.sigs := by rw [hee]
  have hdecd : codec.dec data = some (.rawVote st.nodes[s]!.get!.send.get!) :=
    stepsInv codec h1 _
  have hok : EnumeratedNetwork.TransitionOk st
      (EnumeratedNetwork.Transition.local_ dest ctx
      (.message created s msg presigs) :
        EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :=
            ⟨hd, hds, trivial⟩
  have hst := stepsNextStateLocal crypto (addr := addr)
    ((RelayedVoteImplementation.program).handle codec) st dest ctx _ hok
  set node := st.nodes[dest]!.get! with hnode
  have hp1 : presigs.length = 1 := by
    rw [← EnumeratedNetwork.presigsMessages_spec, hps, hsigs]; rfl
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hp1
  have hp0 : p.1 = data := by
    simpa [EnumeratedNetwork.presigsMessages, Dafny.Seq.gen, hsigs] using hps
  have hsm : EnumeratedNetwork.signMessages crypto [p] s =
      [crypto.sig (s, data, p.2)] := by
    simp [EnumeratedNetwork.signMessages, Dafny.Seq.gen, hp0]
  have hsz : s < node.params.size := by rw [hdinv.2.1]; exact hs
  have hdecm : ∃ pf, codec.dec msg = some (.vote s data pf) := by
    rcases hmsgeq with hm | ⟨_, hm⟩
    · exact ⟨none, by rw [hmsg, hm]; exact stepsInv codec h1 _⟩
    · exact ⟨_, by rw [hmsg, hm]; exact stepsInv codec h1 _⟩
  obtain ⟨pf, hdecm⟩ := hdecm
  right
  simp only [RelayedVoteImplementation.program,
      RelayedVoteImplementation.handle] at hst
  rw [stepsAtNodes crypto (addr := addr) st node _ _ _ _ (nodeInvar_dir hdinv)
    hdinv.2.1] at hst
  rw [exCHandleRetryReply codec node _ msg _ s data pf rfl hr hdecm hnv hsz
      (by simp [hsm]) hdv
      ((stepsIsLeaderIff crypto (addr := addr) codec st dest node hdinv).2 hlead)] at hst
  simp only [st', RelayedVoteImplementation.program]
  rw [hst]
  have hsl : s < node.params.dir.size := hsz
  simp only [EnumeratedNetwork.nodeProcedures,
    EnumeratedNetwork.nodeTransmit, hsl, ↓reduceIte,
    EnumeratedNetwork.transmit, EnumeratedNetwork.schedTransmit,
    EnumeratedNetwork.schedHandle, hstable, Finset.empty_union,
    EnumeratedNetwork.transmitMessages_address! crypto addr _
      (nodeInvar_dir hdinv).symm hsl]
  apply Finset.card_pos.2
  refine ⟨⟨st.sched.time, s, dest, codec.enc (.retry node.params.id), []⟩, ?_⟩
  simp [pendingRetriesBetween, stepsInv codec h1, hdinv.2.2.1]

section LeaderCert
open RelayedVoteImplementation

theorem dec_enc_of_invertible (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (hc : Codec.Invertible codec) (x : RelayedVoteImplementation.Message) :
    codec.dec (codec.enc x) = some x := by
  have := hc x
  simpa [Codec.invertibleFor] using this

theorem leaderHoldsCert_of (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (hc : Codec.Invertible codec) (st : RelayedNetwork.State)
    (hse : SignedEnvelopesInvar codec st) (hnl : NonLeaderCertSigned codec st)
    (hLl : interpretLeader st.nodes < st.nodes.length)
    (hLs : st.nodes[interpretLeader st.nodes]!.isSome = true)
    (i : NodeID) (hil : i < st.nodes.length) (his : st.nodes[i]!.isSome = true)
    (hci : st.nodes[i]!.get!.cert.isSome = true) :
    st.nodes[interpretLeader st.nodes]!.get!.cert.isSome = true := by
  by_cases hi : i = interpretLeader st.nodes
  · subst hi; exact hci
  obtain ⟨proof, hsg⟩ := hnl hLl hLs i hil his hi hci
  have hnr : ¬ IsRawEnv codec ⟨interpretLeader st.nodes, codec.enc (.certificate
      st.nodes[i]!.get!.cert.get!.1.votedata
      st.nodes[i]!.get!.cert.get!.1.voters proof)⟩ := by
    rintro ⟨v, hv⟩
    have h := congrArg codec.dec hv
    simp only [dec_enc_of_invertible codec hc] at h
    cases h
  exact ((hse _ ⟨hsg, hLl, hLs⟩).2 hnr).2.1

theorem leaderHoldsCert_of_invar {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (hc : Codec.Invertible codec) (st : RelayedNetwork.State)
    (hinv : Invar crypto addr codec cparams st)
    (hse : SignedEnvelopesInvar codec st)
    (hLl : interpretLeader st.nodes < st.nodes.length)
    (hLs : st.nodes[interpretLeader st.nodes]!.isSome = true)
    (i : NodeID) (hil : i < st.nodes.length) (his : st.nodes[i]!.isSome = true)
    (hci : st.nodes[i]!.get!.cert.isSome = true) :
    st.nodes[interpretLeader st.nodes]!.get!.cert.isSome = true :=
  leaderHoldsCert_of codec hc st hse hinv.2.2.2.2.2.2 hLl hLs i hil his hci

end LeaderCert

theorem exCLive {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State SNode)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hspi : SendProofInvar st.nodes) (hpv : PendingVotesInvar codec st)
    (hpc : PendingCertificatesInvar codec st)
    (hse : SignedEnvelopesInvar codec st)
    (hnr : ∀ i ctx l,
        tr = .local_ i ctx l → EnumeratedNetwork.TransitionOk st tr →
        ctx.retire () = false)
    (hlive : AllHonestNodesTransmissionLive codec st.nodes st.sched.pendingm)
    (hmsg : ∀ dest ctx created src msg presigs,
      tr = .local_ dest ctx (.message created src msg presigs) →
      dest < st.nodes.length → st.nodes[dest]!.isSome = true →
      src < st.nodes.length → st.nodes[src]!.isSome = true →
      (st.nodes[src]!.get!.send.isSome = true ∨
        st.nodes[src]!.get!.cert.isSome = true) →
      st.sched.stable = true ∧ (st.nodes[src]!.get!.vproof.isSome = true →
        (ctx.unseal_ st.nodes[src]!.get!.vproof.get!.1 ()).isSome = true))
    (hint : ∀ dest ctx val proof, tr = .local_ dest ctx .interrupt →
      dest < st.nodes.length → st.nodes[dest]!.isSome = true →
      ctx.interrupt () = .send val proof → st.sched.stable = true)
    (hlmsg : ∀ dest ctx created src msg presigs,
      tr = .local_ dest ctx (.message created src msg presigs) →
      dest = interpretLeader st.nodes →
      dest < st.nodes.length → st.nodes[dest]!.isSome = true →
      (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st
          tr).nodes[dest]!.get!.cert.isSome = true →
      st.sched.stable = true)
    (hpls : SchedSigsSigned st.sched) :
    let st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr
    AllHonestNodesTransmissionLive codec st'.nodes st'.sched.pendingm := by
  intro st'
  have hlen : st'.nodes.length = st.nodes.length :=
      next_length crypto (addr := addr) codec st tr
  have hiss := next_is_some crypto (addr := addr) codec st tr
  have hL : interpretLeader st'.nodes = interpretLeader st.nodes :=
    stepsInterpLeaderEq crypto (addr := addr) codec st tr
  have h2' := reachable_invar crypto (addr := addr) codec cparams st tr h1 h2
  obtain ⟨d, hdL'⟩ : ∃ d, interpretLeader st.nodes = d := ⟨_, rfl⟩
  unfold AllHonestNodesTransmissionLive at hlive
  rw [hdL'] at hL hlive hlmsg
  refine ⟨fun s hh => ?_, fun dst hh => ?_⟩
  ·
    rw [hL] at hh ⊢
    obtain ⟨hs', hss', hd', hds', hsend', hvp'⟩ := hh
    have hs : s < st.nodes.length := by rw [← hlen]; exact hs'
    have hd : d < st.nodes.length := by rw [← hlen]; exact hd'
    have hss : st.nodes[s]!.isSome = true := by rw [← hiss]; exact hss'
    have hds : st.nodes[d]!.isSome = true := by rw [← hiss]; exact hds'
    have hdf := stepsNodeFacts crypto (addr := addr) codec st tr d (hnr d)
    by_cases hsend0 : st.nodes[s]!.get!.send.isSome = true
    · have hv0 := hspi s ⟨hs, hss⟩ hsend0
      by_cases hdc : st.nodes[d]!.get!.cert.isSome = true
      · right; right; right; right
        have hce := hdf.2.2.2.2.1 hdc
        simp only [st'] at hce ⊢
        rw [hce]; exact hdc
      have hdc' : st.nodes[d]!.get!.cert.isSome = false := by simpa using hdc
      have hl := hlive.1 s
      rcases hl ⟨hs, hss, hd, hds, hsend0, hv0⟩ with ha | hb | hcc | hc | hcc'
      · obtain ⟨e, he⟩ := Finset.card_pos.1 ha
        have he2 := (Finset.mem_filter.1 he).2
        have hin := (Finset.mem_filter.1 he).1
        by_cases hin' : e ∈ st'.sched.pendingm
        · left
          exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨hin', he2⟩⟩
        by_cases hnv : s ∈ st.nodes[d]!.get!.votes
        · right; right; right; left; exact hdf.1 _ hnv
        have hrem := stepsPendingRemoved crypto (addr := addr) _ st tr e hin hin'
        rcases tr with g | ⟨dest, ctx, l⟩
        · exact hrem.elim
        cases l with
        | message created lsrc msg presigs =>
          simp only at hrem
          have hls : lsrc = s := by have h0 := he2.1; rw [hrem]
                                     at h0; first | exact h0 | exact h0.symm
          have hdd : dest = d := by have h0 := he2.2.1; rw [hrem]
                                     at h0; first | exact h0 | exact h0.symm
          subst hls hdd
          by_cases hdv : st.nodes[dest]!.get!.vproof.isSome = true
          · right; right; right; left
            exact stepsConsumedVote crypto (addr := addr) codec cparams st _ e dest lsrc h1
              (stepsNotRetiringAt st _ hnr dest hd hds) h2 h2' hspi hpv he hin'
                hd hds hdv hs hss hsend0 hnv hdc' hdL'.symm
          · obtain ⟨hstab, hvc⟩ :=
                hmsg dest ctx created lsrc msg presigs rfl hd hds hs hss
                  (Or.inl hsend0)
            have hdv' : st.nodes[dest]!.get!.vproof = none := by simpa using hdv
            rcases exCNoProofVote crypto (addr := addr) codec st dest ctx created lsrc msg
              presigs e h1 h2.1
              h2.2.2.1 hpv (hnr dest ctx _ rfl ⟨hd, hds, trivial⟩) he hrem hd
                hds hdv' hs hss
              hsend0 hnv hdc' hstab hvc hdL'.symm with h | h
            · right; right; right; left; exact h
            · right; left; exact h
        | timeout _ => exact hrem.elim
        | interrupt => exact hrem.elim
      · obtain ⟨r, hr⟩ := Finset.card_pos.1 hb
        have hr2 := (Finset.mem_filter.1 hr).2
        have hin := (Finset.mem_filter.1 hr).1
        by_cases hin' : r ∈ st'.sched.pendingm
        · right; left
          exact Finset.card_pos.2 ⟨r, Finset.mem_filter.2 ⟨hin', hr2⟩⟩
        have hrem := stepsPendingRemoved crypto (addr := addr) _ st tr r hin hin'
        rcases tr with g | ⟨dest, ctx, l⟩
        · exact hrem.elim
        cases l with
        | message created lsrc msg presigs =>
          simp only at hrem
          have hfirst := stepsReceivePendingRetryCore crypto (addr := addr) codec st
            (.local_ dest ctx (.message created lsrc msg presigs)) r d s h1
            (stepsNotRetiringAt st _ hnr s hs hss) h2.1 h2.2.2.1 hpv hspi hpc
              hr (by
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · have h0 :=
                    hr2.1; rw [hrem] at h0; first | exact h0 | exact h0.symm
              · have h0 :=
                    hr2.2.1; rw [hrem] at h0; first | exact h0 | exact h0.symm
              · rw [hrem]
              · rw [hrem]
              · rw [hrem]) hd hds hs hss hsend0
          rcases hfirst with hf | hf
          · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hf
            left
            exact Finset.card_pos.2
              ⟨e, stepsFirstPendingVoteMem codec _ _ _ _ e he⟩
          · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hf
            right; right; left
            exact Finset.card_pos.2
              ⟨e, stepsFirstPendingCertificateMem codec _ _ _ _ e he⟩
        | timeout _ => exact hrem.elim
        | interrupt => exact hrem.elim
      ·
        obtain ⟨e, he⟩ := Finset.card_pos.1 hcc
        have he2 := (Finset.mem_filter.1 he).2
        have hin := (Finset.mem_filter.1 he).1
        by_cases hin' : e ∈ st'.sched.pendingm
        · right; right; left
          exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨hin', he2⟩⟩
        right; right; right; right
        have hrem := stepsPendingRemoved crypto (addr := addr) _ st tr e hin hin'
        obtain ⟨hsc, hshape, -⟩ := hpc e ⟨hin, by rw [he2.1]; exact hs,
          by rw [he2.1]; exact hss, by rw [he2.2.1]; exact hd,
          by rw [he2.2.1]; exact hds, he2.2.2.1⟩ he2.2.2.2
        rw [he2.1] at hsc hshape
        rcases tr with g | ⟨dest, ctx, l⟩
        · exact hrem.elim
        cases l with
        | message created lsrc msg presigs =>
          simp only at hrem
          have hls : lsrc = s := by have h0 := he2.1; rw [hrem]
                                     at h0; first | exact h0 | exact h0.symm
          have hdd : dest = d := by have h0 := he2.2.1; rw [hrem]
                                     at h0; first | exact h0 | exact h0.symm
          subst hls hdd
          exfalso
          apply hdc
          have hc := leaderHoldsCert_of codec h1 st hse h2.2.2.2.2.2.2
            (by rw [hdL']; exact hd) (by rw [hdL']; exact hds) lsrc hs hss hsc
          rw [hdL'] at hc
          exact hc
        | timeout _ => exact hrem.elim
        | interrupt => exact hrem.elim
      · right; right; right; left; exact hdf.1 _ hc
      · exact absurd hcc' hdc
    ·
      left
      have hsend'0 : st'.nodes[s]!.get!.send.isSome = true := hsend'
      rcases nextNode_at crypto (addr := addr) codec st tr s with h | ⟨ctx, l, htr, -, -, -, h⟩
      · exfalso; rw [h] at hsend'0; exact hsend0 hsend'0
      set rt := stepRt crypto st tr s ctx with hrt
      have hn0 : st.nodes[s]!.get!.send = none := by simpa using hsend0
      have hns : (RelayedVoteImplementation.handleHelper codec
          st.nodes[s]!.get! rt).1.send.isSome = true := by
        rw [h] at hsend'0; simpa using hsend'0
      obtain ⟨hevt, val, proof, hintr, -, -⟩ :=
        handle_new_send codec _ rt hn0 hns
      obtain ⟨-, hsg, he, hctx, hev⟩ := stepRt_facts crypto st tr s ctx
      subst htr
      cases l with
      | message => rw [hev] at hevt; simp
          [EnumeratedNetwork.transitionEvent] at hevt
      | timeout => rw [hev] at hevt; simp
          [EnumeratedNetwork.transitionEvent] at hevt
      | interrupt =>
        rw [hctx] at hintr
        have hstab := hint s ctx val proof rfl hs hss hintr
        have hsinv := h2.1 s ⟨hs, hss⟩
        have hld : RelayedVoteImplementation.leader st.nodes[s]!.get! = d := by
          obtain ⟨hp, hsz, -, -⟩ := hsinv
          simp only [RelayedVoteImplementation.leader, RelayedVoteAPI.leader,
            ← hdL', interpretLeader, AbstractRelayedVote.leaderOf, hsz,
            congrArg RelayedVoteAPI.PublicParameters.leader0 hp,
            congrArg RelayedVoteAPI.PublicParameters.view hp]
        have ht := (stepRt_node crypto (addr := addr) st (.local_ s ctx .interrupt) s ctx
          (nodeInvar_dir hsinv) hsinv.2.1).1
        have hlt := nodeInvar_leader hsinv
        have htx := handle_new_send_tx codec _ rt ht hlt hsg he hn0 hns
        rw [hld] at htx hlt
        rcases nextState_step crypto (addr := addr) codec st
            (.local_ s ctx .interrupt) with ⟨hn, -⟩ |
          ⟨dest, ctx', l', htr', -, -, -, -, hsch⟩
        · exfalso
          have : st'.nodes[s]!.get!.send = st.nodes[s]!.get!.send := by
            simp only [st']; rw [hn]
          rw [this] at hsend'0; exact hsend0 hsend'0
        · simp only [EnumeratedNetwork.Transition.local_.injEq] at htr'
          obtain ⟨rfl, rfl, rfl⟩ := htr'
          apply Finset.card_pos.2
          refine
            ⟨⟨st.sched.time, d, s, codec.enc (.vote st.nodes[s]!.get!.params.id
            (codec.enc (.rawVote (RelayedVoteImplementation.handleHelper codec
              st.nodes[s]!.get! rt).1.send.get!)) none),
            [codec.enc (.rawVote (RelayedVoteImplementation.handleHelper codec
              st.nodes[s]!.get! rt).1.send.get!)]⟩, ?_⟩
          simp only [pendingVotesBetween, Finset.mem_filter, stepsInv codec h1,
            Option.isSome_some, Option.get!_some, and_true]
          simp only [st']
          rw [hsch]
          simp only
              [EnumeratedNetwork.schedTransmit, EnumeratedNetwork.schedHandle,
            hstab, ↓reduceIte,
            Finset.mem_union, EnumeratedNetwork.mem_transmitMessages]
          right
          exact ⟨_, htx, d, EnumeratedNetwork.resolve_address! crypto addr _
            (nodeInvar_dir hsinv).symm hlt, rfl⟩
  ·
    rw [hL] at hh ⊢
    obtain ⟨hd', hds', hdst', hdsts', hlc'⟩ := hh
    have hd : d < st.nodes.length := by rw [← hlen]; exact hd'
    have hds : st.nodes[d]!.isSome = true := by rw [← hiss]; exact hds'
    have hdst : dst < st.nodes.length := by rw [← hlen]; exact hdst'
    have hdsts : st.nodes[dst]!.isSome = true := by rw [← hiss]; exact hdsts'
    have hdf := stepsNodeFacts crypto (addr := addr) codec st tr dst (hnr dst)
    have hlf := stepsNodeFacts crypto (addr := addr) codec st tr d (hnr d)
    by_cases hdc : st.nodes[dst]!.get!.cert.isSome = true
    · right; right
      have hce := hdf.2.2.2.2.1 hdc
      simp only [st'] at hce ⊢
      rw [hce]; exact hdc
    have hdc' : st.nodes[dst]!.get!.cert.isSome = false := by simpa using hdc
    by_cases hlc : st.nodes[d]!.get!.cert.isSome = true
    · rcases hlive.2 dst ⟨hd, hds, hdst, hdsts, hlc⟩ with ha | hb | hc
      · obtain ⟨e, he⟩ := Finset.card_pos.1 ha
        have he2 := (Finset.mem_filter.1 he).2
        have hin := (Finset.mem_filter.1 he).1
        by_cases hin' : e ∈ st'.sched.pendingm
        · left
          exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨hin', he2⟩⟩
        have hrem := stepsPendingRemoved crypto (addr := addr) _ st tr e hin hin'
        rcases tr with g | ⟨dest, ctx, l⟩
        · exact hrem.elim
        cases l with
        | message created lsrc msg presigs =>
          have hrem' := hrem
          simp only at hrem'
          have hls : lsrc = d := by
            have h0 := he2.1; rw [hrem'] at h0; exact h0
          have hdd : dest = dst := by
            have h0 := he2.2.1; rw [hrem'] at h0; exact h0
          have hvc := (hmsg dest ctx created lsrc msg presigs rfl
            (by rw [hdd]; exact hdst) (by rw [hdd]; exact hdsts)
            (by rw [hls]; exact hd) (by rw [hls]; exact hds)
            (Or.inr (by rw [hls]; exact hlc))).2
          rw [hls] at hvc
          have := receive_pending_certificate crypto (addr := addr) codec cparams st _ e dst d
            h1 (stepsNotRetiringAt st _ hnr dst hdst hdsts) h2.1 h2.2.2.1 hpc
            he (fun hm => hin' (Finset.mem_filter.1 hm).1) hdst hdsts hd hds
            hlc hdc' hdL'.symm hvc (Or.inr ⟨hdL'.symm, hpls⟩)
          obtain ⟨hdd', hls', h⟩ := this
          subst hdd' hls'
          rcases h with h | h
          · right; right; exact h
          · right; left; exact h
        | _ => exact hrem.elim
      · obtain ⟨r, hr⟩ := Finset.card_pos.1 hb
        have hr2 := (Finset.mem_filter.1 hr).2
        have hin := (Finset.mem_filter.1 hr).1
        by_cases hin' : r ∈ st'.sched.pendingm
        · right; left
          exact Finset.card_pos.2 ⟨r, Finset.mem_filter.2 ⟨hin', hr2⟩⟩
        have hf := receive_pending_retry_cert crypto (addr := addr) codec cparams st tr r dst d
          h1 (stepsNotRetiringAt st tr hnr d hd hds) h2.1 h2.2.2.1 hpc hr
          (fun hm => hin' (Finset.mem_filter.1 hm).1) hdst hdsts hd hds hlc
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hf
        left
        exact Finset.card_pos.2
          ⟨e, stepsFirstPendingCertificateMem codec _ _ _ _ e he⟩
      · exact absurd hc hdc
    ·
      have hlc0 : st.nodes[d]!.get!.cert = none := by simpa using hlc
      rcases nextNode_at crypto (addr := addr) codec st tr
          d with h | ⟨ctx, l, htr, -, -, hok, h⟩
      · exfalso; have : st'.nodes[d]! = st.nodes[d]! := h
        rw [this] at hlc'; exact hlc hlc'
      have hr : ctx.retire () = false := hnr d ctx l htr hok
      set rt := stepRt crypto st tr d ctx with hrt
      have hlc'' : (RelayedVoteImplementation.handleHelper codec
          st.nodes[d]!.get! rt).1.cert.isSome = true := by
        have : st'.nodes[d]! = _ := h
        rw [this] at hlc'; simpa using hlc'
      obtain ⟨-, -, -, hctx, hev⟩ := stepRt_facts crypto st tr d ctx
      rcases handle_votes codec _ rt (by rw [hctx]; exact hr) with
        ⟨-, -, hce⟩ |
        ⟨emsg, esigs, vs, data, proof, val, hevt, hdm, -⟩ |
        ⟨emsg, esigs, vd, vvs, proof, val, hevt, hdm, -⟩
      · rw [hce, hlc0] at hlc''; simp at hlc''
      ·
        left
        subst htr
        cases l with
        | message created src msg presigs =>
          have hmm : msg = emsg := by
            rw [hev] at hevt; simp [EnumeratedNetwork.transitionEvent] at hevt
            exact hevt.1
          subst hmm
          have hstab := hlmsg d ctx created src msg presigs rfl rfl hd hds
            (by simpa [st'] using hlc')
          exact (stepsCertBroadcastPending crypto (addr := addr) codec st _ h1 h2.1 d hd hds
            hlc0 (by simpa [st'] using hlc') hstab
            (show d = d ∧ _ from ⟨rfl, _, _, _, hdm⟩) dst hdst).2
        | timeout _ => rw [hev] at hevt; simp
            [EnumeratedNetwork.transitionEvent] at hevt
        | interrupt => rw [hev] at hevt; simp
            [EnumeratedNetwork.transitionEvent] at hevt
      ·
        left
        subst htr
        cases l with
        | message created src msg presigs =>
          have hstab := hlmsg d ctx created src msg presigs rfl rfl hd hds
            (by simpa [st'] using hlc')
          have := stepsLeaderCertRelayPending crypto (addr := addr) codec st _ h1 h2.1 hnr
            (by rw [hdL']; exact hd) (by rw [hdL']; exact hds)
            (by rw [hdL']; exact hlc0) (by rw [hdL']; simpa [st'] using hlc')
            hstab dst hdst
          rw [hdL'] at this
          exact this
        | timeout _ => rw [hev] at hevt; simp
            [EnumeratedNetwork.transitionEvent] at hevt
        | interrupt => rw [hev] at hevt; simp
            [EnumeratedNetwork.transitionEvent] at hevt

theorem exCNextLocal {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (dest : Nat) (ctx : RelayedVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    let tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce :=
      .local_ dest ctx l
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition RelayedVoteAPI.Context Nonce
        (AbstractRelayedVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }
    (ProofBuilder.next AbstractRelayedVote.TickOk
        (AbstractRelayedVote.nextBase (validator crypto codec) crypto codec)
        (AbstractRelayedVote.nextNode (validator crypto codec) crypto codec)
          ast atr).extra =
      AbstractRelayedVote.nextBaseHelper (validator crypto codec)
        crypto codec ast
        { base := tr, abs := interpretTransition crypto addr codec
            cparams st tr } := by
  intro tr ast ftr atr
  have hf : ftr = tr := by simp [ftr, tr, NetworkAbstraction.filterTransition]
  simp only [ProofBuilder.next, atr, hf, tr]
  simp only [Bool.false_eq_true, false_and, ↓reduceIte]
  rfl

theorem exCNextGlobal {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (g : EnumeratedNetwork.GlobalTransition) :
    let tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context
        Nonce := .global g
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition RelayedVoteAPI.Context Nonce
        (AbstractRelayedVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }
    (ProofBuilder.next AbstractRelayedVote.TickOk
        (AbstractRelayedVote.nextBase (validator crypto codec) crypto codec)
        (AbstractRelayedVote.nextNode (validator crypto codec) crypto codec)
          ast atr).extra = ast.extra := by
  intro tr ast ftr atr
  obtain ⟨g', hg⟩ : ∃ g', ftr = .global g' := by
    simp only [ftr, tr, NetworkAbstraction.filterTransition]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  simp only [ProofBuilder.next, atr, hg]
  cases g' <;> simp only <;> (try split_ifs) <;> rfl

theorem exCInterpFields (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State)
    (i : Nat) (hi : i < st.nodes.length) (his : st.nodes[i]!.isSome = true) :
    i < (ProofBuilder.interpretNodes interpretNode codec cparams st).length ∧
    (ProofBuilder.interpretNodes interpretNode codec cparams st)[i]!.isSome =
      true ∧
    (ProofBuilder.interpretNodes interpretNode codec cparams st)[i]!.get!.send =
      sendOf codec st i st.nodes[i]!.get! ∧
    (ProofBuilder.interpretNodes interpretNode codec cparams
      st)[i]!.get!.vproof = st.nodes[i]!.get!.vproof := by
  refine ⟨by rw [interp_nodes_length]; exact hi, by rw [(interp_nodesAt codec
                                                     cparams st i).1]; exact
                                                     his,
    ?_, ?_⟩
  · rw [(interp_nodesAt codec cparams st i).2 his]; rfl
  · rw [(interp_nodesAt codec cparams st i).2 his]; rfl

theorem exCPerturb {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (dest : Nat) (ctx : RelayedVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractRelayedVote.ExtraTransition Private)
    (hd : dest < st.nodes.length) (hds : st.nodes[dest]!.isSome = true) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    ((∃ created src msg presigs, l = .message created src msg presigs ∧
        src < st.nodes.length ∧
        st.nodes[src]!.isSome = true ∧
        (st.nodes[src]!.get!.send.isSome = true ∨
          st.nodes[src]!.get!.cert.isSome = true)) ∨
      (l = .interrupt ∧ ∃ v p, ctx.interrupt () = .send v p) ∨
      (∃ created src msg presigs, l = .message created src msg presigs ∧
        dest = interpretLeader st.nodes ∧
        ∀ n, HonestNode (AbstractRelayedVote.nextNodes (validator crypto codec)
          crypto codec ast { base := .local_ dest ctx l, abs := abs }) dest n →
          n.recv.isSome = true)) →
    AbstractRelayedVote.PerturbProtocolStable (validator crypto codec) crypto
      codec ast { base := .local_ dest ctx l, abs := abs } := by
  intro ast h
  have hdf := exCInterpFields codec cparams st dest hd hds
  simp only [ast, ProofBuilder.interpretStateExtra,
      AbstractRelayedVote.perturbProtocolStable_iff]
  refine ⟨hdf.1, hdf.2.1, ?_⟩
  rcases h with ⟨created, src, msg, presigs, rfl, hs, hss, hsend⟩
                 | ⟨rfl, v, p, hp⟩ | ⟨created, src, msg, presigs, rfl, hdl, hrecv⟩
  · left
    have hsf := exCInterpFields codec cparams st src hs hss
    refine ⟨hsf.1, hsf.2.1, ?_⟩
    rcases hsend with hsend | hcert
    · exact Or.inl (by rw [hsf.2.2.1]; unfold sendOf; rw
                     [ite_eq_left hsend]; exact hsend)
    · right
      rw [stepsInterpAt _ _ _ _ hs]
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hss
      rw [hn] at hcert ⊢
      simp only [Option.get!_some] at hcert
      simp [interpretNodeHelper, hcert]
  · right; left
    refine ⟨trivial, ?_⟩
    rw [hp]; trivial
  · right; right
    refine ⟨trivial, ?_, hrecv⟩
    rw [hdl]
    simp only [interpretLeader, interpretExtra, interp_nodes_length]

theorem exCRecvInterp (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (d : Nat)
    (hds : st.nodes[d]!.isSome = true)
    (hcert : st.nodes[d]!.get!.cert.isSome = true) :
    ∀ n, HonestNode (ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st).nodes d n → n.recv.isSome = true := by
  intro n hn
  have h1 := honestNode_iff_getElem!.1 hn
  have h2 := (interp_nodesAt codec cparams st d).2 hds
  simp only [ProofBuilder.interpretStateExtra] at h1
  rw [h1, Option.get!_some] at h2
  rw [h2]
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hds
  rw [hm] at hcert ⊢
  simp only [Option.get!_some] at hcert
  simp [interpretNodeHelper, hcert]

theorem unreached_stepStable {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : ¬ (match tr with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)) :
    let st' := EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr
    st'.nodes = st.nodes ∧
    st'.sched.signed = st.sched.signed ∧
    (SignedEnvelopesInvar codec st' ↔ SignedEnvelopesInvar codec st) ∧
    (PendingVotesInvar codec st' ↔ PendingVotesInvar codec st) ∧
    (SignedVotesInvar codec st' ↔ SignedVotesInvar codec st) ∧
    (RetiredReset codec st' ↔ RetiredReset codec st) := by
  intro st'
  obtain ⟨hn, -, hs, hag⟩ := exCQuietStep crypto (addr := addr) codec st tr (by
    cases tr with
    | global g => trivial
    | local_ dest ctx l => exact h1)
  refine ⟨hn, hs, ?_, exCPendingVotesEq codec st st' hn hag, ?_, ?_⟩
  · simp only [st', SignedEnvelopesInvar, SignedEnvelopeInvar, hn, hs]
  · simp only [st', SignedVotesInvar, SignedVoteInvar, hn, hs]
  · simp only [st', RetiredReset, RetiredResetAt, RetiredOf, signedBy, hn, hs]

def AllVotersVerified {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (cert : RelayedVoteImplementation.Certificate) : Prop :=
  let honest := EnumeratedNetwork.honestNodes st.nodes
  let verify := EnumeratedNetwork.verify crypto honest st.sched.signed
  ∀ i : Nat, i < cert.voters.length →
    verify cert.voters[i]!.1 cert.votedata cert.voters[i]!.2 () = true

theorem ndDCountAnd (a b : Partition.T) (h : a.length = b.length) :
    Partition.count a + Partition.count b ≤
      Partition.count (Partition.and_ a b) + a.length := by
  rw [Partition.and_eq h]
  induction a generalizing b with
  | nil => simp [Partition.count_nil]; cases b <;>
            simp_all [Partition.count_nil]
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      have := ih b (by simpa using h)
      simp only [List.zipWith_cons_cons, Partition.count_cons, List.length_cons]
      cases x <;> cases y <;> simp <;> omega

theorem ndDHonestVoter {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (cert : RelayedVoteImplementation.Certificate) (h1 : Codec.Invertible codec)
    (h2 : Invar crypto addr codec cparams st) (hsv : SignedVotesInvar codec st)
    (h4 : AllVotersVerified crypto st cert) (i : Nat) (hi : i < st.nodes.length)
    (hs : st.nodes[i]!.isSome = true)
    (hv : i ∈ RelayedVoteImplementation.voterIDs cert.voters)
    (hrv : ∃ v, codec.dec cert.votedata = some (.rawVote v)) :
    (sendOf codec st i st.nodes[i]!.get!).isSome = true ∧
    codec.dec cert.votedata =
      some (.rawVote (sendOf codec st i st.nodes[i]!.get!).get!) := by
  simp only [RelayedVoteImplementation.voterIDs, Dafny.Set.mem_ofFn] at hv
  obtain ⟨k, hk, hki⟩ := hv
  have hver := h4 k hk
  simp only [EnumeratedNetwork.verify, decide_eq_true_eq, hki] at hver
  have hhon : (EnumeratedNetwork.honestNodes st.nodes)[i]! = true := by
    rw [← convert_seqHonest st.nodes i hi, stepsSeqHonestAt st.nodes i hi, hs]
  have hmem := hver.2 ⟨by simpa [EnumeratedNetwork.honestNodes] using hi, hhon⟩
  have hraw : IsRawEnv codec ⟨i, cert.votedata⟩ := by
    obtain ⟨v, hv⟩ := hrv
    obtain ⟨-, -, d3⟩ := h2.2.1 ⟨i, cert.votedata⟩ ⟨hmem, hi, hs⟩
    exact ⟨v, by simpa [hv] using d3⟩
  obtain ⟨hsend, hmsg⟩ :=
    signed_sendOf crypto (addr := addr) codec st ⟨i, cert.votedata⟩ h1 h2.1 h2.2.1 hsv
    hmem ⟨hi, hs⟩ hraw
  refine ⟨hsend, ?_⟩
  simp only at hmsg
  rw [hmsg]
  exact stepsInv codec h1 _

theorem ndDSendsAt (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (i : Nat) (hi : i < st.nodes.length) : (AbstractRelayedVote.nodesSends
        (ProofBuilder.interpretNodes interpretNode codec cparams st))[i]! =
      if st.nodes[i]!.isSome =
        true then sendOf codec st i st.nodes[i]!.get! else none := by
  rw [nodesSends_at _ i (by rw [interp_nodes_length]; exact hi)]
  have h := interp_nodesAt codec cparams st i
  rw [h.1]
  split
  · rename_i hs; rw [h.2 hs]; rfl
  · rfl

theorem ndDSeqHonestInterp
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature)) :
    AbstractRelayedVote.seqHonest
      (ProofBuilder.interpretNodes interpretNode codec cparams st)
      = AbstractRelayedVote.seqHonest st.nodes := by
  have hl := interp_nodes_length codec cparams st
  apply List.ext_getElem
  · simp [AbstractRelayedVote.seqHonest, EnumeratedNetwork.honestNodes, hl]
  · intro i h h'
    have hi : i < st.nodes.length := by
      simpa [AbstractRelayedVote.seqHonest,
          EnumeratedNetwork.honestNodes] using h'
    have := (interp_nodesAt codec cparams st i).1
    rw [getElem!_pos _ i (by omega), getElem!_pos _ i hi] at this
    simpa [AbstractRelayedVote.seqHonest,
        EnumeratedNetwork.honestNodes] using this

theorem certificate_matches_global_send {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (cert : RelayedVoteImplementation.Certificate)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hsv : SignedVotesInvar codec st) (h3 : Quorum.supermajority st.nodes.length
      (Partition.count (voterPartition st.nodes.length cert.voters)) = true)
    (h4 : AllVotersVerified crypto st cert)
    (hrv : ∃ v, codec.dec cert.votedata = some (.rawVote v)) :
    (codec.dec cert.votedata).isSome = true ∧ (match
        (codec.dec cert.votedata).get! with | .rawVote .. =>
                                             True | _ => False) ∧
    (let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st;
      (AbstractRelayedVote.computeSend ast.nodes).isSome = true) ∧
    (let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st; (match
        (codec.dec cert.votedata).get! with | .rawVote val =>
                                             val | _ => default) =
        (AbstractRelayedVote.computeSend ast.nodes).get!) := by
  set n := st.nodes.length with hn
  set hpart := AbstractRelayedVote.seqHonest st.nodes with hhpart
  set vpart := voterPartition n cert.voters with hvpart
  have hlh : hpart.length = n := by
    simp [hhpart, AbstractRelayedVote.seqHonest,
        EnumeratedNetwork.honestNodes, hn]
  have hlv : vpart.length = n := by simp [hvpart, voterPartition]
  have hlh' : (AbstractRelayedVote.seqHonest st.nodes).length = n := hlh
  have hlv' : (voterPartition n cert.voters).length = n := hlv
  have hcnt := ndDCountAnd hpart vpart (by omega)
  have hsh := h2.2.2.2
  simp only [Quorum.supermajority, decide_eq_true_eq] at h3 hsh
  rw [← hhpart, ← hn] at hsh
  set hvp := Partition.and_ hpart vpart with hhvp
  have hlhv : hvp.length =
      n := by rw [(Partition.and_spec hpart vpart).1 (by omega)]; exact hlh
  have hboth : ∀ i (hi : i < hvp.length), hvp[i] = true →
      i < n ∧ st.nodes[i]!.isSome = true ∧
        (sendOf codec st i st.nodes[i]!.get!).isSome = true ∧
      codec.dec cert.votedata =
        some (.rawVote (sendOf codec st i st.nodes[i]!.get!).get!) := by
    intro i hi hb
    simp
      only [hhvp, Partition.and_eq (show hpart.length = vpart.length by omega),
      List.getElem_zipWith, Bool.and_eq_true] at hb
    have hin : i < n := by omega
    have hs : st.nodes[i]!.isSome = true := by
      rw [← stepsSeqHonestAt st.nodes i hin, getElem!_pos _ i (by omega)]; exact
          hb.1
    have hv : i ∈ RelayedVoteImplementation.voterIDs cert.voters := by
      have := stepsVoterPartitionAt n cert.voters i hin
      rw [getElem!_pos _ i (by omega)] at this
      have h' := hb.2
      simp only [hvpart] at h'
      rw [this] at h'
      simpa using h'
    exact ⟨hin, hs, ndDHonestVoter crypto (addr := addr) codec cparams st cert h1 h2 hsv
        h4 i hin hs hv hrv⟩
  have hpos : Partition.count hvp > 0 := by omega
  obtain ⟨id0, hid0, hb0⟩ := (Partition.count1 hvp).1 hpos
  obtain ⟨hid0n, hs0, hsend0, hdec0⟩ := hboth id0 hid0 hb0
  set val := (sendOf codec st id0 st.nodes[id0]!.get!).get! with hval
  set ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
    interpretNode st
    with hast
  have hastn :
      ast.nodes = ProofBuilder.interpretNodes interpretNode codec cparams st :=
      rfl
  set asends := AbstractRelayedVote.nodesSends ast.nodes with hasends
  have hlas : asends.length = n := by
    simp [hasends, AbstractRelayedVote.nodesSends, hastn,
        interp_nodes_length, hn]
  have hsendsAt : ∀ i, i < n → asends[i]! =
      if st.nodes[i]!.isSome =
        true then (sendOf codec st i st.nodes[i]!.get!) else none := by
    intro i hi; rw [hasends, hastn]; exact ndDSendsAt codec cparams st i hi
  have hs0' : asends[id0]! = some val := by
    rw [hsendsAt id0 hid0n]; simp only [hs0, ↓reduceIte, hval]
    exact (Option.some_get! _ hsend0).symm
  set mtch := SpecLibrary.seqMatch asends asends[id0]! with hmtch
  have hlm : mtch.length = n := by simp [hmtch, SpecLibrary.seqMatch, hlas]
  have hsub : Partition.sub_ hvp mtch = true := by
    rw [Partition.sub_iff]
    refine ⟨by omega, fun i hi hi' hb => ?_⟩
    obtain ⟨hin, hs, hsend, hdec⟩ := hboth i hi hb
    have heq : (sendOf codec st i st.nodes[i]!.get!).get! = val := by
      rw [hdec0] at hdec
      simp only [Option.some.injEq,
          RelayedVoteImplementation.Message.rawVote.injEq] at hdec
      exact hdec.symm
    have key : asends[i]! = asends[id0]! := by
      rw [hsendsAt i hin, hs0', ← heq]; simp only [hs, ↓reduceIte]
      exact (Option.some_get! _ hsend).symm
    rw [getElem!_pos asends i (by omega)] at key
    simpa [hmtch, SpecLibrary.seqMatch] using key
  have hle := Partition.less_eq _ _ hsub
  have hhon : AbstractRelayedVote.seqHonest ast.nodes = hpart := by
    rw [hastn, hhpart]; exact ndDSeqHonestInterp codec cparams st
  have hmaj : Quorum.majority
      (Partition.count (AbstractRelayedVote.seqHonest ast.nodes))
      (Partition.count mtch) = true := by
    rw [hhon]
    simp only [Quorum.majority, decide_eq_true_eq]
    omega
  have hastl : ast.nodes.length = n := by rw [hastn, interp_nodes_length]
  have hhm := establish_honestMajorities_partition _ asends id0
    (by rw [hlas]; exact hid0n) (by rw [hs0']; rfl) hmaj
  have hcs := nodesSends_unique ast.nodes id0 (by rw [hastl]; exact hid0n) hhm
      (by rw [hs0']; rfl)
  rw [← hasends, hs0'] at hcs
  refine ⟨by rw [hdec0]; rfl, by rw [hdec0]; trivial, ?_, ?_⟩
  · show (AbstractRelayedVote.computeSend ast.nodes).isSome = true
    rw [hcs]; rfl
  · show _ = (AbstractRelayedVote.computeSend ast.nodes).get!
    rw [hcs, hdec0]; rfl

theorem ndDVlist {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (h2 : Invar crypto addr codec cparams st) (dest : Nat)
    (hd : dest < st.nodes.length)
    (hs : st.nodes[dest]!.isSome = true) (data : Runtime.Message) :
    let node := st.nodes[dest]!.get!
    let vlist := if h : data ∈ node.voters then node.voters.get data h else []
    Partition.count (voterPartition st.nodes.length vlist) = vlist.length ∧
    RelayedVoteImplementation.voterIDs vlist ⊆ node.votes.keys ∧
    (∀ i : Nat, i < vlist.length →
      EnumeratedNetwork.verify crypto
          (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
        vlist[i]!.1 data
        vlist[i]!.2 () = true ∧ vlist[i]!.1 < st.nodes.length) := by
  intro node vlist
  obtain ⟨_, _, _, _, _, _, _, hcoll, -⟩ := h2.1 dest ⟨hd, hs⟩
  by_cases hm : data ∈ node.voters
  · have hvl : vlist = node.voters.get! data := by
      simp only [vlist, hm, ↓reduceDIte]; exact Dafny.Map.get_eq_get! _ _ hm
    obtain ⟨hsub, hcnt, hvinv⟩ := hcoll data hm
    rw [hvl]
    exact ⟨hcnt, hsub, fun i hi => hvinv i hi⟩
  · have hvl : vlist = [] := by simp only [vlist, hm, ↓reduceDIte]
    rw [hvl]
    refine
        ⟨?_, fun x hx => by simp [RelayedVoteImplementation.voterIDs]
                             at hx, fun i hi => by simp at hi⟩
    rw [voterPartitionCount]; simp [RelayedVoteImplementation.voterIDs]

theorem ndDFutureAllTrueIff (fs : List Future) :
    RuntimeLibrary.futureAllTrue fs () = true ↔
      ∀ i (h : i < fs.length), fs[i] () = true := by
  induction fs with
  | nil => simp [RuntimeLibrary.futureAllTrue, RuntimeLibrary.futureTrue]
  | cons f fs ih =>
    rw [RuntimeLibrary.futureAllTrue]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
    by_cases hf : f () = true
    · simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro h i hi
        cases i with
        | zero => simpa using hf
        | succ j => simpa using h j (by simpa using hi)
      · intro h j hj; exact h (j + 1) (by simp; omega)
    · simp only [hf, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
          false_iff, not_forall]
      exact ⟨0, by simp, by simpa using hf⟩

theorem ndDVerifyAppend (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (verify : Verifier) (n : Nat) (data : Runtime.Message)
    (vlist : List (NodeID × Signature)) (src : NodeID)
    (sig : Signature) (val : ViewValue)
    (hvl : Partition.count (voterPartition n vlist) = vlist.length)
    (hsrcv : src ∉ RelayedVoteImplementation.voterIDs vlist)
    (hinv : ∀ i : Nat, i < vlist.length →
      verify vlist[i]!.1 data vlist[i]!.2 () = true ∧ vlist[i]!.1 < n)
    (hsrc : src < n) (hver : verify src data sig () = true)
    (hsm : Quorum.supermajority n (vlist.length + 1) = true)
    (hv : codec.dec data = some (.rawVote val)) :
    RelayedVoteImplementation.verifyCertificate codec verify n
      { votedata := data, voters := vlist ++ [(src, sig)] } () = some val := by
  have hcnt := increment_voterPartition n vlist src sig hsrcv hsrc
  have hb : Partition.count (voterPartition n (vlist ++ [(src, sig)])) ≤
      (RelayedVoteImplementation.voterIDs (vlist ++ [(src, sig)])).card := by
    rw [voterPartitionCount]
    exact Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2
  have hsm' : Quorum.supermajority n
      (RelayedVoteImplementation.voterIDs (vlist ++ [(src, sig)])).card =
        true := by
    simp only [Quorum.supermajority, decide_eq_true_eq] at hsm ⊢
    omega
  have hids : RelayedVoteImplementation.checkCertificateVoterIDs n
      (vlist ++ [(src, sig)]) = true := by
    apply (checkCertificateVoterIDsIff _ _).2
    intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hil : i < vlist.length
    · rw [getElem!_pos _ i (by simp; omega), List.getElem_append_left hil,
        ← getElem!_pos vlist i hil]
      exact (hinv i hil).2
    · rw [getElem!_pos _ i (by simp; omega),
          List.getElem_append_right (by omega)]
      simpa [show i - vlist.length = 0 by omega] using hsrc
  have hall : RuntimeLibrary.futureAllTrue
      (RelayedVoteImplementation.asyncVerifyCertificateSigs
      codec verify { votedata := data, voters := vlist ++ [(src, sig)] }) () =
        true := by
    rw [ndDFutureAllTrueIff]
    intro i hi
    have hi' : i < (vlist ++ [(src, sig)]).length := by
      simpa [RelayedVoteImplementation.asyncVerifyCertificateSigs] using hi
    have he : (RelayedVoteImplementation.asyncVerifyCertificateSigs codec verify
        { votedata := data, voters := vlist ++ [(src, sig)] })[i] =
        verify (vlist ++ [(src, sig)])[i].1 data
          (vlist ++ [(src, sig)])[i].2 := by
      simp [RelayedVoteImplementation.asyncVerifyCertificateSigs]
    rw [he]
    by_cases hil : i < vlist.length
    · simp only [List.getElem_append_left hil]
      have := (hinv i hil).1
      rwa [getElem!_pos vlist i hil] at this
    · simp only [List.getElem_append_right (Nat.le_of_not_lt hil)]
      simpa [show i - vlist.length = 0 by simp at hi'; omega] using hver
  simp only [RelayedVoteImplementation.verifyCertificate, hsm',
    hids, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hv, hall, RuntimeLibrary.futureSome]

theorem ndDNewCert {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (dest : Nat) (hd : dest < st.nodes.length)
    (hs : st.nodes[dest]!.isSome = true) (src : NodeID) (data : Runtime.Message)
    (sigs : List Signature)
    (hnv : src ∉ st.nodes[dest]!.get!.votes) (hsz : src < st.nodes.length)
    (hlen : sigs.length = 1)
    (hver : EnumeratedNetwork.verify crypto
        (EnumeratedNetwork.honestNodes st.nodes)
      st.sched.signed src data sigs[0]! () = true) :
    voteNewCertificate crypto (interpretPrivate st) dest src data sigs =
      if Quorum.supermajority st.nodes.length
          ((if h : data ∈ st.nodes[dest]!.get!.voters then
            st.nodes[dest]!.get!.voters.get data h else []).length + 1) =
                true then
        (if h : data ∈ st.nodes[dest]!.get!.voters then
            st.nodes[dest]!.get!.voters.get data h else []) ++ [(src, sigs[0]!)]
      else [] := by
  have hv' : EnumeratedNetwork.verify crypto
      (AbstractRelayedVote.seqHonest st.nodes)
      st.sched.signed src data sigs[0]! () = true := hver
  simp only [voteNewCertificate, voteNewCertificateHelper,
    interpretPrivate, hd, hs, hlen,
    and_self, ↓reduceIte, hnv, not_false_eq_true, hsz, hv', true_and]
  rfl

def ndDIH (st : RelayedNetwork.State) (r : Bool)
    (node : RelayedVoteImplementation.Node LazySignature) :
    AbstractRelayedVote.Node :=
  { vproof := node.vproof, send := node.send,
    recv := if node.cert.isSome then
        some (({ view := (interpretParams st.nodes).view,
                  votedata := node.cert.get!.1.votedata,
                  voters := node.cert.get!.1.voters } : ValueCertificate),
          node.cert.get!.2)
      else none,
    retired := r }

theorem ndDRecv {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (dest : Nat) (hd : dest < st.nodes.length)
    (hs : st.nodes[dest]!.isSome = true)
    (hspi : SendProofInvar st.nodes) (hsv : SignedVotesInvar codec st) (r : Bool)
    (msg : Runtime.Message) (sigs : List Signature)
    (src : NodeID) (data : Runtime.Message) (proof : Option ViewProof)
    (val : ViewValue) (hdecm : decodeVoteAnyway crypto codec msg sigs =
      some { src := src, val := val, raw := data, proof := proof })
    (hnv : src ∉ st.nodes[dest]!.get!.votes) (hsz : src < st.nodes.length)
    (hlen : sigs.length = 1) (hv : codec.dec data = some (.rawVote val))
    (hver : EnumeratedNetwork.verify crypto
        (EnumeratedNetwork.honestNodes st.nodes)
      st.sched.signed src data sigs[0]! () = true)
    (pf : RelayedVoteAPI.CheckViewProofQ)
    (hacc : AbstractRelayedVote.AcceptVoteHelper codec pf
      (validator crypto codec) (interpretParams st.nodes) (interpretPrivate st)
        st.nodes.length
        (ndDIH st r st.nodes[dest]!.get!) dest
      msg sigs)
    (vlist : List (NodeID × Signature))
    (hvdef : vlist = if h : data ∈ st.nodes[dest]!.get!.voters then
      st.nodes[dest]!.get!.voters.get data h else []) :
    (Quorum.supermajority st.nodes.length (vlist.length + 1) = true ∧
        st.nodes[dest]!.get!.cert = none →
      ¬ RetiredOf codec st dest st.nodes[dest]!.get! →
      AbstractRelayedVote.AcceptCertificateHelper codec pf
        (validator crypto codec) (interpretParams st.nodes)
          (interpretPrivate st)
        (AbstractRelayedVote.computeSend
          (ProofBuilder.interpretStateExtra codec cparams interpretExtra
              interpretNode st).nodes)
        st.nodes.length (ndDIH st r st.nodes[dest]!.get!) dest msg sigs ∧
      privateCheckCertificate crypto codec (interpretPrivate st)
        { view := (interpretParams st.nodes).view, votedata := data,
          voters := voteNewCertificate crypto (interpretPrivate st) dest
            src data sigs } =
        some val ∧
      voteNewCertificate crypto (interpretPrivate st) dest src data sigs =
        vlist ++ [(src, sigs[0]!)]) ∧
    (AbstractRelayedVote.AcceptCertificateHelper codec pf
        (validator crypto codec) (interpretParams st.nodes)
          (interpretPrivate st)
        (AbstractRelayedVote.computeSend
          (ProofBuilder.interpretStateExtra codec cparams interpretExtra
              interpretNode st).nodes)
        st.nodes.length (ndDIH st r st.nodes[dest]!.get!) dest msg sigs →
      Quorum.supermajority st.nodes.length (vlist.length + 1) = true ∧
        st.nodes[dest]!.get!.cert = none) := by
  have hnc := ndDNewCert crypto st dest hd hs src data sigs hnv hsz hlen hver
  rw [← hvdef] at hnc
  obtain ⟨hvl, hsub, hvinv⟩ :=
      ndDVlist crypto (addr := addr) codec cparams st h2 dest hd hs data
  simp only [← hvdef] at hvl hsub hvinv
  have hsrcv : src ∉ RelayedVoteImplementation.voterIDs vlist := fun hm =>
    hnv ((Dafny.Map.mem_keys _ _).1 (hsub hm))
  obtain ⟨_, hsize, _, hvp0, _, _, _, _⟩ := h2.1 dest ⟨hd, hs⟩
  set node := st.nodes[dest]!.get! with hnode
  constructor
  · rintro ⟨hsm, hcn⟩ hnret
    have hnc' :
        voteNewCertificate crypto (interpretPrivate st) dest src data sigs =
        vlist ++ [(src, sigs[0]!)] := by
          rw [hnc, ite_eq_left_iff.2 (fun h => absurd hsm h)]
    have hcnt : Partition.count
        (voterPartition st.nodes.length (vlist ++ [(src, sigs[0]!)])) =
        vlist.length + 1 := by
      rw [increment_voterPartition _ _ _ _ hsrcv hsz, hvl]
    have hall : AllVotersVerified crypto st
        { votedata := data, voters := vlist ++ [(src, sigs[0]!)] } := by
      intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hil : i < vlist.length
      · have := (hvinv i hil).1
        rw [getElem!_pos _ i (by simp; omega), List.getElem_append_left hil]
        rwa [getElem!_pos vlist i hil] at this
      · rw [getElem!_pos _ i (by simp; omega),
            List.getElem_append_right (by omega)]
        simpa [show i - vlist.length = 0 by omega] using hver
    obtain ⟨_, _, hcs, hcv⟩ :=
      certificate_matches_global_send crypto (addr := addr) codec cparams st
      { votedata := data, voters := vlist ++ [(src, sigs[0]!)] } h1 h2 hsv
      (by rw [hcnt]; exact hsm) hall ⟨val, hv⟩
    simp only [hv, Option.get!_some] at hcv
    have hvp : node.vproof.isSome = true := by
      by_contra hno
      have hno' : node.vproof.isNone = true := by simpa using hno
      have hsz0 := hvp0 hno'
      by_cases hvn : vlist = []
      ·
        rw [hvn] at hsm
        simp only [List.length_nil, Quorum.supermajority, decide_eq_true_eq]
            at hsm
        have hsd : @Eq Nat src dest := by unfold NodeID at *; omega
        have hhon : (EnumeratedNetwork.honestNodes st.nodes)[src]! = true := by
          rw [← convert_seqHonest st.nodes src hsz, stepsSeqHonestAt st.nodes
              src hsz, hsd, hs]
        have hver' := hver
        simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hver'
        have hmem := hver'.2 ⟨by simpa
            [EnumeratedNetwork.honestNodes] using hsz, hhon⟩
        by_cases hsend : st.nodes[dest]!.get!.send.isSome = true
        · exact hno (hspi dest ⟨hd, hs⟩ hsend)
        ·
          apply hnret
          obtain ⟨-, -, hd3⟩ := h2.2.1 _ ⟨hmem, hsz, by rw [hsd]; exact hs⟩
          simp only [hv, Option.get!_some] at hd3
          refine
              ⟨by rw [Option.isNone_iff_eq_none]; exact
                   Option.not_isSome_iff_eq_none.1 hsend, ?_⟩
          apply (chooseVote_spec codec _ dest).1.2
          refine ⟨val, (mem_signedBy st dest _).2 ⟨?_, rfl⟩⟩
          rw [← hd3, ← hsd]; exact hmem
      · obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hvn
        have hmem : x.1 ∈ RelayedVoteImplementation.voterIDs vlist := by
          simp only [RelayedVoteImplementation.voterIDs, Dafny.Set.mem_ofFn]
          exact ⟨0, by rw [hx]; simp, by rw [hx]; simp⟩
        have hk := (Dafny.Map.mem_keys _ _).1 (hsub hmem)
        have : node.votes.size > 0 := by
          rw [Dafny.Map.size_eq_card_keys]
          exact Finset.card_pos.2 ⟨_, (Dafny.Map.mem_keys _ _).2 hk⟩
        omega
    refine ⟨⟨hcs, hacc, hvp, ?_, ?_⟩, ?_, hnc'⟩
    · simp only [ndDIH, hcn, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, Option.isNone_none]
    · simp only [validator, hdecm, Option.get!_some, hnc']
      exact ⟨by simp, hcv⟩
    · have hver2 : RelayedVoteImplementation.verifyCertificate codec
          (EnumeratedNetwork.verify crypto
              (AbstractRelayedVote.seqHonest st.nodes)
              st.sched.signed)
          st.nodes.length
            { votedata := data, voters := vlist ++ [(src, sigs[0]!)] } () =
          some val :=
        ndDVerifyAppend codec _ _ data vlist src _ val hvl hsrcv
          (fun i hi => hvinv i hi) hsz hver hsm hv
      rw [hnc']
      simp only [privateCheckCertificate, interpretPrivate, ne_eq,
        not_true_eq_false, ↓reduceIte]
      exact hver2
  · rintro ⟨_, _, _, hrn, hgt, _⟩
    simp only [validator, hdecm, Option.get!_some, hnc] at hgt
    by_cases hsm :
        Quorum.supermajority st.nodes.length (vlist.length + 1) = true
    · refine ⟨hsm, ?_⟩
      cases hc : node.cert with
      | none => rfl
      | some c => simp [ndDIH, hc] at hrn
    · simp [hsm] at hgt

theorem ndDHandleMsg (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (node : SNode)
    (rt : NodeRuntime.Input Buffer RelayedVoteAPI.Context LazySignature)
    (msg : Runtime.Message) (sigs : List Signature)
    (hevt : rt.evt = .message msg sigs) (hr : rt.ctx.retire () = false) :
    let r := (RelayedVoteImplementation.handleHelper codec node rt).1
    let pnv := RelayedVoteImplementation.processNewVote codec node rt.sys.verify
      (.message msg sigs) (RelayedVoteAPI.checkViewProof rt.ctx.unseal_)
    ((pnv = none ∨ node.vproof = none) ∧ r.vproof = node.vproof ∧ r.send = node.send ∧
        r.cert = node.cert) ∨
    (∃ src data proof val, pnv.isSome = true ∧ codec.dec msg =
      some (.vote src data proof) ∧
      src ∉ node.votes ∧ src < node.params.size ∧ sigs.length = 1 ∧
      codec.dec data = some (.rawVote val) ∧
        rt.sys.verify src data sigs[0]! () = true ∧
      (node.vproof.isNone = true → proof.isSome = true ∧
        (rt.ctx.unseal_ proof.get! ()).isSome = true) ∧
      node.vproof.isSome = true ∧
      r.vproof = (if node.vproof.isSome then node.vproof else
        some (proof.get!, (rt.ctx.unseal_ proof.get! ()).get!.1,
          (rt.ctx.unseal_ proof.get! ()).get!.2)) ∧
      r.send = node.send ∧
      r.cert = (if Quorum.supermajority node.params.size
          ((if h : data ∈ node.voters then node.voters.get data h else []) ++
            [(src, sigs[0]!)]).length = true ∧ node.cert.isNone = true then
        some ({ votedata := data,
                voters := (if h :
                  data ∈ node.voters then node.voters.get data h else []) ++
                  [(src, sigs[0]!)] }, val)
        else node.cert)) ∨
    (∃ votedata voters proof val, codec.dec msg =
      some (.certificate votedata voters proof) ∧
      node.cert = none ∧
      (node.vproof.isNone = true → proof.isSome = true ∧
        (rt.ctx.unseal_ proof.get! ()).isSome = true) ∧
      RelayedVoteImplementation.verifyCertificate codec rt.sys.verify
        node.params.size { votedata := votedata, voters := voters } () =
          some val ∧
      r.vproof = (if node.vproof.isSome then node.vproof else
        some (proof.get!, (rt.ctx.unseal_ proof.get! ()).get!.1,
          (rt.ctx.unseal_ proof.get! ()).get!.2)) ∧
      r.send = node.send ∧
      r.cert = some ({ votedata := votedata, voters := voters }, val) ∧
      RelayedVoteImplementation.certificateFromLeader node rt.sys.verify msg sigs =
        true ∧
      (RelayedVoteImplementation.isLeader node = true →
        node.vproof.isSome = true)) := by
  rw [stepsHandleActive codec node rt hr]
  intro r pnv
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at hevt
  subst hevt
  simp only [r, pnv, RelayedVoteImplementation.processNewVote,
    RelayedVoteImplementation.processNewVoteHelper]
  cases hd : codec.dec msg with
  | none => left; simp [RelayedVoteImplementation.handleActive, hd]
  | some m =>
    cases m with
    | rawVote => left; simp [RelayedVoteImplementation.handleActive, hd]
    | retry =>
      left; simp only [RelayedVoteImplementation.handleActive, hd]; split <;>
          (try split_ifs) <;> simp
    | certificate vd vs proof =>
      have hH : ∀ x, RelayedVoteImplementation.handleHelper codec node
          ⟨sys, env, ctx, .message msg sigs⟩ = x →
          RelayedVoteImplementation.handleActive codec node
            ⟨sys, env, ctx, .message msg sigs⟩ = x := by
        intro x h; rw [← stepsHandleActive codec node _ hr]; exact h
      by_cases c1 : node.cert.isSome = true
      · left
        rw [hH _ (stepsHandleCertificateHeld codec node _ msg sigs vd vs proof
          rfl hr hd c1)]
        simp [hd]
      have c1' : node.cert = none := by simpa using c1
      by_cases cL : RelayedVoteImplementation.isLeader node = true ∧
          node.vproof.isNone = true
      · left
        rw [hH _ (stepsHandleCertificateLeaderDrop codec node _ msg sigs vd vs
          proof rfl hr hd c1' (by simpa using cL.2) cL.1)]
        simp [hd]
      have hlv : RelayedVoteImplementation.isLeader node = true →
          node.vproof.isSome = true := fun h => by
        by_contra hc; exact cL ⟨h, by simpa using hc⟩
      by_cases c2 : node.vproof.isNone = true ∧ proof.isNone = true
      · left
        have hvn : node.vproof = none := by simpa using c2.1
        have hpn : proof = none := by simpa using c2.2
        subst hpn
        rw [hH _ (stepsHandleCertificateNack codec node _ msg sigs vd vs
          rfl hr hd c1' hvn
          (Bool.eq_false_iff.2 fun h => by simpa [hvn] using hlv h))]
        simp [hd]
      by_cases hok : node.vproof.isNone = true → proof.isSome = true ∧
          (ctx.unseal_ proof.get! ()).isSome = true
      · cases hver : RelayedVoteImplementation.verifyCertificate codec
            sys.verify node.params.size { votedata := vd, voters := vs } ()
          with
        | none =>
          left
          rw [hH _ (stepsHandleCertificateReject codec node _ msg sigs vd vs
            proof rfl hr hd c1' c2 (Or.inr hver))]
          simp [hd]
        | some val =>
          by_cases hfl : RelayedVoteImplementation.certificateFromLeader node
              sys.verify msg sigs = true
          · right; right
            rw [hH _ (stepsHandleCertificateAccept codec node _ msg sigs vd vs
              proof val rfl hr hd c1' hok hver hfl hlv)]
            exact ⟨vd, vs, proof, val, rfl, c1', hok, hver, rfl, rfl, rfl, hfl, hlv⟩
          · left
            rw [hH _ (stepsHandleCertificateNotLeader codec node _ msg sigs vd vs
              proof rfl hr hd c1' c2 (by simpa using hfl))]
            simp [hd]
      · left
        have hrej : node.vproof.isNone = true ∧
            (ctx.unseal_ proof.get! ()).isNone = true := by
          refine ⟨by_contra fun h => hok fun h' => absurd h' h, ?_⟩
          by_contra hu
          apply hok
          intro hn
          refine ⟨by_contra fun hp => c2 ⟨hn, by simpa using hp⟩, ?_⟩
          exact Option.isSome_iff_ne_none.2 (by simpa using hu)
        rw [hH _ (stepsHandleCertificateReject codec node _ msg sigs vd vs
          proof rfl hr hd c1' c2 (Or.inl hrej))]
        simp [hd]
    | vote src data proof =>
      by_cases c0 : (!RelayedVoteImplementation.isLeader node) = true
      · left; simp [RelayedVoteImplementation.handleActive, hd, c0]
      have c0' : RelayedVoteImplementation.isLeader node = true := by
        simpa using c0
      by_cases c1 : src ∈ node.votes
      · left; simp [RelayedVoteImplementation.handleActive, hd, c0', c1]
      by_cases c2 : src ≥ node.params.size
      · left; simp [RelayedVoteImplementation.handleActive, hd, c0', c1, c2]
      by_cases c3 : sigs.length ≠ 1
      · left; simp [RelayedVoteImplementation.handleActive, hd, c0', c1, c2, c3]
      by_cases c4 : node.vproof.isNone = true
      · left
        have hvn : node.vproof = none := by simpa using c4
        simp only [RelayedVoteImplementation.handleActive, hd, c0', c1, c2, c3,
          c4, Bool.not_true, Bool.false_eq_true, ↓reduceIte, if_false]
        simp [hvn]
      by_cases c5 : node.cert.isSome = true
      · left; simp [RelayedVoteImplementation.handleActive, hd, c0', c1, c2, c3,
            c4, c5]
      cases hv : codec.dec data with
      | none =>
         left; simp [RelayedVoteImplementation.handleActive, hd, c0', c1,
          c2, c3, c4, c5, hv]
      | some m' =>
        cases m' with
        | vote =>
           left; simp [RelayedVoteImplementation.handleActive, hd, c0', c1,
            c2, c3, c4, c5, hv]
        | retry =>
           left; simp [RelayedVoteImplementation.handleActive, hd, c0', c1,
            c2, c3, c4, c5, hv]
        | certificate =>
           left; simp [RelayedVoteImplementation.handleActive, hd, c0', c1,
            c2, c3, c4, c5, hv]
        | rawVote val =>
          have c2' : src < node.params.size := by unfold NodeID at *; omega
          have c3' : sigs.length = 1 := by simpa using c3
          have hsg : sigs[0]! = sigs[0]?.getD default := by simp
          have c5' : node.cert = none := by simpa using c5
          by_cases hvp : node.vproof.isSome = true
          · by_cases hok : sys.verify src data sigs[0]! () = true
            · right; left
              have hok2 := hok; rw [hsg] at hok2
              refine ⟨src, data, proof, val, ?_, rfl, c1, c2', c3',
                  hv, hok, ?_, hvp, ?_⟩
              · simp [c0', c1, c2, c3, c4, c5, hv, hok2, hvp,
                    RuntimeLibrary.futureTrue]
              · intro h; cases hq : node.vproof <;> simp_all
              · simp only [RelayedVoteImplementation.handleActive, hd, c0', c1,
                  c2, c3, c4, c5, hv, hok, hvp, Bool.false_eq_true, ↓reduceIte,
                    RuntimeLibrary.futureTrue,
                  Bool.and_true, Bool.and_eq_true]
                split_ifs <;> simp_all
            · left
              rw [hsg] at hok
              simp [RelayedVoteImplementation.handleActive, hd, c0', c1, c2, c3,
                  c4, c5, hv, hok, hvp]
          · exfalso; apply hvp; cases hq : node.vproof <;> simp_all
theorem ndDRecvCert {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (dest : Nat) (hd : dest < st.nodes.length)
    (hs : st.nodes[dest]!.isSome = true) (hsv : SignedVotesInvar codec st) (r : Bool)
    (msg : Runtime.Message) (sigs : List Signature)
    (votedata : Runtime.Message) (voters : List (NodeID × Signature))
    (proof : Option ViewProof)
    (hdecm : codec.dec msg = some (.certificate votedata voters proof))
    (pf : RelayedVoteAPI.CheckViewProofQ)
    (hacc : AbstractRelayedVote.AcceptCertificateMessageHelper codec pf
      (validator crypto codec) (interpretParams st.nodes) (interpretPrivate st)
        st.nodes.length (ndDIH st r st.nodes[dest]!.get!) dest msg sigs) :
    (st.nodes[dest]!.get!.cert = none →
      AbstractRelayedVote.AcceptRelayedCertificateHelper codec pf
        (validator crypto codec) (interpretParams st.nodes)
        (interpretPrivate st) (AbstractRelayedVote.computeSend
          (ProofBuilder.interpretStateExtra codec cparams interpretExtra
              interpretNode st).nodes)
        st.nodes.length (ndDIH st r st.nodes[dest]!.get!) dest msg sigs) ∧
    (AbstractRelayedVote.AcceptRelayedCertificateHelper codec pf
        (validator crypto codec) (interpretParams st.nodes)
        (interpretPrivate st) (AbstractRelayedVote.computeSend
          (ProofBuilder.interpretStateExtra codec cparams interpretExtra
              interpretNode st).nodes)
        st.nodes.length (ndDIH st r st.nodes[dest]!.get!) dest msg sigs →
      st.nodes[dest]!.get!.cert = none) ∧
    (∃ val, RelayedVoteImplementation.verifyCertificate codec
      (EnumeratedNetwork.verify crypto
          (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed)
      st.nodes.length { votedata := votedata, voters := voters } () = some val ∧
      AbstractRelayedVote.computeSend
          (ProofBuilder.interpretStateExtra codec cparams interpretExtra
              interpretNode st).nodes = some val) := by
  have hdc : (validator crypto codec).decodeCert msg sigs =
      some (votedata, voters, proof) := by
    simp [validator, decodeCertAnyway, hdecm]
  have hacc' := hacc
  obtain ⟨-, -, -, -, -, hcx⟩ := hacc
  simp only [hdc, Option.get!_some] at hcx
  obtain ⟨val, hval⟩ := Option.isSome_iff_exists.1 hcx
  have hver : RelayedVoteImplementation.verifyCertificate codec
      (EnumeratedNetwork.verify crypto
          (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed)
      st.nodes.length { votedata := votedata, voters := voters } () =
        some val := by
    simpa [validator, privateCheckCertificate, interpretPrivate] using hval
  have hsend := verifiedCertificate_global_send crypto (addr := addr) codec cparams st _ val
    h1 h2 hsv hver
  simp only at hsend
  refine ⟨fun hc => ?_, fun h => ?_, ⟨val, hver, hsend⟩⟩
  · refine ⟨by rw [hsend]; rfl, hacc', by
      simp only [ndDIH, hc, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, Option.isNone_none], ?_⟩
    simp only [hdc, Option.get!_some, hsend]
    exact hval
  · obtain ⟨-, -, hr, -⟩ := h
    simp only [ndDIH] at hr
    cases hc : st.nodes[dest]!.get!.cert with
    | none => rfl
    | some _ =>
      simp only [hc, Option.isSome_some, ↓reduceIte, Option.isNone_some] at hr
      cases hr

theorem ndDCertDormant {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (unseal_ : PreprepareAPI.UnsealQ)
    (n : AbstractRelayedVote.Node) (dest : NodeID) (msg : Runtime.Message)
    (sigs : List Signature)
    (h : AbstractRelayedVote.AcceptCertificateMessageHelper codec
      (RelayedVoteAPI.checkViewProof unseal_) (validator crypto codec)
      (interpretParams st.nodes) (interpretPrivate st) st.nodes.length n dest
      msg sigs) :
    ∃ vd vs p val, codec.dec msg = some (.certificate vd vs p) ∧
      (n.vproof.isNone = true → p.isSome = true ∧
        (unseal_ p.get! ()).isSome = true) ∧
      RelayedVoteImplementation.verifyCertificate codec
        (EnumeratedNetwork.verify crypto
            (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed)
        st.nodes.length { votedata := vd, voters := vs } () = some val := by
  obtain ⟨-, hdc, -, -, hv, hcx⟩ := h
  rcases hm : codec.dec msg with _ | (_ | _ | _ | ⟨vd, vs, p⟩) <;>
    simp [validator, decodeCertAnyway, hm] at hdc
  simp only [validator, decodeCertAnyway, hm, Option.get!_some] at hv hcx
  obtain ⟨val, hval⟩ := Option.isSome_iff_exists.1 hcx
  refine ⟨vd, vs, p, val, rfl, fun hn => ?_, ?_⟩
  · rcases hv with hv | ⟨hp, hu⟩
    · cases hq : n.vproof <;> simp_all
    · refine ⟨hp, ?_⟩
      simpa [RelayedVoteAPI.checkViewProof, EphemeralVoteAPI.checkViewProof,
        RuntimeLibrary.futureOptionBool] using hu
  · simpa [privateCheckCertificate, interpretPrivate] using hval

theorem ndDCore {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (dest : Nat) (ctx : RelayedVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hd : dest < st.nodes.length) (hs : st.nodes[dest]!.isSome = true)
    (r : Bool) (hr : ctx.retire () = false)
    (abs : AbstractRelayedVote.ExtraTransition Private) (ctxok : Bool)
    (hcx : ctxok = true → CtxOk codec st)
    (hlatch : ctxok = true → RetiredOf codec st dest st.nodes[dest]!.get! →
      (RelayedVoteImplementation.handleHelper codec st.nodes[dest]!.get!
        (stepRt crypto st (.local_ dest ctx l) dest ctx)).1.send =
          st.nodes[dest]!.get!.send →
      (RelayedVoteImplementation.handleHelper codec st.nodes[dest]!.get!
        (stepRt crypto st (.local_ dest ctx l) dest ctx)).1.cert.isNone = true)
    (hrecv : abs.recv =
      (ndDIH st r (RelayedVoteImplementation.handleHelper codec
      st.nodes[dest]!.get!
        (stepRt crypto st (.local_ dest ctx l) dest ctx)).1).recv) :
    ndDIH st r (RelayedVoteImplementation.handleHelper codec
      st.nodes[dest]!.get! (stepRt crypto st (.local_ dest ctx l) dest ctx)).1 =
    AbstractRelayedVote.nextNodeActive (validator crypto codec) crypto codec
      (AbstractRelayedVote.computeSend
        (ProofBuilder.interpretStateExtra codec cparams interpretExtra
            interpretNode st).nodes)
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
          interpretNode st).extra
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
          interpretNode st).nodes.length
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
          interpretNode st).time { base := .local_ dest ctx l, abs := abs }
      (ndDIH st r st.nodes[dest]!.get!) ctxok := by
  have hRet : ¬ AbstractRelayedVote.Retiring
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
          interpretNode st).time
      ({ base := .local_ dest ctx l, abs := abs } :
          AbstractRelayedVote.Transition Private Nonce) := by
    simp [AbstractRelayedVote.Retiring, hr]
  set node := st.nodes[dest]!.get! with hnode
  cases l with
  | interrupt =>
    cases hc : ctx.interrupt () with
    | wake proof val ocert =>
      cases hv : node.vproof <;>
      simp [AbstractRelayedVote.nextNodeActive, hRet,
        AbstractRelayedVote.InterruptWakeOk,
        AbstractRelayedVote.InterruptSendOk,
          AbstractRelayedVote.MessageVoteDormantOk,
        EnumeratedNetwork.transitionEvent,
            RelayedVoteImplementation.handleHelper,
        RelayedVoteImplementation.handleActive, hr, stepRt,
            Runtime.Input.atNodes, hc, hv,
        ndDIH, hrecv]
    | send val proof =>
      cases hv : node.send <;>
      simp [AbstractRelayedVote.nextNodeActive, hRet,
        AbstractRelayedVote.InterruptWakeOk,
        AbstractRelayedVote.InterruptSendOk,
          AbstractRelayedVote.MessageVoteDormantOk,
        EnumeratedNetwork.transitionEvent,
            RelayedVoteImplementation.handleHelper,
        RelayedVoteImplementation.handleActive, hr, stepRt,
            Runtime.Input.atNodes, hc, hv,
        ndDIH, hrecv]
    | noop =>
      simp [AbstractRelayedVote.nextNodeActive, hRet,
        AbstractRelayedVote.InterruptWakeOk,
        AbstractRelayedVote.InterruptSendOk,
          AbstractRelayedVote.MessageVoteDormantOk,
        EnumeratedNetwork.transitionEvent,
            RelayedVoteImplementation.handleHelper,
        RelayedVoteImplementation.handleActive, hr, stepRt,
            Runtime.Input.atNodes, hc,
        ndDIH, hrecv]
  | timeout time =>
    simp only [RelayedVoteImplementation.handleHelper,
      RelayedVoteImplementation.handleActive,
      hr, stepRt, Runtime.Input.atNodes,
          EnumeratedNetwork.transitionEvent] at hrecv
    simp [AbstractRelayedVote.nextNodeActive, hRet,
      AbstractRelayedVote.InterruptWakeOk,
      AbstractRelayedVote.InterruptSendOk,
        AbstractRelayedVote.MessageVoteDormantOk,
      EnumeratedNetwork.transitionEvent, RelayedVoteImplementation.handleHelper,
        RelayedVoteImplementation.handleActive, hr, stepRt,
            Runtime.Input.atNodes,
      ndDIH, hrecv]
  | message created src msg presigs =>
    have hW : ¬ AbstractRelayedVote.InterruptWakeOk (ndDIH st r node)
        ({ base := .local_ dest ctx (.message created src msg presigs), abs :=
            abs } :
          AbstractRelayedVote.Transition Private Nonce) := by
      simp [AbstractRelayedVote.InterruptWakeOk]
    have hS : ¬ AbstractRelayedVote.InterruptSendOk (ndDIH st r node)
        ({ base := .local_ dest ctx (.message created src msg presigs), abs :=
            abs } :
          AbstractRelayedVote.Transition Private Nonce) := by
      simp [AbstractRelayedVote.InterruptSendOk]
    simp only [AbstractRelayedVote.nextNodeActive, hRet, hW, hS, ite_false,
               EnumeratedNetwork.transitionEvent]
    set sigs := EnumeratedNetwork.signMessages crypto presigs src with hsigs
    set rt :=
      stepRt crypto st (.local_ dest ctx (.message created src msg presigs))
      dest ctx
      with hrt
    have hevt : rt.evt = .message msg sigs := by
      simp [hrt, stepRt, Runtime.Input.atNodes,
        EnumeratedNetwork.transitionEvent, hsigs]
    obtain ⟨_, _, _, hctx, _⟩ := stepRt_facts crypto st
        (.local_ dest ctx (.message created src msg presigs)) dest ctx
    have hdinv := h2.1 dest ⟨hd, hs⟩
    obtain ⟨_, hsize, _, _, _, _, _, _, hcvp, _⟩ := h2.1 dest ⟨hd, hs⟩
    have hverify := (stepRt_node crypto (addr := addr) st
        (.local_ dest ctx (.message created src msg presigs)) dest ctx
        (nodeInvar_dir hdinv) hsize).2
    rw [← hrt] at hverify hctx
    rw [← hnode] at hsize
    have hvlt : ∀ s d sig, s < node.params.size → rt.sys.verify s d sig =
        EnumeratedNetwork.verify crypto (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed s d sig := fun s d sig hs' => by
      have hlen' : (EnumeratedNetwork.honestNodes st.nodes).length =
          st.nodes.length := by
        simp [EnumeratedNetwork.honestNodes]
      rw [hverify, EnumeratedNetwork.nodeVerify_of_lt crypto
        (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed (src := s)
        (by rw [hlen', ← hsize]; exact hs')]
    have hpv : ∀ ev chk, RelayedVoteImplementation.processNewVote codec
        node rt.sys.verify ev chk =
        RelayedVoteImplementation.processNewVote codec node
          (EnumeratedNetwork.verify crypto
            (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed) ev chk :=
      fun ev chk => processNewVoteHelper_verify_lt chk codec node _ _ ev hvlt
    have hexl : (ProofBuilder.interpretStateExtra codec cparams
        interpretExtra interpretNode st).nodes.length = st.nodes.length :=
          interp_nodes_length codec cparams st
    rw [hexl]
    have hrt : rt.ctx.retire () = false := by rw [hctx]; exact hr
    rcases ndDHandleMsg codec node rt msg sigs hevt
        hrt with ⟨hpnv, hvp', hsend', hcert'⟩ |
      ⟨vsrc, data, proof, val, hpnv, hd', hnv, hsz, hlen, hv, hok, hvpc, hvs,
          hvp', hsend', hcert'⟩ |
      ⟨cvd, cvs, cproof, cval, hcd, hcn, hcok, hcver, hvp', hsend', hcert', hfl, hclv⟩
    ·
      have hD : ¬ AbstractRelayedVote.MessageVoteDormantOk
          (validator crypto codec) crypto codec
          (ProofBuilder.interpretStateExtra codec cparams interpretExtra
              interpretNode st).extra
          st.nodes.length (ndDIH st r node)
          { base := .local_ dest ctx (.message created src msg presigs),
              abs := abs } := by
        intro hD
        simp only [AbstractRelayedVote.MessageVoteDormantOk,
          EnumeratedNetwork.transitionEvent,
              AbstractRelayedVote.AcceptVoteHelper] at hD
        obtain ⟨_, _, hacc, _⟩ := hD
        simp only [validator, PrivateAccept, PrivateAcceptHelper,
                   ProofBuilder.interpretStateExtra,
          interpretExtra, interpretPrivate] at hacc
        obtain ⟨_, _, hvs, hp⟩ := hacc
        rcases hpnv with hpnv | hvn
        · rw [hpv, hctx] at hpnv
          rw [← hnode, ← hsigs] at hp
          rw [hpnv] at hp
          simp at hp
        · first
            | (rw [← hnode] at hvs; simp [hvn] at hvs)
            | simp_all
      simp only [hD, ↓reduceIte]
      have hI : ndDIH st r
          (RelayedVoteImplementation.handleHelper codec node rt).1 =
          ndDIH st r node := by
        simp only [ndDIH, hvp', hsend', hcert']
      by_cases hCD : AbstractRelayedVote.MessageCertificateDormantOk
          (validator crypto codec) crypto codec
          (ProofBuilder.interpretStateExtra codec cparams interpretExtra
              interpretNode st).extra
          st.nodes.length (ndDIH st r node)
          { base := .local_ dest ctx (.message created src msg presigs),
              abs := abs }
      ·
        have hCD' := hCD
        simp only [AbstractRelayedVote.MessageCertificateDormantOk,
          EnumeratedNetwork.transitionEvent, ProofBuilder.interpretStateExtra,
          interpretExtra] at hCD'
        obtain ⟨vd, vs, p, val', hdm, hok0, hver⟩ :=
          ndDCertDormant crypto codec st ctx.unseal_ _ dest msg sigs hCD'
        have hcs : node.cert.isSome = true := by
          by_contra hcn
          have hcn' : node.cert = none := by simpa using hcn
          have hacc := stepsHandleCertificateAccept codec node rt msg sigs vd vs
            p val' hevt hrt hdm hcn' (by rw [hctx]; exact hok0)
            (by rw [verifyCertificate_verify_lt codec _ _ _ _ hvlt, hsize]
                exact hver)
            (by rw [hverify]
                exact stepsCertFromLeaderOfSpec crypto codec st dest node
                  (by rw [hnode]; exact hdinv) msg sigs hCD'.2.2.1)
            (fun hl => hCD'.2.2.2.1 ((stepsIsLeaderIff crypto codec st dest node
              (by rw [hnode]; exact hdinv)).1 hl))
          have := congrArg (fun x => x.1.cert) hacc
          simp only at this
          rw [hcert', hcn'] at this
          cases this
        have hvps : node.vproof.isSome = true := hcvp hcs
        have hnR : ¬ AbstractRelayedVote.MessageCertificateReceiveOk
            (validator crypto codec) crypto codec
            (AbstractRelayedVote.computeSend
              (ProofBuilder.interpretStateExtra codec cparams interpretExtra
                  interpretNode st).nodes)
            (ProofBuilder.interpretStateExtra codec cparams interpretExtra
                interpretNode st).extra
            st.nodes.length (ndDIH st r node)
            { base := .local_ dest ctx (.message created src msg presigs),
                abs := abs } := by
          intro hR
          simp only [AbstractRelayedVote.MessageCertificateReceiveOk,
            EnumeratedNetwork.transitionEvent] at hR
          obtain ⟨-, -, hrn, -⟩ := hR
          simp [ndDIH, hcs] at hrn
        simp only [hCD, hnR, ↓reduceIte]
        rw [hrecv, hI]
        simp [ndDIH, hvps]
      · simp only [hCD, ↓reduceIte]
        rw [hrecv, hI]
        simp
    ·
      rw [hvlt _ _ _ hsz] at hok
      rw [hpv] at hpnv
      rw [hctx] at hvpc hvp' hpnv
      have hvalid : EnumeratedNetwork.ValidSig crypto vsrc data sigs[0]! := by
        simp only
            [EnumeratedNetwork.verify, decide_eq_true_eq] at hok; exact hok.1
      have hdecm : decodeVoteAnyway crypto codec msg sigs =
          some { src := vsrc, val := val, raw := data, proof := proof } := by
        have hvalid' :
            EnumeratedNetwork.ValidSig crypto vsrc data
                (sigs[0]'(by omega)) := by
          rwa [getElem!_pos sigs 0 (by omega)] at hvalid
        simp [decodeVoteAnyway, hd', hlen, hv, hvalid']
      have hpf : RelayedVoteAPI.checkViewProof ctx.unseal_ =
          RelayedVoteAPI.checkViewProof ctx.unseal_ := rfl
      have hlead : RelayedVoteImplementation.isLeader node = true := by
        by_contra hnl
        simp only [RelayedVoteImplementation.processNewVote,
          RelayedVoteImplementation.processNewVoteHelper, hd', Bool.not_eq_true]
          at hpnv
        simp [Bool.eq_false_iff.2 hnl] at hpnv
      have hacc : AbstractRelayedVote.AcceptVoteHelper codec
          (RelayedVoteAPI.checkViewProof ctx.unseal_)
            (validator crypto codec) (interpretParams st.nodes)
          (interpretPrivate st) st.nodes.length (ndDIH st r node)
            dest msg sigs := by
        refine ⟨(stepsIsLeaderIff crypto (addr := addr) codec st dest node hdinv).1 hlead,
          by rw [hd']; rfl, ?_, ?_, ?_⟩
        · simp only [validator, PrivateAccept, PrivateAcceptHelper,
              interpretPrivate]
          refine ⟨hd, hs, by rw [← hnode]; exact hvs, ?_⟩
          rw [← hnode, hpf]; exact hpnv
        · simp only [validator, hdecm]; rfl
        · simp only [validator, hdecm, Option.get!_some]
          exact ⟨by rw [← hsize]; exact hsz, by simpa [ndDIH] using hvs⟩
      have hD : AbstractRelayedVote.MessageVoteDormantOk
          (validator crypto codec) crypto codec
          (ProofBuilder.interpretStateExtra codec cparams interpretExtra
              interpretNode st).extra
          st.nodes.length (ndDIH st r node)
          { base := .local_ dest ctx (.message created src msg presigs),
              abs := abs } := by
        simp only [AbstractRelayedVote.MessageVoteDormantOk,
            EnumeratedNetwork.transitionEvent]
        exact hacc
      simp only [hD, ↓reduceIte]
      have hdec' : (validator crypto codec).decode msg sigs =
          some { src := vsrc, val := val, raw := data, proof := proof } := hdecm
      simp only [hdec', Option.get!_some]
      simp only [ndDIH]
      congr 1
      ·
        rw [hvp']
        by_cases hq : node.vproof.isSome = true
        · simp [hq]
        · obtain ⟨hp1, hp2⟩ := hvpc (by simpa using hq)
          simp [hq, hp1, hp2]
      ·
        simp only [ndDIH] at hrecv
        rw [hrecv]
        have hR : AbstractRelayedVote.MessageVoteReceiveOk
            (validator crypto codec) crypto codec
            (AbstractRelayedVote.computeSend
              (ProofBuilder.interpretStateExtra codec cparams interpretExtra
                  interpretNode st).nodes)
            (ProofBuilder.interpretStateExtra codec cparams interpretExtra
                interpretNode st).extra
            st.nodes.length (ndDIH st r node)
            { base := .local_ dest ctx (.message created src msg presigs),
                abs := abs } ↔
          AbstractRelayedVote.AcceptCertificateHelper codec
            (RelayedVoteAPI.checkViewProof ctx.unseal_)
              (validator crypto codec) (interpretParams st.nodes)
            (interpretPrivate st)
            (AbstractRelayedVote.computeSend
              (ProofBuilder.interpretStateExtra codec cparams interpretExtra
                  interpretNode st).nodes)
            st.nodes.length (ndDIH st r node) dest msg sigs := by
          simp only [AbstractRelayedVote.MessageVoteReceiveOk,
              EnumeratedNetwork.transitionEvent]; rfl
        simp only [ndDIH] at hR
        simp only [hR]
        set vlist :=
            (if h : data ∈ node.voters then node.voters.get data h else []) with
          hvlist
        have hnv' : vsrc ∉ st.nodes[dest]!.get!.votes := hnv
        have hsz' : vsrc < st.nodes.length := by rw [← hsize]; exact hsz
        by_cases hc : ctxok = true
        · simp only [hc, ↓reduceIte]
          have hspi : SendProofInvar st.nodes := (hcx hc).1
          have hsv : SignedVotesInvar codec st := (hcx hc).2.1
          obtain ⟨hfwd, hbwd⟩ :=
            ndDRecv crypto (addr := addr) codec cparams st h1 h2 dest hd hs hspi hsv r msg sigs
            vsrc data proof val hdecm hnv' hsz' hlen hv hok
            (RelayedVoteAPI.checkViewProof ctx.unseal_) hacc vlist hvlist
          simp only [ndDIH, ← hnode] at hfwd hbwd
          by_cases hq :
              Quorum.supermajority st.nodes.length (vlist.length + 1) = true ∧
              node.cert = none
          · have hcq : (RelayedVoteImplementation.handleHelper codec
                node rt).1.cert = some
                  ({ votedata := data, voters := vlist ++ [(vsrc, sigs[0]!)] },
                    val) := by
              rw [hcert', hsize]
              simp [hq.2, hq.1]
            have hnret : ¬ RetiredOf codec st dest node := by
              intro hro
              have := hlatch hc hro hsend'
              rw [hcq] at this; simp at this
            obtain ⟨hrok, hcx, hnc⟩ := hfwd hq hnret
            have hcx' :
                privateCheckCertificate crypto codec (interpretPrivate st)
                { view := (interpretParams st.nodes).view, votedata := data,
                  voters := voteNewCertificate crypto (interpretPrivate st) dest
                    vsrc data sigs } =
                some val := hcx
            simp only [hcq, validator, ProofBuilder.interpretStateExtra,
                       interpretExtra] at hrok ⊢
            rw [hnc] at hcx'
            simp only [hrok, hnc, hcx', and_self, ↓reduceIte,
              Option.isSome_some, Option.get!_some]
          · have hcq : (RelayedVoteImplementation.handleHelper codec
                node rt).1.cert = node.cert := by
              rw [hcert', hsize]
              have : ¬ (Quorum.supermajority st.nodes.length
                  (vlist ++ [(vsrc, sigs[0]!)]).length =
                  true ∧ node.cert.isNone = true) := by
                rintro ⟨h1', h2'⟩
                exact hq ⟨by simpa using h1', by simpa using h2'⟩
              simp only [this, ↓reduceIte]
            have hnr := fun h => hq (hbwd h)
            simp only [validator, ProofBuilder.interpretStateExtra,
                interpretExtra] at hnr ⊢
            rw [hcq]
            exact (ite_eq_right_iff.mpr (fun h => (hnr h.1).elim)).symm
        · simp only [Bool.not_eq_true] at hc
          simp only [hc]
          simp
    ·
      rw [verifyCertificate_verify_lt codec _ _ _ _ hvlt, hsize] at hcver
      rw [hctx] at hcok hvp'
      have hD : ¬ AbstractRelayedVote.MessageVoteDormantOk
          (validator crypto codec) crypto codec
          (ProofBuilder.interpretStateExtra codec cparams interpretExtra
              interpretNode st).extra
          st.nodes.length (ndDIH st r node)
          { base := .local_ dest ctx (.message created src msg presigs),
              abs := abs } := by
        intro hD
        simp only [AbstractRelayedVote.MessageVoteDormantOk,
          EnumeratedNetwork.transitionEvent,
              AbstractRelayedVote.AcceptVoteHelper] at hD
        obtain ⟨_, _, _, hdec, _⟩ := hD
        simp [validator, decodeVoteAnyway, hcd] at hdec
      have hacc : AbstractRelayedVote.AcceptCertificateMessageHelper codec
          (RelayedVoteAPI.checkViewProof ctx.unseal_) (validator crypto codec)
          (interpretParams st.nodes) (interpretPrivate st) st.nodes.length
          (ndDIH st r node) dest msg sigs := by
        refine ⟨by rw [hcd]; rfl, by simp [validator, decodeCertAnyway, hcd],
          ?_⟩
        simp only [validator, decodeCertAnyway, hcd, Option.get!_some]
        refine ⟨?_, fun hl => ?_, ?_, ?_⟩
        rotate_left
        · simpa [ndDIH] using hclv
            ((stepsIsLeaderIff crypto (addr := addr) codec st dest node hdinv).2 hl)
        rotate_right
        · have h := stepsSpecOfCertFromLeader crypto (addr := addr) codec st dest node
            hdinv rt.sys.verify (fun d sig u => by rw [hvlt _ d sig (nodeInvar_leader hdinv)]) msg
            sigs hfl
          first | exact h | simpa [validator] using h
        · by_cases hq : node.vproof.isSome = true
          · exact Or.inl (by simpa [ndDIH] using hq)
          · obtain ⟨hp1, hp2⟩ := hcok (by simpa using hq)
            exact Or.inr ⟨hp1, by simpa [RelayedVoteAPI.checkViewProof,
              EphemeralVoteAPI.checkViewProof,
              RuntimeLibrary.futureOptionBool] using hp2⟩
        · simp [privateCheckCertificate, interpretPrivate, hcver]
      have hCD : AbstractRelayedVote.MessageCertificateDormantOk
          (validator crypto codec) crypto codec
          (ProofBuilder.interpretStateExtra codec cparams interpretExtra
              interpretNode st).extra
          st.nodes.length (ndDIH st r node)
          { base := .local_ dest ctx (.message created src msg presigs),
              abs := abs } := by
        simp only [AbstractRelayedVote.MessageCertificateDormantOk,
          EnumeratedNetwork.transitionEvent, ProofBuilder.interpretStateExtra,
          interpretExtra]
        exact hacc
      simp only [hD, hCD, ↓reduceIte]
      have hdc : (validator crypto codec).decodeCert msg sigs =
          some (cvd, cvs, cproof) := by
        simp [validator, decodeCertAnyway, hcd]
      simp only [hdc, Option.get!_some]
      simp only [ndDIH]
      congr 1
      · simp only [ndDIH] at hrecv
        rw [hrecv]
        by_cases hc : ctxok = true
        · simp only [hc, ↓reduceIte]
          have hsv : SignedVotesInvar codec st := (hcx hc).2.1
          obtain ⟨hfwd, -, val', hver', hsend0⟩ :=
            ndDRecvCert crypto (addr := addr) codec cparams st h1 h2 dest hd hs hsv r msg sigs
              cvd cvs cproof hcd _ hacc
          have hvv : val' = cval := by
            rw [hcver] at hver'; exact (Option.some.inj hver').symm
          subst hvv
          have hR : AbstractRelayedVote.MessageCertificateReceiveOk
              (validator crypto codec) crypto codec
              (AbstractRelayedVote.computeSend
                (ProofBuilder.interpretStateExtra codec cparams interpretExtra
                    interpretNode st).nodes)
              (ProofBuilder.interpretStateExtra codec cparams interpretExtra
                  interpretNode st).extra
              st.nodes.length (ndDIH st r node)
              { base := .local_ dest ctx (.message created src msg presigs),
                  abs := abs } := by
            simp only [AbstractRelayedVote.MessageCertificateReceiveOk,
              EnumeratedNetwork.transitionEvent,
                  ProofBuilder.interpretStateExtra,
              interpretExtra]
            exact hfwd hcn
          simp only [ndDIH, ProofBuilder.interpretStateExtra, interpretExtra]
            at hR hsend0 ⊢
          rw [hcert']
          simp only [Option.isSome_some, ↓reduceIte, Option.get!_some]
          have hs0 : AbstractRelayedVote.computeSend
              (ProofBuilder.interpretNodes interpretNode codec cparams st) =
                some val' := by
            simpa [ProofBuilder.interpretStateExtra] using hsend0
          simp only [hcn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            at hR ⊢
          rw [if_pos hR, hs0]
          rfl
        · simp only [Bool.not_eq_true] at hc
          simp only [hc]
          simp

theorem ndDNextNodesAt {ES ET N C Nonce : Type}
    (f : ProofBuilder.AbstractState ES N →
      AbstractNetwork.Transition C Nonce ET → NodeID → N → N)
    (s : ProofBuilder.AbstractState ES N)
    (tr : AbstractNetwork.Transition C Nonce ET) (i : Nat) :
    (ProofBuilder.nextNodes f s tr)[i]! = (s.nodes[i]!).map (f s tr i) := by
  by_cases hi : i < s.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.nextNodes] using hi),
        getElem!_pos _ i hi]
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen]
    cases s.nodes[i] <;> rfl
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.nextNodes] using hi),
        getElem!_neg _ i hi]
    rfl

theorem ndDInterpNodesAt (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (i : Nat) :
    (ProofBuilder.interpretNodes interpretNode codec cparams st)[i]! =
      (st.nodes[i]!).map (interpretNodeHelper codec st i) := by
  by_cases hi : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.interpretNodes] using hi),
      getElem!_pos _ i hi]
    simp only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen]
    cases st.nodes[i] <;> rfl
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.interpretNodes] using hi),
      getElem!_neg _ i hi]
    rfl

theorem ndDListExt {T : Type} [Inhabited T] (a b : List T)
    (hl : a.length = b.length)
    (h : ∀ i, i < a.length → a[i]! = b[i]!) : a = b := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  rwa [getElem!_pos a i h1, getElem!_pos b i h2] at this

theorem ndDInterpParams {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :
    interpretParams (EnumeratedNetwork.nextState crypto addr
            ((RelayedVoteImplementation.program).handle codec) st tr).nodes
      = interpretParams st.nodes := by
  have hsh := (next_honest crypto (addr := addr) codec st tr).2
  have hl := next_length crypto (addr := addr) codec st tr
  have hs := next_is_some crypto (addr := addr) codec st tr
  have hp := fun i => nextNode_params crypto (addr := addr) codec st tr i
  simp only [interpretParams, hsh, hl, hs, hp]

theorem ndDNodeExt (a b : AbstractRelayedVote.Node) (h1 : a.vproof = b.vproof)
    (h2 : a.send = b.send) (h3 : a.recv = b.recv) (h4 : a.retired = b.retired) :
      a = b := by
  cases a; cases b; simp_all

theorem nnaRetired {Private Message Nonce : Type}
    (vv : AbstractRelayedVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (send : Option ViewValue) (ex : AbstractRelayedVote.ExtraState Private)
    (size : NodeID) (time : Time)
    (tr : AbstractRelayedVote.Transition Private Nonce)
    (node : AbstractRelayedVote.Node) (ctxok : Bool)
    (h : ¬ AbstractRelayedVote.Retiring time tr) :
    (AbstractRelayedVote.nextNodeActive vv crypto codec send ex size time tr
      node ctxok).retired =
      node.retired ∧ (¬ AbstractRelayedVote.InterruptSendOk node tr →
      (AbstractRelayedVote.nextNodeActive vv crypto codec send ex size time tr
        node ctxok).send = node.send) := by
  unfold AbstractRelayedVote.nextNodeActive
  simp only [h, ↓reduceIte]
  constructor
  · split_ifs <;> (try split) <;> (try split) <;> rfl
  · intro hs
    simp only [hs, ↓reduceIte]
    split_ifs <;> (try split) <;> (try split) <;> rfl

noncomputable def specNodeNext {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :
    AbstractRelayedVote.Node :=
  let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
    interpretNode st
  let ftr := NetworkAbstraction.filterTransition st tr
  let atr : AbstractRelayedVote.Transition Private Nonce :=
    { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }
  match tr with
  | .local_ dest _ _ =>
    AbstractRelayedVote.nextNodeLocal (validator crypto codec) crypto codec
      (AbstractRelayedVote.computeSend ast.nodes) ast.extra
        ast.nodes.length ast.time atr
      (interpretNode codec cparams st dest st.nodes[dest]!.get!)
  | .global _ => default

noncomputable def implNodeNext {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :
    AbstractRelayedVote.Node :=
  let st' := EnumeratedNetwork.nextState crypto addr
    ((RelayedVoteImplementation.program).handle codec) st tr
  match tr with
  | .local_ dest _ _ => interpretNode codec cparams st' dest
      st'.nodes[dest]!.get!
  | .global _ => default

theorem node_next_retiring {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : match tr with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h4 : CRetiring st tr) :
    implNodeNext crypto addr codec cparams st tr =
        specNodeNext crypto addr codec cparams st tr := by
  cases tr with
  | global g => exact h3.elim
  | local_ dest ctx l =>
  obtain ⟨hd, hsd⟩ := h3
  obtain ⟨hnode', hsig', hsb⟩ :=
      retiringStep_facts crypto (addr := addr) codec st dest ctx l h1 h4 hd hsd
  obtain ⟨hr, ht⟩ := h4
  have hd' : dest < (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec)
      st (.local_ dest ctx l)).nodes.length := by rw [next_length]; exact hd
  have hsd' : (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec)
      st (.local_ dest ctx l)).nodes[dest]!.isSome =
        true := by rw [next_is_some]; exact hsd
  set node := st.nodes[dest]!.get! with hnode
  have hf : NetworkAbstraction.filterTransition st
      (EnumeratedNetwork.Transition.local_ dest ctx l :
          EnumeratedNetwork.Transition
          RelayedVoteAPI.Context Nonce) =
      .local_ dest ctx l := by simp [NetworkAbstraction.filterTransition]
  simp only [implNodeNext, specNodeNext, hf, AbstractRelayedVote.nextNodeLocal]
  set st' := EnumeratedNetwork.nextState crypto addr
    ((RelayedVoteImplementation.program).handle codec) st
    (.local_ dest ctx l) with hst'
  set atr : AbstractRelayedVote.Transition Private Nonce :=
    { base := .local_ dest ctx l, abs := interpretTransition crypto addr codec
        cparams st (.local_ dest ctx l) }
    with hatr
  rw [← hnode]
  have hRO :
      AbstractRelayedVote.RetireOk (interpretNode codec cparams st dest node)
      atr := by simp [atr, AbstractRelayedVote.RetireOk, hr]
  have hRet : AbstractRelayedVote.Retiring
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
          interpretNode st).time atr := by
    simp only [atr, AbstractRelayedVote.Retiring,
        ProofBuilder.interpretStateExtra]
    exact ⟨hr, by cases l <;> simp_all⟩
  simp only [hRO, ↓reduceIte, AbstractRelayedVote.nextNodeActive, hRet]
  have hlsend : sendOf codec st' dest st'.nodes[dest]!.get! =
      chooseVote codec (signedBy st dest) dest := by
    rw [hnode', ← hsb]; simp [sendOf, RelayedVoteImplementation.init]
  have habs :
      (interpretTransition crypto addr codec cparams st (.local_ dest ctx l)).send =
      sendOf codec st' dest st'.nodes[dest]!.get! := by
    simp only [interpretTransition, nextSend, ← hst', hd', hsd',
        and_self, ↓reduceIte]
  have habsr : (interpretTransition crypto addr codec cparams st
      (.local_ dest ctx l)).retired =
      decide (RetiredOf codec st' dest st'.nodes[dest]!.get!) := by
    simp only [interpretTransition, NextRetired, ← hst', hd', hsd', true_and]
  have hkeep : ¬ AbstractRelayedVote.Broken
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
          interpretNode st).extra
      (interpretNode codec cparams st dest node) atr → SignedVotesInvar codec st := by
    intro hk
    have := (not_or.1 hk).1
    simpa [ProofBuilder.interpretStateExtra, interpretExtra] using this
  have hmemv : ∀ v, node.send = some v →
      ({ src := dest, msg := codec.enc
          (.rawVote v) } : EnumeratedNetwork.Envelope) ∈
        st.sched.signed := by
    intro v hs
    have := (h2.1 dest ⟨hd, hsd⟩).2.2.2.2.2.1 (by rw [← hnode, hs]; rfl)
    rw [← hnode, hs] at this
    exact this
  apply ndDNodeExt
  · simp only [interpretNode, interpretNodeHelper, hnode']; rfl
  · rw [show (interpretNode codec cparams st' dest st'.nodes[dest]!.get!).send =
      sendOf codec st' dest st'.nodes[dest]!.get! from rfl]
    by_cases hk : AbstractRelayedVote.Broken
        (ProofBuilder.interpretStateExtra codec cparams interpretExtra
            interpretNode st).extra
        (interpretNode codec cparams st dest node) atr
    · simp only [hk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact habs.symm
    · simp only [hk, decide_false, Bool.not_false, ↓reduceIte]
      show _ = sendOf codec st dest node
      have hsv := hkeep hk
      cases hs : node.send with
      | none => rw [hlsend]; simp [sendOf, hs]
      | some v =>
        have hsend :
            (sendOf codec st dest node) = some v := by simp [sendOf, hs]
        rw [hsend]
        have h2' :=
            reachable_invar crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 h2
        have hsv' := reachable_signedVotesInvar crypto (addr := addr) codec cparams st
          (.local_ dest ctx l) h1 h2 hsv (fun _ => hr)
        have hsig : SignedVote codec st' dest v := by
          show _ ∈ st'.sched.signed
          rw [hsig']; exact hmemv v hs
        exact sendOf_signed crypto (addr := addr) codec st' dest v h1 h2'.1 h2'.2.1 hsv'
            ⟨hd', hsd'⟩ hsig
  · simp only [interpretNode, interpretNodeHelper, hnode']; rfl
  · rw
      [show
        (interpretNode codec cparams st' dest st'.nodes[dest]!.get!).retired =
      decide (RetiredOf codec st' dest st'.nodes[dest]!.get!) from rfl]
    by_cases hk : AbstractRelayedVote.Broken
        (ProofBuilder.interpretStateExtra codec cparams interpretExtra
            interpretNode st).extra
        (interpretNode codec cparams st dest node) atr
    · simp only [hk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact habsr.symm
    · simp only [hk, decide_false, Bool.not_false, ↓reduceIte]
      show _ = (decide (RetiredOf codec st dest node) ||
          (sendOf codec st dest node).isSome)
      have hro' : RetiredOf codec st' dest st'.nodes[dest]!.get! ↔
          (chooseVote codec (signedBy st dest) dest).isSome = true := by
        simp only [RetiredOf, hnode', ← hsb, RelayedVoteImplementation.init,
          Option.isNone_none, true_and]
      have hro2 : decide (RetiredOf codec st' dest st'.nodes[dest]!.get!) =
          (chooseVote codec (signedBy st dest) dest).isSome := by
        simp only [hro']; simp
      rw [hro2]
      cases hs : node.send with
      | none =>
        simp only [RetiredOf, sendOf, hs, Option.isNone_none, true_and,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        cases (chooseVote codec (signedBy st dest) dest).isSome <;> simp
      | some v =>
        have hmem := (mem_signedBy st dest _).2 ⟨hmemv v hs, rfl⟩
        have hc := (chooseVote_spec codec _ dest).1.2 ⟨v, hmem⟩
        simp only [hc, sendOf, hs, Option.isSome_some, ↓reduceIte, Bool.or_true]

theorem node_nextSend_retired {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : match tr with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h4 : ¬ CRetiring st tr) :
    (implNodeNext crypto addr codec cparams st tr).send =
        (specNodeNext crypto addr codec cparams st tr).send ∧
    (implNodeNext crypto addr codec cparams st tr).retired =
      (specNodeNext crypto addr codec cparams st tr).retired := by
  cases tr with
  | global g => exact h3.elim
  | local_ dest ctx l =>
  obtain ⟨hd, hsd⟩ := h3
  have hd' : dest < (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec)
      st (.local_ dest ctx l)).nodes.length := by rw [next_length]; exact hd
  have hsd' : (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec)
      st (.local_ dest ctx l)).nodes[dest]!.isSome =
        true := by rw [next_is_some]; exact hsd
  set node := st.nodes[dest]!.get! with hnode
  have hf : NetworkAbstraction.filterTransition st
      (EnumeratedNetwork.Transition.local_ dest ctx l :
          EnumeratedNetwork.Transition
          RelayedVoteAPI.Context Nonce) =
      .local_ dest ctx l := by simp [NetworkAbstraction.filterTransition]
  simp only [implNodeNext, specNodeNext, hf, AbstractRelayedVote.nextNodeLocal]
  set st' := EnumeratedNetwork.nextState crypto addr
    ((RelayedVoteImplementation.program).handle codec) st
    (.local_ dest ctx l) with hst'
  set atr : AbstractRelayedVote.Transition Private Nonce :=
    { base := .local_ dest ctx l, abs := interpretTransition crypto addr codec
        cparams st (.local_ dest ctx l) }
    with hatr
  rw [← hnode]
  have habs :
      (interpretTransition crypto addr codec cparams st (.local_ dest ctx l)).send =
      sendOf codec st' dest st'.nodes[dest]!.get! := by
    simp only [interpretTransition, nextSend, ← hst', hd', hsd',
        and_self, ↓reduceIte]
  have habsr : (interpretTransition crypto addr codec cparams st
      (.local_ dest ctx l)).retired =
      decide (RetiredOf codec st' dest st'.nodes[dest]!.get!) := by
    simp only [interpretTransition, NextRetired, ← hst', hd', hsd', true_and]
  rw [show (interpretNode codec cparams st' dest st'.nodes[dest]!.get!).send =
      sendOf codec st' dest st'.nodes[dest]!.get! from rfl,
    show (interpretNode codec cparams st' dest st'.nodes[dest]!.get!).retired =
      decide (RetiredOf codec st' dest st'.nodes[dest]!.get!) from rfl]
  by_cases hk : AbstractRelayedVote.Broken
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
          interpretNode st).extra
      (interpretNode codec cparams st dest node) atr
  · simp only [hk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨habs.symm, habsr.symm⟩
  simp only [hk, decide_false, Bool.not_false, ↓reduceIte]
  have hRO :
      AbstractRelayedVote.RetireOk (interpretNode codec cparams st dest node)
      atr := by by_contra h; exact hk (Or.inr ⟨trivial, h⟩)
  simp only [hRO, ↓reduceIte]
  have hnRet : ¬ AbstractRelayedVote.Retiring
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
          interpretNode st).time atr := by
    intro h
    obtain ⟨a, b⟩ := h
    exact h4 ⟨a, by cases l <;> simp_all [ProofBuilder.interpretStateExtra]⟩
  obtain ⟨hNR, hNS⟩ :=
    nnaRetired (validator crypto codec) crypto codec _ _ _ _ atr
    (interpretNode codec cparams st dest node) _ hnRet
  rw [hNR]
  by_cases hok : EnumeratedNetwork.TransitionOk st
      (EnumeratedNetwork.Transition.local_ dest ctx l :
      EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
  swap
  ·
    have hl : ∃ t, l = .timeout t := by
      cases l with
      | timeout t => exact ⟨t, rfl⟩
      | interrupt => exact absurd ⟨hd, hsd, trivial⟩ hok
      | message => exact absurd ⟨hd, hsd, trivial⟩ hok
    obtain ⟨t, rfl⟩ := hl
    have hns : st'.nodes = st.nodes ∧ st'.sched.signed = st.sched.signed := by
      simp only
          [st', EnumeratedNetwork.nextState, hok,
              not_false_eq_true, ↓reduceDIte]
      refine ⟨by first | rfl | trivial, invBSchedHandleSigned _ _⟩
    have hSO : sendOf codec st' dest st'.nodes[dest]!.get! =
        sendOf codec st dest node := by
      simp only [sendOf, signedBy, hns.1, hns.2, hnode]
    have hRT : RetiredOf codec st' dest st'.nodes[dest]!.get! ↔
        RetiredOf codec st dest node := by
      simp only [RetiredOf, signedBy, hns.1, hns.2, hnode]
    refine ⟨?_, ?_⟩
    · rw [hSO, hNS (by simp [AbstractRelayedVote.InterruptSendOk, atr])]; rfl
    · simp only [hRT]; rfl
  have hr : ctx.retire () = false := by
    cases hc : ctx.retire ()
    · rfl
    · exfalso; apply h4
      simp only [EnumeratedNetwork.TransitionOk] at hok
      exact ⟨hc, by cases l <;> simp_all⟩
  have hnret : ¬ RetiredOf codec st dest node := by
    intro hro
    have := hRO
    simp only [atr, AbstractRelayedVote.RetireOk, interpretNode,
      interpretNodeHelper, hro, decide_true, true_implies, hr] at this
    exact absurd this (by simp)
  have hret0 : (interpretNode codec cparams st dest node).retired = false := by
    simp [interpretNode, interpretNodeHelper, hnret]
  rw [hret0]
  obtain ⟨hn', -⟩ := nextState_ok crypto (addr := addr) codec st dest ctx l hok
  have hget : st'.nodes[dest]!.get! =
      (RelayedVoteImplementation.handleHelper codec node
      (stepRt crypto st (.local_ dest ctx l) dest ctx)).1 := by
    simp only [st', hn']
    rw [getElem!_pos _ dest (by simpa using hd)]; simp [hnode]
  obtain ⟨-, -, -, f5, f6⟩ :=
      stepRt_facts crypto st (.local_ dest ctx l) dest ctx
  have hr' : (stepRt crypto st (.local_ dest ctx l) dest ctx).ctx.retire () =
      false := by rw [f5]; exact hr
  cases hs : node.send with
  | some v =>
    have hs' : st'.nodes[dest]!.get!.send = some v := by
      rw [hget, handle_send _ _ _ hr' (by rw [hs]; rfl), hs]
    have hSO : sendOf codec st' dest st'.nodes[dest]!.get! = some v := by
      unfold sendOf; rw [ite_eq_left (by rw [hs']; rfl), hs']
    have hRT : ¬ RetiredOf codec st' dest st'.nodes[dest]!.get! := fun h => by
      have h' := h.1; rw [hs'] at h'; simp at h'
    refine ⟨?_, decide_eq_false hRT⟩
    rw [hSO, hNS ?_]
    · simp [interpretNode, interpretNodeHelper, sendOf, hs]
    · simp [AbstractRelayedVote.InterruptSendOk, atr, interpretNode,
        interpretNodeHelper, sendOf, hs]
  | none =>
    have hch : chooseVote codec (signedBy st dest) dest = none := by
      cases hc : chooseVote codec (signedBy st dest) dest with
      | none => rfl
      | some w => exact absurd ⟨by simp [hs], by simp [hc]⟩ hnret
    have hasend : (interpretNode codec cparams st dest node).send = none := by
      simp [interpretNode, interpretNodeHelper, sendOf, hs, hch]
    by_cases hsend : st'.nodes[dest]!.get!.send.isSome = true
    ·
      rw [hget] at hsend
      obtain ⟨hevt, val, proof, hint, hval, -⟩ :=
          handle_new_send codec node _ hs hsend
      rw [f6] at hevt
      rw [f5] at hint
      have hli : l = .interrupt := by
        cases l <;> simp_all [EnumeratedNetwork.transitionEvent]
      subst hli
      have hSO : sendOf codec st' dest st'.nodes[dest]!.get! = some val := by
        rw [hget]; simp [sendOf, hval]
      have hRT : ¬ RetiredOf codec st' dest st'.nodes[dest]!.get! := by
        rw [hget]; simp [RetiredOf, hval]
      refine ⟨?_, decide_eq_false hRT⟩
      rw [hSO]
      unfold AbstractRelayedVote.nextNodeActive
      have hW : ¬ AbstractRelayedVote.InterruptWakeOk
          (interpretNode codec cparams st dest node) atr := by
        simp [AbstractRelayedVote.InterruptWakeOk, atr, hint]
      have hS : AbstractRelayedVote.InterruptSendOk
          (interpretNode codec cparams st dest node) atr := by
        simp only [AbstractRelayedVote.InterruptSendOk, atr, hasend, hint]; simp
      simp only [hnRet, hW, hS, ↓reduceIte, atr, hint]
    ·
      have hnone : st'.nodes[dest]!.get!.send.isNone =
          true := by simpa using hsend
      have hsb := signedBy_unchanged crypto (addr := addr) codec st _ h1 dest ⟨hd, hsd⟩ hnone
      have hSO : sendOf codec st' dest st'.nodes[dest]!.get! = none := by
        unfold sendOf; rw [ite_eq_right hsend, hsb, hch]
      have hRT : ¬ RetiredOf codec st' dest st'.nodes[dest]!.get! :=
        fun h => by have h' := h.2; rw [hsb, hch] at h'; simp at h'
      refine ⟨?_, decide_eq_false hRT⟩
      rw [hSO]
      by_cases hS : AbstractRelayedVote.InterruptSendOk
          (interpretNode codec cparams st dest node) atr
      · exfalso
        simp only [AbstractRelayedVote.InterruptSendOk, atr] at hS
        obtain ⟨hli, -, hsnd⟩ := hS
        cases l with
        | interrupt =>
          cases hc : ctx.interrupt () with
          | send val proof =>
            apply hsend
            rw [hget, stepsHandleActive codec node _ hr']
            simp [RelayedVoteImplementation.handleActive, stepRt,
              Runtime.Input.atNodes, EnumeratedNetwork.transitionEvent, hc,
              hs]
          | _ => rw [hc] at hsnd; exact hsnd
        | _ => exact hli
      · rw [hNS hS, hasend]

theorem ndDNodeNextVR {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (dest : Nat) (ctx : RelayedVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hd : dest < st.nodes.length) (hsd : st.nodes[dest]!.isSome = true)
    (h4 : ¬ CRetiring st (.local_ dest ctx l))
    :
    (implNodeNext crypto addr codec cparams st (.local_ dest ctx l)).vproof =
      (specNodeNext crypto addr codec cparams st (.local_ dest ctx l)).vproof ∧
    (implNodeNext crypto addr codec cparams st (.local_ dest ctx l)).recv =
      (specNodeNext crypto addr codec cparams st (.local_ dest ctx l)).recv := by
  have hd' : dest < (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec)
      st (.local_ dest ctx l)).nodes.length := by rw [next_length]; exact hd
  have hsd' : (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec)
      st (.local_ dest ctx l)).nodes[dest]!.isSome =
        true := by rw [next_is_some]; exact hsd
  set node := st.nodes[dest]!.get! with hnode
  have hf : NetworkAbstraction.filterTransition st
      (EnumeratedNetwork.Transition.local_ dest ctx l :
          EnumeratedNetwork.Transition
          RelayedVoteAPI.Context Nonce) =
      .local_ dest ctx l := by simp [NetworkAbstraction.filterTransition]
  simp only [implNodeNext, specNodeNext, hf, AbstractRelayedVote.nextNodeLocal]
  set st' := EnumeratedNetwork.nextState crypto addr
    ((RelayedVoteImplementation.program).handle codec) st
    (.local_ dest ctx l) with hst'
  set atr : AbstractRelayedVote.Transition Private Nonce :=
    { base := .local_ dest ctx l, abs := interpretTransition crypto addr codec
        cparams st (.local_ dest ctx l) }
    with hatr
  rw [← hnode]
  have hnRet : ¬ AbstractRelayedVote.Retiring
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
          interpretNode st).time atr := by
    intro h
    obtain ⟨a, b⟩ := h
    exact h4 ⟨a, by cases l <;> simp_all [ProofBuilder.interpretStateExtra]⟩
  have hrecvAbs :
      (interpretTransition crypto addr codec cparams st (.local_ dest ctx l)).recv =
      (interpretNodeHelper codec st' dest st'.nodes[dest]!.get!).recv := by
    simp only [interpretTransition, nextRecv, ← hst', hd', hsd',
        and_self, ↓reduceIte]
  have hpar : interpretParams st'.nodes = interpretParams st.nodes :=
      ndDInterpParams crypto (addr := addr) codec st _
  by_cases hok : EnumeratedNetwork.TransitionOk st
      (EnumeratedNetwork.Transition.local_ dest ctx l :
      EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
  swap
  ·
    have hl : ∃ t, l = .timeout t := by
      cases l with
      | timeout t => exact ⟨t, rfl⟩
      | interrupt => exact absurd ⟨hd, hsd, trivial⟩ hok
      | message => exact absurd ⟨hd, hsd, trivial⟩ hok
    obtain ⟨t, rfl⟩ := hl
    have hns : st'.nodes = st.nodes ∧ st'.sched.signed = st.sched.signed := by
      simp only
          [st', EnumeratedNetwork.nextState, hok,
              not_false_eq_true, ↓reduceDIte]
      refine ⟨by first | rfl | trivial, invBSchedHandleSigned _ _⟩
    have hIN : interpretNode codec cparams st' dest st'.nodes[dest]!.get! =
        interpretNode codec cparams st dest node := by
      simp only [interpretNode, interpretNodeHelper, sendOf, RetiredOf,
        signedBy, hns.1, hns.2, hnode]
    have hIN' : interpretNodeHelper codec st' dest st'.nodes[dest]!.get! =
        interpretNode codec cparams st dest node := hIN
    rw [hIN]
    rw [hIN'] at hrecvAbs
    unfold AbstractRelayedVote.nextNodeActive
    simp only [hnRet, ↓reduceIte, atr, AbstractRelayedVote.InterruptWakeOk,
      AbstractRelayedVote.InterruptSendOk,
        AbstractRelayedVote.MessageVoteDormantOk,
      EnumeratedNetwork.transitionEvent]
    simp only [false_and, ↓reduceIte, hrecvAbs]
    split_ifs <;> simp
  have hr : ctx.retire () = false := by
    cases hc : ctx.retire ()
    · rfl
    · exfalso; apply h4
      simp only [EnumeratedNetwork.TransitionOk] at hok
      exact ⟨hc, by cases l <;> simp_all⟩
  obtain ⟨hn', -⟩ := nextState_ok crypto (addr := addr) codec st dest ctx l hok
  have hget : st'.nodes[dest]!.get! =
      (RelayedVoteImplementation.handleHelper codec node
      (stepRt crypto st (.local_ dest ctx l) dest ctx)).1 := by
    simp only [st', hn']
    rw [getElem!_pos _ dest (by simpa using hd)]; simp [hnode]
  obtain ⟨-, -, -, f5, f6⟩ :=
      stepRt_facts crypto st (.local_ dest ctx l) dest ctx
  have hr' : (stepRt crypto st (.local_ dest ctx l) dest ctx).ctx.retire () =
      false := by rw [f5]; exact hr
  set r := (interpretNode codec cparams st dest node).retired with hrdef
  have hnode0 : (if AbstractRelayedVote.RetireOk
      (interpretNode codec cparams st dest node) atr then
        interpretNode codec cparams st dest node
      else
        { vproof := (interpretNode codec cparams st dest node).vproof, send :=
            none,
          recv := (interpretNode codec cparams st dest node).recv,
          retired := (interpretNode codec cparams st dest node).retired }) =
            ndDIH st r node := by
    split_ifs with hRO
    · have hnret : ¬ RetiredOf codec st dest node := by
        intro hro
        have := hRO
        simp only [atr, AbstractRelayedVote.RetireOk, interpretNode,
          interpretNodeHelper, hro, decide_true, true_implies, hr] at this
        exact absurd this (by simp)
      apply ndDNodeExt <;> try rfl
      show sendOf codec st dest node = node.send
      cases hs : node.send with
      | some v => simp [sendOf, hs]
      | none =>
        unfold sendOf
        rw [ite_eq_right (by rw [hs]; simp)]
        cases hc : chooseVote codec (signedBy st dest) dest with
        | none => rfl
        | some w => exact absurd ⟨by simp [hs], by simp [hc]⟩ hnret
    · have hro : RetiredOf codec st dest node := by
        by_contra hro
        apply hRO
        simp [atr, AbstractRelayedVote.RetireOk, interpretNode,
            interpretNodeHelper, hro]
      apply ndDNodeExt <;> try rfl
      show none = node.send
      exact (Option.isNone_iff_eq_none.1 hro.1).symm
  rw [hnode0]
  set ctxok := ((ProofBuilder.interpretStateExtra codec cparams
      interpretExtra interpretNode st).extra.ctxok &&
        ((ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st).extra.ctxok && decide (AbstractRelayedVote.ContextStepOk
      (interpretNode codec cparams st dest node) atr) ||
      (interpretTransition crypto addr codec cparams st
          (EnumeratedNetwork.Transition.local_ dest ctx l)).ctxok))
    with hctxok
  have hcx : ctxok = true → CtxOk codec st := by
    intro hc
    simp only [hctxok, Bool.and_eq_true] at hc
    simpa [ProofBuilder.interpretStateExtra, interpretExtra] using hc.1
  have hlatch : ctxok = true → RetiredOf codec st dest st.nodes[dest]!.get! →
      (RelayedVoteImplementation.handleHelper codec st.nodes[dest]!.get!
        (stepRt crypto st (.local_ dest ctx l) dest ctx)).1.send =
          st.nodes[dest]!.get!.send →
      (RelayedVoteImplementation.handleHelper codec st.nodes[dest]!.get!
        (stepRt crypto st (.local_ dest ctx l) dest ctx)).1.cert.isNone =
          true := by
    intro hc hro hseq
    have hro0 : RetiredOf codec st dest node := hro
    rw [← hget]
    rw [← hget] at hseq
    have hcso : ¬ AbstractRelayedVote.ContextStepOk
        (interpretNode codec cparams st dest node) atr := by
      intro h
      have := h.2
      simp only [atr, AbstractRelayedVote.RetireOk, interpretNode,
        interpretNodeHelper, hro0, decide_true, true_implies, hr] at this
      exact absurd this (by simp)
    have hab : CtxOk codec st' := by
      simp only [hctxok, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, hcso, and_false, false_or] at hc
      have := hc.2
      simp only [interpretTransition, NextSendProofInvar] at this
      exact of_decide_eq_true this
    have hnone : st'.nodes[dest]!.get!.send.isNone =
        true := by rw [hseq]; exact hro.1
    have hsb := signedBy_unchanged crypto (addr := addr) codec st _ h1 dest ⟨hd, hsd⟩ hnone
    have hro' : RetiredOf codec st' dest st'.nodes[dest]!.get! :=
        ⟨hnone, by rw [hsb]; exact hro.2⟩
    exact (hab.2.2 dest ⟨hd', hsd'⟩ hro').2
  have hrecvC :
      (interpretTransition crypto addr codec cparams st (.local_ dest ctx l)).recv =
      (ndDIH st r
        (RelayedVoteImplementation.handleHelper codec st.nodes[dest]!.get!
        (stepRt crypto st (.local_ dest ctx l) dest ctx)).1).recv := by
    rw [hrecvAbs, ← hget]
    simp only [interpretNodeHelper, ndDIH, hpar]
  have hcore := ndDCore crypto (addr := addr) codec cparams st dest ctx l h1 h2 hd hsd r hr
    (interpretTransition crypto addr codec cparams st (.local_ dest ctx l)) ctxok
      hcx hlatch hrecvC
  rw [← hnode] at hcore
  rw [← hcore, ← hget]
  refine ⟨rfl, ?_⟩
  simp only [interpretNode, interpretNodeHelper, ndDIH, hpar]

theorem ndDReachableNodeNext {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st

    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition RelayedVoteAPI.Context Nonce
        (AbstractRelayedVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }

    let st' := EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'
    ast'.nodes = (ProofBuilder.next AbstractRelayedVote.TickOk
        (AbstractRelayedVote.nextBase (validator crypto codec) crypto codec)
        (AbstractRelayedVote.nextNode (validator crypto codec) crypto codec)
          ast atr).nodes := by
  intro ast ftr atr st' ast'
  have hlen : st'.nodes.length = st.nodes.length :=
      next_length crypto (addr := addr) codec st tr
  have hpar : interpretParams st'.nodes = interpretParams st.nodes :=
      ndDInterpParams crypto (addr := addr) codec st tr
  have hIH : ∀ i n, signedBy st' i = signedBy st i →
      interpretNodeHelper codec st' i n = interpretNodeHelper codec st i n := by
    intro i n h
    unfold interpretNodeHelper sendOf RetiredOf
    rw [h, hpar]
  have hlhs : ∀ i : Nat, ast'.nodes[i]! =
      Option.map (interpretNodeHelper codec st' i)
        (st'.nodes[i]! : Option SNode) :=
    fun i => ndDInterpNodesAt codec cparams st' i
  have hastl : ast.nodes.length = st.nodes.length :=
      interp_nodes_length codec cparams st
  have hast'l : ast'.nodes.length = st.nodes.length :=
    (interp_nodes_length codec cparams st').trans hlen
  have hastAt : ∀ i : Nat, ast.nodes[i]! =
      Option.map (interpretNodeHelper codec st i)
        (st.nodes[i]! : Option SNode) :=
    fun i => ndDInterpNodesAt codec cparams st i
  cases tr with
  | global g =>
    have hR : (ProofBuilder.next AbstractRelayedVote.TickOk
        (AbstractRelayedVote.nextBase (validator crypto codec) crypto codec)
        (AbstractRelayedVote.nextNode (validator crypto codec) crypto codec)
          ast atr).nodes = ast.nodes := by
      simp only [ProofBuilder.next, atr, ftr,
          NetworkAbstraction.filterTransition]
      split_ifs <;> (try split) <;> (try split) <;> first | rfl | simp_all
    rw [hR]
    have hn : st'.nodes = st.nodes := by
      rcases nextState_step crypto (addr := addr) codec st
          (.global g) with ⟨h, -⟩ | ⟨_, _, _, h, -⟩
      · exact h
      · cases h
    apply ndDListExt _ _ (by omega)
    intro i _
    rw [hlhs, hastAt, hn]
    have hsb := signedBy_other crypto (addr := addr) codec st (.global g) i h1 (by simp)
    cases st.nodes[i]! <;> simp [hIH i _ hsb]
  | local_ dest ctx l =>
    have hR : (ProofBuilder.next AbstractRelayedVote.TickOk
        (AbstractRelayedVote.nextBase (validator crypto codec) crypto codec)
        (AbstractRelayedVote.nextNode (validator crypto codec) crypto codec)
          ast atr).nodes =
        ProofBuilder.nextNodes
          (AbstractRelayedVote.nextNode (validator crypto codec) crypto codec)
          ast atr := by
      simp [ProofBuilder.next, atr, ftr, NetworkAbstraction.filterTransition]
    have hbase : atr.base = .local_ dest ctx l := by
      simp [atr, ftr, NetworkAbstraction.filterTransition]
    rw [hR]
    apply ndDListExt _ _ (by simp [ProofBuilder.nextNodes]; omega)
    intro i _
    rw [hlhs, ndDNextNodesAt, hastAt]
    have hatr : atr = ⟨.local_ dest ctx l,
        interpretTransition crypto addr codec cparams st (.local_ dest ctx l)⟩ := by
      simp [atr, ftr, NetworkAbstraction.filterTransition]
    have hNN : AbstractRelayedVote.nextNode ((validator crypto) codec) crypto
        codec ast atr i =
        fun n => if dest = i then
          AbstractRelayedVote.nextNodeLocal
            (validator crypto codec) crypto codec
            (AbstractRelayedVote.computeSend ast.nodes) ast.extra
              ast.nodes.length ast.time atr n
        else n := by
      funext n
      simp only [AbstractRelayedVote.nextNode,
          AbstractRelayedVote.nextNodeHelper, hbase]
    by_cases hi : dest = i
    · subst hi
      rw [hNN]
      simp only [↓reduceIte]
      cases hsn : st.nodes[dest]! with
      | none =>
        have : st'.nodes[dest]! = none := by
          have := next_is_some crypto (addr := addr) codec st (.local_ dest ctx l) dest
          rw [hsn] at this
          simpa using this
        rw [this]; rfl
      | some n =>
        have hd : dest < st.nodes.length := by
          by_contra hc
          rw [getElem!_neg st.nodes dest hc] at hsn
          cases hsn
        have hs : st.nodes[dest]!.isSome = true := by rw [hsn]; rfl
        have hn : st.nodes[dest]!.get! = n := by rw [hsn]; rfl
        have hs' : st'.nodes[dest]!.isSome = true := by
          rw [next_is_some]; exact hs
        obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.1 hs'
        rw [hn', hatr]
        simp only [Option.map_some]
        congr 1
        have hf : NetworkAbstraction.filterTransition st
            (EnumeratedNetwork.Transition.local_ dest ctx l :
                EnumeratedNetwork.Transition
                RelayedVoteAPI.Context Nonce) =
            .local_ dest ctx l := by simp [NetworkAbstraction.filterTransition]
        have hSpec : specNodeNext crypto addr codec cparams st (.local_ dest ctx l) =
            AbstractRelayedVote.nextNodeLocal
              (validator crypto codec) crypto codec
              (AbstractRelayedVote.computeSend ast.nodes) ast.extra
                ast.nodes.length ast.time
              ⟨.local_ dest ctx l, interpretTransition crypto addr codec cparams st
                  (.local_ dest ctx l)⟩
              (interpretNodeHelper codec st dest n) := by
          simp only [specNodeNext, hf, interpretNode, hn]; rfl
        have hImpl : implNodeNext crypto addr codec cparams st (.local_ dest ctx l) =
            interpretNodeHelper codec st' dest n' := by
          simp only [implNodeNext, interpretNode]
          show interpretNodeHelper codec st' dest st'.nodes[dest]!.get! = _
          rw [hn']; rfl
        rw [← hSpec, ← hImpl]
        by_cases hret : CRetiring st (.local_ dest ctx l)
        · exact node_next_retiring crypto (addr := addr) codec cparams st _ h1 h2
              (show _ ∧ _ from ⟨hd, hs⟩) hret
        · obtain ⟨e1, e2⟩ :=
            node_nextSend_retired crypto (addr := addr) codec cparams st _ h1 h2
            (show _ ∧ _ from ⟨hd, hs⟩)
            hret
          obtain ⟨e3, e4⟩ :=
              ndDNodeNextVR crypto (addr := addr) codec cparams st dest ctx l h1 h2 hd hs hret
          exact ndDNodeExt _ _ e3 e1 e4 e2
    · have hsame : st'.nodes[i]! = st.nodes[i]! := by
        rcases nextNode_at crypto (addr := addr) codec st (.local_ dest ctx l)
            i with h | ⟨_, _, h, -⟩
        · exact h
        · cases h; exact absurd rfl hi
      rw [hsame]
      rw [hNN]
      simp only [hi, ↓reduceIte]
      have hsb := signedBy_other crypto (addr := addr) codec st (.local_ dest ctx l) i h1
          (by simpa using hi)
      cases st.nodes[i]! <;> simp [hIH i _ hsb]

theorem reachable_node_next_vproof {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : match tr with
      | .local_ dest _ (.message _ _ _ _) => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | _ => False)
    (h4 : ¬ CRetiring st tr)
    :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st

    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition RelayedVoteAPI.Context Nonce
        (AbstractRelayedVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }

    let st' := EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'
    let lhs := ast'.nodes
    let rhs := (ProofBuilder.next AbstractRelayedVote.TickOk
      (AbstractRelayedVote.nextBase (validator crypto codec) crypto codec)
      (AbstractRelayedVote.nextNode (validator crypto codec) crypto codec) ast
        atr).nodes
    match tr with
    | .local_ dest _ _ =>
      dest < lhs.length ∧ lhs[dest]!.isSome = true ∧ dest < rhs.length ∧
          rhs[dest]!.isSome = true ∧
      lhs[dest]!.get!.vproof = rhs[dest]!.get!.vproof
    | .global _ => False := by
  intro ast ftr atr st' ast' lhs rhs
  have e : lhs = rhs := ndDReachableNodeNext crypto (addr := addr) codec cparams st tr h1 h2
  cases tr with
  | global g => exact h3.elim
  | local_ dest ctx l =>
  cases l with
  | message created src msg presigs =>
    obtain ⟨hd, hsd⟩ := h3
    have hl : dest < lhs.length := by
      simp only [lhs, ast', ProofBuilder.interpretStateExtra,
          interp_nodes_length]
      rw [next_length]; exact hd
    have hs : lhs[dest]!.isSome = true := by
      simp only [lhs, ast', ProofBuilder.interpretStateExtra]
      rw [(interp_nodesAt codec cparams st' dest).1, next_is_some]; exact hsd
    rw [← e]
    exact ⟨hl, hs, hl, hs, rfl⟩
  | _ => exact h3.elim

theorem reachable_node_nextRecv {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : match tr with
      | .local_ dest _ (.message _ _ _ _) => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | _ => False)
    (h4 : ¬ CRetiring st tr)
    :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st

    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition RelayedVoteAPI.Context Nonce
        (AbstractRelayedVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }

    let st' := EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'
    let lhs := ast'.nodes
    let rhs := (ProofBuilder.next AbstractRelayedVote.TickOk
      (AbstractRelayedVote.nextBase (validator crypto codec) crypto codec)
      (AbstractRelayedVote.nextNode (validator crypto codec) crypto codec) ast
        atr).nodes
    match tr with
    | .local_ dest _ _ =>
      dest < lhs.length ∧ lhs[dest]!.isSome = true ∧ dest < rhs.length ∧
          rhs[dest]!.isSome = true ∧
      lhs[dest]!.get!.recv = rhs[dest]!.get!.recv
    | .global _ => False := by
  intro ast ftr atr st' ast' lhs rhs
  have e : lhs = rhs := ndDReachableNodeNext crypto (addr := addr) codec cparams st tr h1 h2
  cases tr with
  | global g => exact h3.elim
  | local_ dest ctx l =>
  cases l with
  | message created src msg presigs =>
    obtain ⟨hd, hsd⟩ := h3
    have hl : dest < lhs.length := by
      simp only [lhs, ast', ProofBuilder.interpretStateExtra,
          interp_nodes_length]
      rw [next_length]; exact hd
    have hs : lhs[dest]!.isSome = true := by
      simp only [lhs, ast', ProofBuilder.interpretStateExtra]
      rw [(interp_nodesAt codec cparams st' dest).1, next_is_some]; exact hsd
    rw [← e]
    exact ⟨hl, hs, hl, hs, rfl⟩
  | _ => exact h3.elim

theorem reachable_node_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st

    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition RelayedVoteAPI.Context Nonce
        (AbstractRelayedVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }

    let st' := EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'
    ast'.nodes = (ProofBuilder.next AbstractRelayedVote.TickOk
        (AbstractRelayedVote.nextBase (validator crypto codec) crypto codec)
        (AbstractRelayedVote.nextNode (validator crypto codec) crypto codec)
          ast atr).nodes :=
  ndDReachableNodeNext crypto (addr := addr) codec cparams st tr h1 h2

theorem exCNodesEq {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : AbstractRelayedVote.State Private)
    (tr : AbstractRelayedVote.Transition Private Nonce) :
    AbstractRelayedVote.nextNodes (validator crypto codec)
      crypto codec st tr = ProofBuilder.nextNodes
        (AbstractRelayedVote.nextNode (validator crypto codec) crypto codec)
        st tr := by
  apply List.ext_getElem
  · simp only [AbstractRelayedVote.nextNodes_old, ProofBuilder.nextNodes,
        Dafny.Seq.length_gen]
    split
    · split <;> simp
    · rfl
  · intro i h1 h2
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen]
    simp only [AbstractRelayedVote.nextNode]
    rcases hb : tr.base with g | ⟨dest, ctx, l⟩
    · simp only [AbstractRelayedVote.nextNodes_old, hb] at h1 ⊢
      cases st.nodes[i] <;> simp [AbstractRelayedVote.nextNodeHelper, hb]
    · simp only [AbstractRelayedVote.nextNodes_old, hb] at h1 ⊢
      have hi :
          i < st.nodes.length := by simpa [ProofBuilder.nextNodes] using h2
      by_cases hv : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
      · simp only [hv, and_self, ↓reduceIte, List.getElem_set]
        by_cases hdi : dest = i
        · subst hdi
          rw [getElem!_pos st.nodes dest hi] at hv
          obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hv.2
          simp [hn, getElem!_pos st.nodes dest hi]
        · simp only [hdi, ↓reduceIte]
          cases st.nodes[i] <;>
              simp [AbstractRelayedVote.nextNodeHelper, hb, hdi]
      · simp only [hv, ↓reduceIte]
        cases hn : st.nodes[i] with
        | none => rfl
        | some n =>
          have hdi : dest ≠ i := by
            rintro rfl
            apply hv
            refine ⟨hi, ?_⟩
            rw [getElem!_pos st.nodes dest hi, hn]; rfl
          simp [AbstractRelayedVote.nextNodeHelper, hb, hdi]

theorem exCParamsEq {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :
    interpretParams (EnumeratedNetwork.nextState crypto addr
            ((RelayedVoteImplementation.program).handle codec) st tr).nodes
      = interpretParams st.nodes := by
  simp only [interpretParams, (next_honest crypto (addr := addr) codec st tr).2,
    next_length, next_is_some, nextNode_params crypto (addr := addr) codec st tr]

theorem exCLocalTime {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) (dest : Nat) (ctx : RelayedVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
        (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st
      (.local_ dest ctx l)).sched.time = st.sched.time := by
  have hsh : ∀ (s : EnumeratedNetwork.Schedule),
      (EnumeratedNetwork.schedHandle s
        (.local_ dest ctx l : EnumeratedNetwork.Transition
            RelayedVoteAPI.Context
        Nonce)).time = s.time := by
    intro s
    unfold EnumeratedNetwork.schedHandle
    split
    · simp
    · split <;> (try split) <;> simp
    · simp
  rcases nextState_step crypto (addr := addr) codec st (.local_ dest ctx l) with ⟨-, hs⟩ |
    ⟨dest', ctx', l', htr, -, -, -, -, hs⟩
  · rw [hs]; cases l <;> simp [hsh]
  · rw [hs]; simp only [EnumeratedNetwork.schedTransmit]; split <;> simp [hsh]

theorem exCFutureAllTrueIff (fs : List Future) :
    RuntimeLibrary.futureAllTrue fs () = true ↔ ∀ f ∈ fs, f () = true := by
  induction fs with
  | nil => simp [RuntimeLibrary.futureAllTrue, RuntimeLibrary.futureTrue]
  | cons f fs ih =>
    rw [RuntimeLibrary.futureAllTrue]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero,
      List.drop_succ_cons, List.drop_zero, List.mem_cons, forall_eq_or_imp]
    by_cases hf : f () = true
    · simp [hf, ih]
    · simp [hf]

theorem exCVerifyCertMono
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (v v' : Verifier) (n : Nat) (c : RelayedVoteImplementation.Certificate)
    (hv : ∀ a b d, v a b d () = true → v' a b d () = true)
    (h : (RelayedVoteImplementation.verifyCertificate codec v n c ()).isSome =
        true) : RelayedVoteImplementation.verifyCertificate codec v n c () =
      RelayedVoteImplementation.verifyCertificate codec v' n c () := by
  have key : RuntimeLibrary.futureAllTrue
      (RelayedVoteImplementation.asyncVerifyCertificateSigs codec v c) () =
        true →
      RuntimeLibrary.futureAllTrue
      (RelayedVoteImplementation.asyncVerifyCertificateSigs codec v' c) () =
        true := by
    simp only [exCFutureAllTrueIff,
      RelayedVoteImplementation.asyncVerifyCertificateSigs,
      Dafny.Seq.gen, List.mem_ofFn, forall_exists_index]
    intro hall f i hfi
    rw [← hfi]
    exact hv _ _ _ (hall _ i rfl)
  unfold RelayedVoteImplementation.verifyCertificate at h ⊢
  simp only [RuntimeLibrary.FutureOption.get_ite] at h ⊢
  split_ifs at h ⊢
  all_goals
    cases hd : codec.dec c.votedata with
    | none => simp [hd] at h
    | some m => cases m <;> simp_all

theorem exCMono {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :
    AbstractRelayedVote.CheckCertificateMonotonic
      (privateCheckCertificate crypto codec)
      (interpretPrivate st) (nextPrivate crypto addr codec st tr) := by
  intro cert h
  have hsub := (stepsSchedDelay crypto (addr := addr)
      ((RelayedVoteImplementation.program).handle codec) st tr).2
  simp only [privateCheckCertificate, interpretPrivate,
    nextPrivate, exCParamsEq,
    (next_honest crypto (addr := addr) codec st tr).2, next_length] at h ⊢
  by_cases hv : cert.view = (interpretParams st.nodes).view
  · simp only [hv, ne_eq, not_true_eq_false, ↓reduceIte] at h ⊢
    apply exCVerifyCertMono codec _ _ _ _ _ h
    intro a b d hab
    simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hab ⊢
    exact ⟨hab.1, fun hh => hsub (hab.2 hh)⟩
  · simp [hv] at h

theorem exCNextDeadlineEq (pst : Bool) (time delay : Nat) (dl : Option Nat)
    (send : Option ViewValue) (newsend deliv : Bool)
    (tr : AbstractRelayedVote.ExtraTransition Private)
    (hdel : deliv = true → tr.deadline = none)
    (hsome : deliv = false → pst = true →
      (send.isSome && dl.isSome || newsend) = true → tr.deadline.isSome = true)
    (hb : ∀ x, tr.deadline = some x → time ≤ x ∧ x ≤ time + 3 * delay + 3 ∧
        (dl.isSome = true → x ≤ dl.get!)) :
    AbstractRelayedVote.nextDeadline pst time delay dl send newsend deliv tr =
      tr.deadline := by
  unfold AbstractRelayedVote.nextDeadline
  cases hdv : deliv
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hd : tr.deadline with
    | none =>
      by_cases hp : pst = true
      · have hc : ¬ (send.isSome && dl.isSome || newsend) = true := by
          intro hc; have := hsome hdv hp hc; rw [hd] at this; simp at this
        simp only [Bool.or_eq_true, Bool.and_eq_true, not_or, not_and] at hc
        simp only [hp, Bool.and_true, Bool.true_and, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp_all
      · simp [hp]
    | some x =>
      obtain ⟨b1, b2, b3⟩ := hb x hd
      have hva : AbstractRelayedVote.ValidAcquireDeadline time delay tr := by
        simp only [AbstractRelayedVote.ValidAcquireDeadline, hd,
          Option.isSome_some, Option.get!_some]
        exact ⟨trivial, b1, b2⟩
      simp only [Option.isSome_some, Option.get!_some, true_and, hva,
          ↓reduceIte, b1]
      split_ifs <;> simp_all
      obtain ⟨-, h⟩ := ‹dl.isSome = true ∧ dl.get! < x›
      exact absurd h (Nat.not_lt.2 b3)
  · simp only [↓reduceIte]
    exact (hdel hdv).symm

theorem exCNextNodesLocal {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (dest : Nat) (ctx : RelayedVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    let tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce :=
      .local_ dest ctx l
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st
    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition RelayedVoteAPI.Context Nonce
        (AbstractRelayedVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }
    (ProofBuilder.next AbstractRelayedVote.TickOk
        (AbstractRelayedVote.nextBase (validator crypto codec) crypto codec)
        (AbstractRelayedVote.nextNode (validator crypto codec) crypto codec)
          ast atr).nodes =
      AbstractRelayedVote.nextNodes (validator crypto codec) crypto codec ast
        { base := tr, abs := interpretTransition crypto addr codec
            cparams st tr } := by
  intro tr ast ftr atr
  have hf : ftr = tr := by simp [ftr, tr, NetworkAbstraction.filterTransition]
  rw [exCNodesEq]
  simp only [ProofBuilder.next, atr, hf, tr]
  simp only [Bool.false_eq_true, false_and, ↓reduceIte]

theorem exCLeaderHoldsIff (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) :
    AbstractRelayedVote.LeaderHolds (interpretParams st.nodes)
      (ProofBuilder.interpretNodes interpretNode codec cparams st) ↔
    LeaderHoldsNodes st.nodes := by
  have hlen := stepsInterpLen codec cparams st
  have hat := interp_nodesAt codec cparams st
  simp only [AbstractRelayedVote.LeaderHolds, LeaderHoldsNodes, LeaderHonestNodes,
    interpretLeader, forall_honestNode_iff_get!, hlen]
  constructor
  · rintro ⟨⟨ln, hln, hr⟩, hv⟩
    obtain ⟨hl, hs, e⟩ := honestNode_iff_get!.1 hln
    rw [hlen] at hl
    rw [(hat _).1] at hs
    rw [(hat _).2 hs] at e
    subst e
    refine ⟨⟨hl, hs⟩, ?_, fun i hi his => ?_⟩
    · simp only [interpretNodeHelper] at hr
      split at hr
      · assumption
      · simp at hr
    · have := hv i ⟨hi, by rw [(hat i).1]; exact his⟩
      rwa [(hat i).2 his] at this
  · rintro ⟨⟨hl, hs⟩, hc, hv⟩
    refine ⟨⟨_, honestNode_iff_get!.2 ⟨by rw [hlen]; exact hl,
      by rw [(hat _).1]; exact hs, rfl⟩, ?_⟩, fun i ⟨hi, his⟩ => ?_⟩
    · rw [(hat _).2 hs]; simp only [interpretNodeHelper, hc, ↓reduceIte,
        Option.isSome_some]
    · rw [(hat i).1] at his
      rw [(hat i).2 his]; exact hv i hi his

theorem exCDeadlineFacts (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) :
    let N := ProofBuilder.interpretNodes interpretNode codec cparams st
    let s0 := AbstractRelayedVote.computeSend N
    (¬ CtxOk codec st → interpretDeadline codec cparams st = none) ∧
    (AbstractRelayedVote.AllDelivered N → interpretDeadline codec
        cparams st = none) ∧
    (¬ (s0.isSome = true ∧ (AbstractRelayedVote.UnanimousSend N s0 ∨
        LeaderHoldsNodes st.nodes)) →
      interpretDeadline codec cparams st = none) ∧
    (CtxOk codec st → ¬ AbstractRelayedVote.AllDelivered N →
      StableOk codec st → s0.isSome = true →
      (AbstractRelayedVote.UnanimousSend N s0 ∨ LeaderHoldsNodes st.nodes) →
      LeaderHonestNodes st.nodes →
        (interpretDeadline codec cparams st).isSome = true) := by
  intro N s0
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h1 h2 h3 h4 h5 h6 => ?_⟩
  · simp [interpretDeadline, h]
  · simp only [interpretDeadline]
    split_ifs <;> rfl
  · simp only [interpretDeadline]
    split_ifs <;> first | rfl | tauto
  · simp only [interpretDeadline]
    split_ifs <;> first | rfl | tauto

theorem exCExtraExt (a b : AbstractRelayedVote.ExtraState Private)
    (h1 : a.params = b.params) (h2 : a.priv = b.priv) (h3 : a.ctxok = b.ctxok)
    (h4 : a.pstable = b.pstable) (h5 : a.deadline = b.deadline)
    (h6 : a.broken = b.broken) : a = b := by
  cases a; cases b; simp_all

theorem bool_eq_and_of {a b c : Bool} (h : a = b) (hc : a = true → c = true) :
    a = (b && c) := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem certAtLeader_interp {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (hc : Codec.Invertible codec) (st : RelayedNetwork.State)
    (hinv : Invar crypto addr codec cparams st)
    (hse : SignedEnvelopesInvar codec st) :
    AbstractRelayedVote.CertAtLeader (interpretParams st.nodes)
      (ProofBuilder.interpretNodes interpretNode codec cparams st) := by
  have hlen := stepsInterpLen codec cparams st
  have hat := interp_nodesAt codec cparams st
  simp only [AbstractRelayedVote.CertAtLeader, hlen]
  intro ln hln i n hn hr
  obtain ⟨hl, hs, e⟩ := honestNode_iff_get!.1 hln
  obtain ⟨hil, his, ei⟩ := honestNode_iff_get!.1 hn
  rw [hlen] at hl hil
  rw [(hat _).1] at hs his
  rw [(hat _).2 hs] at e
  rw [(hat _).2 his] at ei
  subst e; subst ei
  have hci : st.nodes[i]!.get!.cert.isSome = true := by
    simp only [interpretNodeHelper] at hr
    split at hr
    · assumption
    · simp at hr
  have := leaderHoldsCert_of_invar crypto codec cparams hc st hinv hse hl hs i hil
    his hci
  simp only [interpretNodeHelper]
  split <;> simp_all [interpretLeader]

theorem exCProtocolStable {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hpls : SchedSigsSigned st.sched) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st

    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition RelayedVoteAPI.Context Nonce
        (AbstractRelayedVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }

    let st' := EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'

    ast'.extra.pstable = (ProofBuilder.next AbstractRelayedVote.TickOk
        (AbstractRelayedVote.nextBase (validator crypto codec) crypto codec)
        (AbstractRelayedVote.nextNode (validator crypto codec) crypto codec)
          ast atr).extra.pstable := by
  intro ast ftr atr st' ast'
  rcases tr with g | ⟨dest, ctx, l⟩
  · rw [exCNextGlobal]
    obtain ⟨q1, q2, q3, q4⟩ := exCQuietStep crypto (addr := addr) codec st (.global g) trivial
    have := exCExtraEq codec cparams st st' q1 q2 q3 q4
    show (interpretExtra codec cparams st').pstable =
        (interpretExtra codec cparams st).pstable
    rw [this]
  rw [exCNextLocal]
  have hlen := interp_nodes_length codec cparams st
  by_cases hv : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
  · have hv' : dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true := by
      refine ⟨?_, ?_⟩
      · show dest <
            (ProofBuilder.interpretNodes interpretNode codec cparams st).length
        rw [hlen]; exact hv.1
      · show (ProofBuilder.interpretNodes interpretNode codec cparams
            st)[dest]!.isSome = true
        rw [(interp_nodesAt codec cparams st dest).1]; exact hv.2
    simp only [ast] at hv'
    simp only [AbstractRelayedVote.nextBaseHelper_old, hv', and_self,
      not_true_eq_false, ↓reduceIte, AbstractRelayedVote.nextExtra]
    refine bool_eq_and_of ?_ ?_
    rotate_left
    ·
      intro hps
      have hst : StableOk codec st' := of_decide_eq_true (p := StableOk codec st') hps
      have hinv' := reachable_invar crypto (addr := addr) codec cparams st
        (.local_ dest ctx l) h1 h2
      have hc := certAtLeader_interp crypto (addr := addr) codec cparams h1 st'
        hinv' hst.2.1
      have hnn := reachable_node_next crypto (addr := addr) codec cparams st
        (.local_ dest ctx l) h1 h2
      have hnl := exCNextNodesLocal crypto (addr := addr) codec cparams st dest ctx l
      simp only at hnn hnl
      rw [hnl] at hnn
      rw [ndDInterpParams crypto (addr := addr) codec st (.local_ dest ctx l)] at hc
      apply decide_eq_true
      have hf : NetworkAbstraction.filterTransition st (.local_ dest ctx l) =
          .local_ dest ctx l := by
        simp [NetworkAbstraction.filterTransition]
      try simp only [atr, ftr, hf]
      rw [← hnn]
      exact hc
    have key : SendProofInvar st.nodes →
        AllHonestNodesTransmissionLive codec st.nodes st.sched.pendingm →
        PendingVotesInvar codec st → PendingCertificatesInvar codec st →
        SignedEnvelopesInvar codec st →
        ¬ CRetiring st (.local_ dest ctx l) →
        ((st.sched.stable = true ∧ AbstractRelayedVote.ValidContext
          ast.nodes ctx) ∨
          ¬ AbstractRelayedVote.PerturbProtocolStable (validator crypto codec)
            crypto codec ast
            { base := .local_ dest ctx l,
              abs := interpretTransition crypto addr codec cparams st
                (.local_ dest ctx l) }) →
        AllHonestNodesTransmissionLive codec st'.nodes st'.sched.pendingm := by
      intro hspi hlive hpv hpc hse hncr hcase
      simp only [ast, ProofBuilder.interpretStateExtra] at hcase
      apply exCLive crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 h2 hspi hpv
        hpc hse (fun i => not_retiringStep st _ hncr i) hlive
      · intro dest' ctx' created src msg presigs htr hd hds hs hss hsend
        simp only [EnumeratedNetwork.Transition.local_.injEq] at htr
        obtain ⟨rfl, rfl, rfl⟩ := htr
        rcases hcase with ⟨hstab, hvc⟩ | hnp
        · refine ⟨hstab, fun hv => ?_⟩
          have hsf := exCInterpFields codec cparams st src hs hss
          have := (AbstractRelayedVote.validContext_iff _ _).1 hvc src
              ⟨hsf.1, hsf.2.1⟩
          simp only [AbstractRelayedVote.ValidContextAt, hsf.2.2.2] at this
          exact this hv
        · exact absurd (exCPerturb crypto codec cparams st dest ctx _ _ hd hds
            (Or.inl ⟨created, src, msg, presigs, rfl, hs, hss, hsend⟩)) hnp
      · intro dest' ctx' val proof htr hd hds hint
        simp only [EnumeratedNetwork.Transition.local_.injEq] at htr
        obtain ⟨rfl, rfl, rfl⟩ := htr
        rcases hcase with ⟨hstab, -⟩ | hnp
        · exact hstab
        · exact absurd (exCPerturb crypto codec cparams st dest ctx _ _ hd hds
            (Or.inr (Or.inl ⟨rfl, val, proof, hint⟩))) hnp
      · intro dest' ctx' created src msg presigs htr hdl hd hds hcert'
        simp only [EnumeratedNetwork.Transition.local_.injEq] at htr
        obtain ⟨rfl, rfl, rfl⟩ := htr
        rcases hcase with ⟨hstab, -⟩ | hnp
        · exact hstab
        · refine absurd (exCPerturb crypto codec cparams st dest ctx _ _ hd hds
            (Or.inr (Or.inr ⟨created, src, msg, presigs, rfl, hdl, ?_⟩))) hnp
          have hnn := reachable_node_next crypto (addr := addr) codec cparams st
            (.local_ dest ctx (.message created src msg presigs)) h1 h2
          have hnl := exCNextNodesLocal crypto (addr := addr) codec cparams st
            dest ctx (.message created src msg presigs)
          simp only at hnn hnl
          rw [hnl] at hnn
          intro n hn
          try simp only at hn
          rw [← hnn] at hn
          exact exCRecvInterp codec cparams _ dest
            (by rw [next_is_some crypto (addr := addr) codec]; exact hds) hcert' n hn
      · exact hpls
    simp only [ast', ProofBuilder.interpretStateExtra, interpretExtra,
        interpretTransition]
    by_cases hL : StableOk codec st'
    · have hL'' : decide (ProtocolStable crypto addr codec st (.local_ dest ctx l)) =
          true := decide_eq_true hL
      have hL0 : decide (StableOk codec st') = true := decide_eq_true hL
      simp only [hL0, hL'', Bool.or_true, ite_self]
    · have hL'' : decide (ProtocolStable crypto addr codec st (.local_ dest ctx l)) =
          false := decide_eq_false hL
      have hL0 : decide (StableOk codec st') = false := decide_eq_false hL
      simp only [hL0, hL'', Bool.or_false]
      split
      next hc =>
        rw [eq_comm, Bool.eq_false_iff]
        intro hAB
        apply hL
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          Bool.not_eq_true', decide_eq_false_iff_not] at hAB hc
        obtain ⟨⟨hctx, -⟩, hnret⟩ := hc
        have hncr : ¬ CRetiring st (.local_ dest ctx l) := fun h => hnret (by
          obtain ⟨hr, ht⟩ := h
          simp only [AbstractRelayedVote.Retiring]
          exact ⟨hr, by cases l <;> simp_all⟩)
        have mk : StableOk codec st →
            AllHonestNodesTransmissionLive codec st'.nodes
            st'.sched.pendingm → StableOk codec st' := fun hP hl' =>
          ⟨hl', reachable_signedEnvelopesInvar crypto (addr := addr) codec cparams st _ h1
            h2 hP.2.1 hncr,
            fun evt => reachable_pendingVoteInvar crypto (addr := addr) codec st _ evt h1 h2.1
              (hP.2.2.1 evt) hncr,
            fun evt => reachable_pendingCertificateInvar crypto (addr := addr)
              codec st _ evt h1 h2.1 (hP.2.2.2 evt) hncr⟩
        rcases hAB with (⟨⟨hP, hS⟩, hV⟩ | ⟨hP, hQ⟩)
        · exact mk hP (key hctx.1 hP.1 hP.2.2.1 hP.2.2.2 hP.2.1 hncr
              (Or.inl ⟨hS, (of_decide_eq_true hV) trivial⟩))
        · exact mk hP (key hctx.1 hP.1 hP.2.2.1 hP.2.2.2 hP.2.1 hncr (Or.inr hQ))
      · rfl
  · have hv' :
        ¬ (dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true) := by
      intro h; apply hv
      refine ⟨?_, ?_⟩
      · have := h.1
        change dest <
            (ProofBuilder.interpretNodes interpretNode codec cparams st).length
            at this
        rw [hlen] at this; exact this
      · have := h.2
        change (ProofBuilder.interpretNodes interpretNode codec cparams
          st)[dest]!.isSome = true at this
        rw [(interp_nodesAt codec cparams st dest).1] at this; exact this
    simp only [ast] at hv'
    simp only [AbstractRelayedVote.nextBaseHelper_old, hv',
        not_false_eq_true, ↓reduceIte]
    obtain ⟨q1, q2, q3, q4⟩ :=
        exCQuietStep crypto (addr := addr) codec st (.local_ dest ctx l) hv
    have := exCExtraEq codec cparams st st' q1 q2 q3 q4
    show (interpretExtra codec cparams st').pstable =
        (interpretExtra codec cparams st).pstable
    rw [this]

theorem reachable_extra_nextProtocolStable_send {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : match tr with | .local_ _ _ _ => True | .global _ => False)
    (h4 : ¬ ((match tr with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) ∧ CRetiring st tr))
    (h5 :
      let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
      let ftr := NetworkAbstraction.filterTransition st tr
      let atr : AbstractNetwork.Transition RelayedVoteAPI.Context Nonce
          (AbstractRelayedVote.ExtraTransition Private) :=
        { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }
      ast.extra.ctxok = true ∧
        ((ast.extra.ctxok = true ∧ AbstractRelayedVote.ContextStepOk
          (nodeAt ast atr) atr) ∨ atr.abs.ctxok = true))
    (h6 : match tr with
      | .local_ _ ctx .interrupt =>
        (match ctx.interrupt () with | .send _ _ => True | _ => False)
      | _ => False)
    (hpls : SchedSigsSigned st.sched) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st

    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition RelayedVoteAPI.Context Nonce
        (AbstractRelayedVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }

    let st' := EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'

    ast'.extra.pstable = (ProofBuilder.next AbstractRelayedVote.TickOk
        (AbstractRelayedVote.nextBase (validator crypto codec) crypto codec)
        (AbstractRelayedVote.nextNode (validator crypto codec) crypto codec)
          ast atr).extra.pstable :=
  exCProtocolStable crypto (addr := addr) codec cparams st tr h1 h2 hpls

theorem reachable_extra_nextProtocolStable_message {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : match tr with | .local_ _ _ _ => True | .global _ => False)
    (h4 : ¬ ((match tr with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) ∧ CRetiring st tr))
    (h5 :
      let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
      let ftr := NetworkAbstraction.filterTransition st tr
      let atr : AbstractNetwork.Transition RelayedVoteAPI.Context Nonce
          (AbstractRelayedVote.ExtraTransition Private) :=
        { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }
      ast.extra.ctxok = true ∧
        ((ast.extra.ctxok = true ∧ AbstractRelayedVote.ContextStepOk
          (nodeAt ast atr) atr) ∨ atr.abs.ctxok = true))
    (h6 : match tr with
      | .local_ _ _ (.timeout _) => False
      | .local_ _ _ .interrupt => False
      | _ => True)
    (hpls : SchedSigsSigned st.sched) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st

    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition RelayedVoteAPI.Context Nonce
        (AbstractRelayedVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }

    let st' := EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'

    ast'.extra.pstable = (ProofBuilder.next AbstractRelayedVote.TickOk
        (AbstractRelayedVote.nextBase (validator crypto codec) crypto codec)
        (AbstractRelayedVote.nextNode (validator crypto codec) crypto codec)
          ast atr).extra.pstable :=
  exCProtocolStable crypto (addr := addr) codec cparams st tr h1 h2 hpls

theorem reachable_extra_nextProtocolStable {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hpls : SchedSigsSigned st.sched) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st

    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition RelayedVoteAPI.Context Nonce
        (AbstractRelayedVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }

    let st' := EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'

    ast'.extra.pstable = (ProofBuilder.next AbstractRelayedVote.TickOk
        (AbstractRelayedVote.nextBase (validator crypto codec) crypto codec)
        (AbstractRelayedVote.nextNode (validator crypto codec) crypto codec)
          ast atr).extra.pstable :=
  exCProtocolStable crypto (addr := addr) codec cparams st tr h1 h2 hpls

theorem stable_signed_votes {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : SignedVotesInvar codec st) (h4 : SignedEnvelopesInvar codec st) :
    SignedVotesInvar codec (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr) := by
  apply reachable_signedVotesInvar crypto (addr := addr) codec cparams st tr h1 h2 h3
  cases tr with
  | global g => trivial
  | local_ dest ctx l =>
    rintro ⟨hd, hsd, hro⟩
    exfalso
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hro.2
    have hm :=
        (mem_signedBy st dest _).1 ((chooseVote_spec codec _ dest).2 v hv)
    have := (h4 _ ⟨hm.1, hd, hsd⟩).1
    rw [Option.isNone_iff_eq_none.1 hro.1] at this
    simp at this
    exact this ⟨v, rfl⟩

theorem stepsLeaderHonestOfDeadline
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State)
    (h : (interpretDeadline codec cparams st).isSome = true) :
    LeaderHonestNodes st.nodes := by
  simp only [interpretDeadline] at h
  split_ifs at h with h1 h2 h3
  all_goals first | exact h3.2.1 | simp at h

theorem stepsLeaderHonestAbs
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State) (h : AbstractRelayedVote.LeaderHonest
      (ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st)) : LeaderHonestNodes st.nodes := by
  rw [AbstractRelayedVote.leaderHonest_iff] at h
  simp only [ProofBuilder.interpretStateExtra, interpretExtra,
    interp_nodes_length] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  rw [← (interp_nodesAt codec cparams st _).1]
  exact h2

theorem stepsLeaderHonestNext {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State)
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h : LeaderHonestNodes st.nodes) :
    LeaderHonestNodes (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr).nodes := by
  have hl := stepsNodesLength crypto (addr := addr)
    ((RelayedVoteImplementation.program).handle codec) st tr
  have hp := exCParamsEq crypto (addr := addr) codec st tr
  have hL : interpretLeader (EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr).nodes =
      interpretLeader st.nodes := by
    simp only [interpretLeader, hl, hp]
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [hL, hl]; exact h1, ?_⟩
  rw [hL, stepsIsSomeAt]
  exact h2

theorem reachable_extra_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hpls : SchedSigsSigned st.sched) :
    let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
      interpretNode st

    let ftr := NetworkAbstraction.filterTransition st tr
    let atr : AbstractNetwork.Transition RelayedVoteAPI.Context Nonce
        (AbstractRelayedVote.ExtraTransition Private) :=
      { base := ftr, abs := interpretTransition crypto addr codec cparams st tr }

    let st' := EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr
    let ast' := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st'

    ast'.extra = (ProofBuilder.next AbstractRelayedVote.TickOk
        (AbstractRelayedVote.nextBase (validator crypto codec) crypto codec)
        (AbstractRelayedVote.nextNode (validator crypto codec) crypto codec)
          ast atr).extra := by
  intro ast ftr atr st' ast'
  have hps :=
      reachable_extra_nextProtocolStable crypto (addr := addr) codec cparams st tr h1 h2 hpls
  have hnn := reachable_node_next crypto (addr := addr) codec cparams st tr h1 h2
  have hinv' := reachable_invar crypto (addr := addr) codec cparams st tr h1 h2
  simp only at hps hnn
  rcases tr with g | ⟨dest, ctx, l⟩
  · rw [exCNextGlobal]
    obtain ⟨q1, q2, q3, q4⟩ := exCQuietStep crypto (addr := addr) codec st (.global g) trivial
    exact exCExtraEq codec cparams st st' q1 q2 q3 q4
  have hlen := interp_nodes_length codec cparams st
  by_cases hv : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
  swap
  · rw [exCNextLocal]
    have hv' :
        ¬ (dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true) := by
      intro h; apply hv
      refine ⟨?_, ?_⟩
      · have := h.1
        change dest <
            (ProofBuilder.interpretNodes interpretNode codec cparams st).length
            at this
        rw [hlen] at this; exact this
      · have := h.2
        change (ProofBuilder.interpretNodes interpretNode codec cparams
          st)[dest]!.isSome = true at this
        rw [(interp_nodesAt codec cparams st dest).1] at this; exact this
    simp only [ast] at hv'
    simp only [AbstractRelayedVote.nextBaseHelper_old, hv',
        not_false_eq_true, ↓reduceIte]
    obtain ⟨q1, q2, q3, q4⟩ :=
        exCQuietStep crypto (addr := addr) codec st (.local_ dest ctx l) hv
    exact exCExtraEq codec cparams st st' q1 q2 q3 q4
  have hv' : dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true := by
    refine ⟨?_, ?_⟩
    · show dest <
          (ProofBuilder.interpretNodes interpretNode codec cparams st).length
      rw [hlen]; exact hv.1
    · show (ProofBuilder.interpretNodes interpretNode codec cparams
          st)[dest]!.isSome = true
      rw [(interp_nodesAt codec cparams st dest).1]; exact hv.2
  simp only [ast] at hv'
  have hsn := (interp_nodesAt codec cparams st dest).2 hv.2
  have hlatch : ∀ abs : AbstractRelayedVote.ExtraTransition Private,
      AbstractRelayedVote.RetireOk ast.nodes[dest]!.get!
        ({ base := .local_ dest ctx l, abs := abs } :
            AbstractRelayedVote.Transition Private Nonce) →
      (match (EnumeratedNetwork.Transition.local_ dest ctx l :
          EnumeratedNetwork.Transition
          RelayedVoteAPI.Context Nonce) with
        | .local_ dest ctx _ =>
          dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
            RetiredOf codec st dest st.nodes[dest]!.get! → ctx.retire () = true
        | .global _ => True) := by
    intro abs hRO
    show _ ∧ _ ∧ _ → _
    rintro ⟨-, -, hro⟩
    have h' := hRO
    simp only [ast, ProofBuilder.interpretStateExtra] at h'
    rw [hsn] at h'
    simp only [AbstractRelayedVote.RetireOk, interpretNodeHelper] at h'
    exact h' (decide_eq_true hro)
  have hstepok : ∀ abs : AbstractRelayedVote.ExtraTransition Private,
      CtxOk codec st → AbstractRelayedVote.ContextStepOk ast.nodes[dest]!.get!
        ({ base := .local_ dest ctx l, abs := abs } :
            AbstractRelayedVote.Transition Private Nonce) →
      CtxOk codec st' := by
    intro abs hP hQ
    refine ⟨?_, ?_, ?_⟩
    · apply reachable_sendProofInvar crypto (addr := addr) codec st _ hP.1
      have hQ' := hQ.1
      cases l with
      | interrupt => exact fun hr => hQ' ⟨trivial, hr⟩
      | _ => trivial
    · exact reachable_signedVotesInvar crypto (addr := addr) codec cparams st _ h1 h2 hP.2.1
          (hlatch abs hQ.2)
    · exact reachable_retiredReset crypto (addr := addr) codec cparams st _ h1 h2 hP.2.2
          (hlatch abs hQ.2)
  apply exCExtraExt
  · rw [exCNextLocal]
    simp only [AbstractRelayedVote.nextBaseHelper_old, hv', and_self,
      not_true_eq_false, ↓reduceIte, AbstractRelayedVote.nextExtra]
    exact exCParamsEq crypto (addr := addr) codec st _
  · rw [exCNextLocal]
    simp only [AbstractRelayedVote.nextBaseHelper_old, hv', and_self,
      not_true_eq_false, ↓reduceIte, AbstractRelayedVote.nextExtra]
    split
    · rfl
    next hm => exact absurd (exCMono crypto (addr := addr) codec st _) hm
  · rw [exCNextLocal]
    simp only [AbstractRelayedVote.nextBaseHelper_old, hv', and_self,
      not_true_eq_false, ↓reduceIte, AbstractRelayedVote.nextExtra]
    simp only [ast', ProofBuilder.interpretStateExtra, interpretExtra,
      interpretTransition, NextSendProofInvar]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true]
    constructor
    · intro h; right; exact h
    · rintro (⟨hP, hQ⟩ | h)
      · exact decide_eq_true
            (hstepok _ (of_decide_eq_true hP) (of_decide_eq_true hQ))
      · exact h
  · exact hps
  · have hN := exCNextNodesLocal crypto (addr := addr) codec cparams st dest ctx l
    simp only at hN
    rw [exCNextLocal] at hps
    simp only [AbstractRelayedVote.nextBaseHelper_old, hv', and_self,
      not_true_eq_false, ↓reduceIte, AbstractRelayedVote.nextExtra] at hps
    rw [exCNextLocal]
    simp only [AbstractRelayedVote.nextBaseHelper_old, hv', and_self,
      not_true_eq_false, ↓reduceIte, AbstractRelayedVote.nextExtra]
    rw [← hps, ← hN, ← hnn]
    obtain ⟨F1, F2, F3, F4⟩ := exCDeadlineFacts codec cparams st'
    have hD' : ast'.extra.deadline = interpretDeadline codec cparams st' := rfl
    have hTD : (interpretTransition crypto addr codec cparams st
        (.local_ dest ctx l)).deadline =
        interpretDeadline codec cparams st' := rfl
    set N' := (ProofBuilder.interpretStateExtra codec cparams
      interpretExtra interpretNode
      (EnumeratedNetwork.nextState crypto addr
        (RelayedVoteImplementation.program.handle codec) st
        (EnumeratedNetwork.Transition.local_ dest ctx l))).nodes with hN'
    by_cases hC' : CtxOk codec st'
    · have hC'0 : (interpretTransition crypto addr codec cparams st
          (.local_ dest ctx l)).ctxok = true := decide_eq_true hC'
      simp only [hC'0, Bool.or_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
      by_cases hR : AbstractRelayedVote.Retiring
          (ProofBuilder.interpretStateExtra codec cparams interpretExtra
              interpretNode st).time
          ({ base := .local_ dest ctx l,
             abs := interpretTransition crypto addr codec cparams st
               (.local_ dest ctx l) } :
            AbstractRelayedVote.Transition Private Nonce)
      ·
        have hcr : CRetiring st (.local_ dest ctx l) := by
          obtain ⟨a, b⟩ := hR
          exact ⟨a, by cases l <;> simp_all [ProofBuilder.interpretStateExtra]⟩
        have hnone :=
            retiring_deadline_none crypto (addr := addr) codec cparams st _ h1 h2 hcr hv
        rw [Option.isNone_iff_eq_none] at hnone
        simp only [hR, decide_true, ↓reduceIte]
        rw [hD', hnone]
      simp only [hR, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hC : CtxOk codec st
      · have hC0 : (ProofBuilder.interpretStateExtra codec cparams
            interpretExtra interpretNode
            st).extra.ctxok = true := decide_eq_true hC
        simp only [hC0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hRdy : AbstractRelayedVote.Ready ast.extra.params N'
              (AbstractRelayedVote.computeSend N') ↔
            (AbstractRelayedVote.UnanimousSend N'
              (AbstractRelayedVote.computeSend N') ∨
              LeaderHoldsNodes st'.nodes) := by
          have hP : ast.extra.params = interpretParams st'.nodes :=
            (exCParamsEq crypto (addr := addr) codec st (.local_ dest ctx l)).symm
          rw [AbstractRelayedVote.Ready, hP]
          exact or_congr Iff.rfl (exCLeaderHoldsIff codec cparams st')
        by_cases hU : (AbstractRelayedVote.computeSend N').isSome = true ∧
            (AbstractRelayedVote.UnanimousSend N'
              (AbstractRelayedVote.computeSend N') ∨
              LeaderHoldsNodes st'.nodes)
        · have hn : (AbstractRelayedVote.computeSend N').isNone = false := by
            cases h : AbstractRelayedVote.computeSend N'
            · rw [h] at hU; exact absurd hU.1 (by simp)
            · rfl
          rw [if_pos (hRdy.2 hU.2)]
          simp only [hn, Bool.false_eq_true, ↓reduceIte]
          symm
          apply exCNextDeadlineEq
          · intro hdel; exact F2 (of_decide_eq_true hdel)
          · intro hdel hp hc
            have hlh : LeaderHonestNodes st.nodes := by
              simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
              rcases hc with ⟨-, hdl⟩ | hns
              · exact stepsLeaderHonestOfDeadline codec cparams st hdl
              · exact stepsLeaderHonestAbs codec cparams st
                  (of_decide_eq_true hns.2)
            exact F4 hC' (of_decide_eq_false hdel)
                (of_decide_eq_true hp) hU.1 hU.2
                (stepsLeaderHonestNext crypto (addr := addr) codec st _ hlh)
          · intro x hx
            have hs : (interpretDeadline codec cparams st').isSome = true := by
              change (interpretDeadline codec cparams st') = some x at hx
              rw [hx]; rfl
            have hx' : (interpretDeadline codec cparams st').get! = x := by
              change (interpretDeadline codec cparams st') = some x at hx
              rw [hx]; rfl
            obtain ⟨b1, b2⟩ :=
                interpretDeadline_bounded crypto (addr := addr) codec cparams st' h1 hinv' hs
            have ht := exCLocalTime crypto (addr := addr) codec st dest ctx l
            have hdl := (stepsSchedDelay crypto (addr := addr)
              ((RelayedVoteImplementation.program).handle codec) st
                (.local_ dest ctx l)).1
            rw [hx'] at b1 b2
            change st'.sched.time = st.sched.time at ht
            change st'.sched.delay = st.sched.delay at hdl
            rw [ht] at b1
            rw [ht, hdl] at b2
            refine ⟨b1, b2, fun hsd => ?_⟩
            have := interpretDeadline_decreases crypto (addr := addr) codec cparams st
              (.local_ dest ctx l) h1 h2 hsd hpls ⟨hs, hinv'⟩
            rw [hx'] at this
            exact this
        · rw [hD', F3 hU]
          split
          next hu =>
            have : (AbstractRelayedVote.computeSend N').isNone = true := by
              cases h : AbstractRelayedVote.computeSend N'
              · rfl
              · exact absurd ⟨by rw [h]; rfl, hRdy.1 hu⟩ hU
            simp [this]
          · simp
      · have hC0 : (ProofBuilder.interpretStateExtra codec cparams
            interpretExtra interpretNode
            st).extra.ctxok = false := decide_eq_false hC
        simp only [hC0, Bool.not_false, ↓reduceIte]
        rfl
    · have hC'0 : (interpretTransition crypto addr codec cparams st
          (.local_ dest ctx l)).ctxok = false := decide_eq_false hC'
      have hCS : ((ProofBuilder.interpretStateExtra codec cparams
            interpretExtra interpretNode
            st).extra.ctxok && decide (AbstractRelayedVote.ContextStepOk
              (ProofBuilder.interpretStateExtra codec cparams
                interpretExtra interpretNode st).nodes[dest]!.get!
              { base := EnumeratedNetwork.Transition.local_ dest ctx l,
                abs := interpretTransition crypto addr codec cparams st
                  (EnumeratedNetwork.Transition.local_ dest ctx l)
              })) = false := by
        rw [Bool.eq_false_iff]
        intro h
        simp only [Bool.and_eq_true] at h
        exact hC' (hstepok _ (of_decide_eq_true h.1) (of_decide_eq_true h.2))
      simp only [hCS, hC'0, Bool.or_false, Bool.not_false, ↓reduceIte]
      exact F1 hC'
  ·
    rw [exCNextLocal]
    simp only [AbstractRelayedVote.nextBaseHelper_old, hv', and_self,
      not_true_eq_false, ↓reduceIte, AbstractRelayedVote.nextExtra]
    simp only [ast', ProofBuilder.interpretStateExtra, interpretExtra,
        interpretTransition]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨?_, h⟩
      by_contra hc
      push Not at hc
      exact h (reachable_signedVotesInvar crypto (addr := addr) codec cparams st _ h1 h2 hc.1
        (hlatch
            (interpretTransition crypto addr codec cparams st (.local_ dest ctx l))
            (by
          by_contra hn
          have h' := hc.2
          have hn' : ¬ AbstractRelayedVote.RetireOk
              (ProofBuilder.interpretNodes interpretNode codec cparams
                  st)[dest]!.get!
              ({ base := .local_ dest ctx l,
                 abs := interpretTransition crypto addr codec cparams st
                   (.local_ dest ctx l) } :
                AbstractRelayedVote.Transition Private Nonce) := hn
          exact h' (decide_eq_true hn'))))
    · exact fun h => h.2

theorem decompose_partition_helper (src : Nat) (hpart : Partition.T)
    (vpart : Partition.T) (h : hpart.length = vpart.length) :
    let hvpart := Partition.and_ hpart vpart
    let _nhvpart := Partition.compl_ hvpart hpart
    src < (Partition.compl_ hvpart hpart).length ∧
    (Partition.compl_ hvpart hpart)[src]! = true
    →
    hpart[src]! = true :=
  stepsDecomposePartition src hpart vpart h

theorem stepsAndAt (a b : Partition.T) (h : a.length = b.length) (i : Nat)
    (hi : i < a.length) :
    i < (Partition.and_ a b).length ∧ (Partition.and_ a b)[i]! =
      (a[i]! && b[i]!) := by
  rw [Partition.and_eq h]
  refine ⟨by simp [h]; omega, ?_⟩
  rw [getElem!_pos _ i (by simp [h]; omega), getElem!_pos a i hi,
      getElem!_pos b i (by omega)]
  simp

theorem stepsVoterIDsMono (voters : List (NodeID × Signature))
    (x : NodeID × Signature)
    (i : NodeID) (h : i ∈ RelayedVoteImplementation.voterIDs voters) :
    i ∈ RelayedVoteImplementation.voterIDs (voters ++ [x]) := by
  simp only [RelayedVoteImplementation.voterIDs, Dafny.Set.mem_ofFn] at h ⊢
  obtain ⟨j, hj, rfl⟩ := h
  refine ⟨j, by simp; omega, ?_⟩
  rw [getElem!_pos _ j (by simp; omega), getElem!_pos _ j hj]
  simp [List.getElem_append_left hj]

def VotesRaw (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : RelayedNetwork.State) : Prop :=
  ∀ id, id < st.nodes.length → st.nodes[id]!.isSome = true →
    ∀ src, src ∈ st.nodes[id]!.get!.votes →
      src < st.nodes.length → st.nodes[src]!.isSome = true →
      IsRawEnv codec ⟨src, (st.nodes[id]!.get!.votes.get! src).1⟩

theorem votesRaw_of {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : RelayedNetwork.State)
    (hinv : Invar crypto addr codec cparams st) :
    VotesRaw codec st := by
  intro id hidl hids src hv hsl hss
  obtain ⟨hn, hsr, -, -⟩ := hinv
  obtain ⟨-, -, -, -, -, -, hvi, hvci, -, -, -, -, hdr⟩ := hn id ⟨hidl, hids⟩
  obtain ⟨hmem, hid⟩ := hvi src hv
  obtain ⟨-, -, hvsi⟩ := hvci _ hmem
  simp only [RelayedVoteImplementation.voterIDs, Dafny.Set.mem_ofFn] at hid
  obtain ⟨i, hi, hisrc⟩ := hid
  obtain ⟨hver, -⟩ := hvsi i hi
  simp only [EnumeratedNetwork.verify, decide_eq_true_eq, hisrc] at hver
  have hsg := hver.2 ⟨by simp [EnumeratedNetwork.honestNodes, hsl],
    by rw [getElem!_pos _ src hsl] at hss; simp [EnumeratedNetwork.honestNodes, hsl, hss]⟩
  obtain ⟨-, -, heq⟩ := hsr _ ⟨hsg, hsl, hss⟩
  obtain ⟨v, hdv⟩ := hdr src hv
  exact ⟨v, by rw [heq]; simp only [hdv, Option.get!_some]⟩

theorem voter_received_in_partition {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (node : RelayedVoteImplementation.Node LazySignature)
    (id : NodeID) (src : NodeID) (h1 : src ∈ node.votes)
    (h2 : NodeInvar crypto addr codec st id node) (h3 : src < st.nodes.length)
    (h4 : st.nodes[src]!.isSome = true) (h5 :
      let ast := ProofBuilder.interpretStateExtra codec cparams interpretExtra
        interpretNode st
      st.nodes[src]!.get!.send = AbstractRelayedVote.computeSend ast.nodes)
    (h6 : SignedEnvelopesInvar codec st)
    (h7 : IsRawEnv codec ⟨src, (node.votes.get! src).1⟩) :
    let data := (node.votes.get! src).1
    let voters := if h : data ∈ node.voters then node.voters.get data h else []
    let hpart := AbstractRelayedVote.seqHonest st.nodes
    let vpart := voterPartition st.nodes.length voters
    let hvpart := Partition.and_ hpart vpart
    src < hvpart.length ∧
    hvpart[src]! = true ∧
    st.nodes[src]!.get!.send.isSome = true ∧
    (node.votes.get! src).1 =
      codec.enc (.rawVote st.nodes[src]!.get!.send.get!) := by
  intro data voters hpart vpart hvpart
  obtain ⟨hvm, hvids⟩ := h2.2.2.2.2.2.2.1 src h1
  have hvinv := (h2.2.2.2.2.2.2.2.1 data hvm).2.2
  have hvids' := hvids
  simp only [RelayedVoteImplementation.voterIDs, Dafny.Set.mem_ofFn] at hvids'
  obtain ⟨i, hi, hie⟩ := hvids'
  have hver := (hvinv i hi).1
  rw [hie] at hver
  simp only [EnumeratedNetwork.verify, decide_eq_true_eq] at hver
  have henv := hver.2 ⟨by simpa [EnumeratedNetwork.honestNodes] using h3, by
    rw [getElem!_pos _ src (by simpa [EnumeratedNetwork.honestNodes] using h3)]
    simpa [EnumeratedNetwork.honestNodes,
        getElem!_pos st.nodes src h3] using h4⟩
  obtain ⟨hsend, hd'⟩ := (h6 ⟨src, data⟩ ⟨henv, h3, h4⟩).1 h7
  simp only at hd'
  have hl : hpart.length = vpart.length := by
    simp [hpart, vpart, EnumeratedNetwork.honestNodes, voterPartition]
  obtain ⟨hlt, hat⟩ := stepsAndAt hpart vpart hl src
      (by simpa
          [hpart, AbstractRelayedVote.seqHonest, EnumeratedNetwork.honestNodes])
  refine ⟨hlt, ?_, hsend, hd'⟩
  rw [hat]
  simp only [hpart, vpart, stepsSeqHonestAt _ _ h3, h4,
    stepsVoterPartitionAt _ _ _ h3, Bool.true_and, decide_eq_true_eq, voters]
  rw [dite_eq_left hvm, Dafny.Map.get_eq_get!]
  exact hvids

theorem voterPartition_growth {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (id : NodeID) (data : Runtime.Message) (h1 : id < st.nodes.length)
    (h2 : st.nodes[id]!.isSome = true)
    (h3 : ¬ (match tr with
      | .local_ dest ctx _ => dest = id ∧ ctx.retire () = true
      | .global _ => False)) :
    let st' := EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st tr
    let node := st.nodes[id]!.get!
    let node' := st'.nodes[id]!.get!
    let voters := if h : data ∈ node.voters then node.voters.get data h else []
    let voters' :=
        if h : data ∈ node'.voters then node'.voters.get data h else []
    let hpart := AbstractRelayedVote.seqHonest st.nodes
    let _hpart' := AbstractRelayedVote.seqHonest st'.nodes
    let vpart := voterPartition st.nodes.length voters
    let vpart' := voterPartition st'.nodes.length voters'
    let hvpart := Partition.and_ hpart vpart
    let hvpart' := Partition.and_ hpart vpart'
    Partition.sub_ hvpart hvpart' = true := by
  intro st' node node' voters voters' hpart hpart' vpart vpart' hvpart hvpart'
  have hlen : st'.nodes.length = st.nodes.length :=
    stepsNodesLength crypto (addr := addr) ((RelayedVoteImplementation.program).handle codec)
      st tr
  have hr : ∀ ctx l,
      tr = .local_ id ctx l → EnumeratedNetwork.TransitionOk st tr →
      ctx.retire () = false := by
    intro ctx l htr _
    subst htr
    cases hc : ctx.retire ()
    · rfl
    · exact absurd ⟨rfl, hc⟩ h3
  have hgrow := (stepsNodeFacts crypto (addr := addr) codec st tr id hr).2.2.2.2.2 data
  have hv : voters = (node.voters.get? data).getD [] := stepsDiteGet _ _
  have hv' : voters' = (node'.voters.get? data).getD [] := stepsDiteGet _ _
  have hl : hpart.length = vpart.length := by
    simp [hpart, vpart, EnumeratedNetwork.honestNodes, voterPartition]
  have hl' : hpart.length = vpart'.length := by
    simp [hpart, vpart', EnumeratedNetwork.honestNodes, voterPartition, hlen]
  rw [Partition.sub_iff]
  refine
      ⟨by simp only [hvpart, hvpart']; rw
           [Partition.and_eq hl, Partition.and_eq hl']; simp [hl]; omega, ?_⟩
  intro i hi _ hhi
  have hil : i < hpart.length := by
    simp only [hvpart] at hi; rw [Partition.and_eq hl] at hi; simp at hi; omega
  have hn : i < st.nodes.length := by
    simpa [hpart, AbstractRelayedVote.seqHonest,
        EnumeratedNetwork.honestNodes] using hil
  obtain ⟨-, ha⟩ := stepsAndAt hpart vpart hl i hil
  obtain ⟨-, ha'⟩ := stepsAndAt hpart vpart' hl' i hil
  have ha0 : hvpart[i]! = (hpart[i]! && vpart[i]!) := ha
  have ha0' : hvpart'[i]! = (hpart[i]! && vpart'[i]!) := ha'
  rw [← getElem!_pos, ha0] at hhi
  rw [← getElem!_pos, ha0']
  simp only [Bool.and_eq_true] at hhi ⊢
  refine ⟨hhi.1, ?_⟩
  have h2' := hhi.2
  simp only [vpart, stepsVoterPartitionAt _ _ _ hn, decide_eq_true_eq] at h2'
  simp only [vpart', stepsVoterPartitionAt st'.nodes.length voters' i
      (by rw [hlen]; exact hn), decide_eq_true_eq]
  rw [hv']
  rw [hv] at h2'
  rcases hgrow with hg | ⟨x, hg⟩
  · simp only [node', st'] at hg ⊢; rw [hg]; exact h2'
  · simp only [node', st'] at hg ⊢; rw [hg]; exact stepsVoterIDsMono _ _ _ h2'

theorem witness_partition_helper (hpart : Partition.T) (vpart : Partition.T)
    (h : hpart.length = vpart.length) :
    let hvpart := Partition.and_ hpart vpart
    let hsize := Partition.count hpart
    let hvsize := Partition.count hvpart
    let _left := if hvsize ≤ hsize then hsize - hvsize else 0
    let nhvpart := Partition.compl_ hvpart hpart
    let src := SeqUtil.find nhvpart

    Partition.count hvpart < Partition.count hpart
    →
    src < nhvpart.length ∧ nhvpart[src]! = true :=
  stepsWitnessPartition hpart vpart h

theorem stepsMinStable (A B : Finset EnumeratedNetwork.MessageEvent)
    (e : EnumeratedNetwork.MessageEvent)
    (h2 : e.created = Set_.min_ (messageEventCreatedSet A)) (h3 : e ∈ B)
    (h4 : ∀ x ∈ B, x ∉ A → e.created ≤ x.created) :
    Set_.min_ (messageEventCreatedSet B) =
      Set_.min_ (messageEventCreatedSet A) := by
  have hle := stepsCreatedMin B e h3
  have hcB : (messageEventCreatedSet B).card > 0 :=
    Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ h3⟩
  obtain ⟨hm, -⟩ := stepsMinMem _ hcB
  simp only [messageEventCreatedSet, Finset.mem_image] at hm
  obtain ⟨x, hx, hxc⟩ := hm
  have hge : Set_.min_ (messageEventCreatedSet A) ≤
      Set_.min_ (messageEventCreatedSet B) := by
    by_cases hxA : x ∈ A
    · have := stepsCreatedMin A x hxA
      simp only [messageEventCreatedSet] at this ⊢
      omega
    · have := h4 x hx hxA
      simp only [messageEventCreatedSet] at h2 ⊢
      omega
  omega

theorem stepsHandleTransmitsSent
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Buffer RelayedVoteAPI.Context LazySignature)
    (h1 : rt.env = ∅)
    (h2 : TransmitAdds rt.sys.transmit ∧ TransmitSends rt.sys.transmit)
    (h3 : node.send.isSome = true) :
    ∀ t ∈ (RelayedVoteImplementation.handleHelper codec node rt).2,
      (∃ s d p, t.msg = codec.enc (.vote s d (some p))) ∨
        (∃ x, t.msg = codec.enc (.retry x)) ∨
        ∃ vd vs p, t.msg = codec.enc (.certificate vd vs p) := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at h1 h2
  subst h1
  intro t ht
  cases hr : ctx.retire ()
  case true => simp [RelayedVoteImplementation.handleHelper, hr] at ht
  rw [stepsHandleActive codec node _ hr] at ht
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rcases hc : ctx.interrupt () with _ | _ | _ <;>
      simp only [RelayedVoteImplementation.handleActive, hc, h3,
        ↓reduceIte] at ht
    · split_ifs at ht <;> simp at ht
    all_goals simp at ht
  · simp [RelayedVoteImplementation.handleActive] at ht
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src |
        ⟨vd, vs, proof⟩)
    · simp [RelayedVoteImplementation.handleActive, hm] at ht
    · simp [RelayedVoteImplementation.handleActive, hm] at ht
    · rcases hd : codec.dec data with _ | (val | _ | _ | _) <;>
        simp only [RelayedVoteImplementation.handleActive, hm, hd,
          apply_ite Prod.snd, ite_self] at ht <;>
        (try split_ifs at ht)
      all_goals first
        | exact absurd ht (Finset.notMem_empty _)
        | (obtain ⟨hm1, -⟩ := h2.2 _ _ _ _ ht
           rw [hm1]
           exact Or.inr (Or.inl ⟨_, rfl⟩))
        | (rcases stepsTransmitAll h2 _ _ _ _ t ht with h | h
           · simp at h
           · exact Or.inr (Or.inr ⟨_, _, _, h⟩))
    · simp only [RelayedVoteImplementation.handleActive, hm] at ht
      split at ht
      · obtain ⟨hm1, -⟩ := h2.2 _ _ _ _ ht
        rw [hm1]
        exact Or.inr (Or.inr ⟨_, _, _, rfl⟩)
      · split_ifs at ht
        · obtain ⟨hm1, -⟩ := h2.2 _ _ _ _ ht
          rw [hm1]
          exact Or.inl ⟨_, _, _, rfl⟩
        · simp at ht
    · simp only [RelayedVoteImplementation.handleActive, hm] at ht
      split_ifs at ht <;> (try split at ht) <;> (try split_ifs at ht)
      all_goals first
        | (simp at ht; done)
        | (obtain ⟨hm1, -⟩ := h2.2 _ _ _ _ ht
           rw [hm1]
           exact Or.inr (Or.inl ⟨_, rfl⟩))
        | (rcases stepsTransmitAll h2 _ _ _ _ t ht with h | h
           · simp at h
           · exact Or.inr (Or.inr ⟨_, _, _, h⟩))

theorem retiring_unstable {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (cparams : List (Option RelayedVoteAPI.Parameters))
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (h1 : Invar crypto addr codec cparams st) (h2 : CRetiring st tr)
    (h3 : match tr with
      | .local_ dest _ _ =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
          st.nodes[dest]!.get!.send.isSome = true
      | .global _ => False) :
    ¬ StableOk codec (EnumeratedNetwork.nextState crypto addr
          ((RelayedVoteImplementation.program).handle codec) st tr) := by
  cases tr with
  | global g => exact h3.elim
  | local_ dest ctx l =>
    obtain ⟨hd, hsd, hsend⟩ := h3
    obtain ⟨hr, ht⟩ := h2
    have hok : EnumeratedNetwork.TransitionOk st
        (EnumeratedNetwork.Transition.local_ dest ctx l :
        EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce) :=
          ⟨hd, hsd, by cases l <;> simp_all⟩
    obtain ⟨hn, -⟩ := nextState_ok crypto (addr := addr) codec st dest ctx l hok
    obtain ⟨-, -, -, f5, -⟩ :=
        stepRt_facts crypto st (.local_ dest ctx l) dest ctx
    have hnode : (EnumeratedNetwork.nextState crypto addr
        ((RelayedVoteImplementation.program).handle codec) st
        (.local_ dest ctx l)).nodes[dest]!.get! =
        RelayedVoteImplementation.init st.nodes[dest]!.get!.params := by
      rw [hn, handle_retire _ _ _ (by rw [f5]; exact hr)]
      rw [getElem!_pos _ dest (by simpa using hd)]; simp
    intro hst
    have henv := (h1.1 dest ⟨hd, hsd⟩).2.2.2.2.2.1 hsend
    have := (hst.2.1 _ ⟨invBSigned crypto (addr := addr) codec st _ henv, by rw [next_length]; exact hd,
      by rw [next_is_some]; exact hsd⟩).1
    simp only at this
    rw [hnode] at this
    simp [RelayedVoteImplementation.init] at this
    exact this ⟨_, rfl⟩

theorem firstPendingVoteBetween_stable {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (id : NodeID) (src : NodeID)
    (h1 : PendingMessagesInvar codec st) (hpv : PendingVotesInvar codec st)
    (h2 : Codec.Invertible codec) (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = src | .global _ => False))) :
    let st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr
    let evt := firstPendingVoteBetween codec st.sched.pendingm st.nodes id src
    let evt' := firstPendingVoteBetween codec st'.sched.pendingm
      st'.nodes id src
    evt.isSome = true ∧
    evt.get! ∈ pendingVotesBetween codec st'.sched.pendingm id src
    →
    evt = evt' := by
  intro st' evt evt' ⟨hs, hin'⟩
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hs
  have hevt : evt = some e := he
  replace he : firstPendingVoteBetween codec st.sched.pendingm st.nodes id src =
      some e := he
  rw [hevt, Option.get!_some] at hin'
  have hin := stepsFirstPendingVoteMem codec _ _ _ _ e he
  have hec := stepsFirstVoteCreated codec _ _ _ _ e he
  have hg : src < st.nodes.length ∧ st.nodes[src]!.isSome = true ∧
      st.nodes[src]!.get!.send.isSome = true := by
    simp only [firstPendingVoteBetween] at he
    split_ifs at he with hh
    all_goals exact ⟨hh.1, hh.2.1, hh.2.2.1⟩
  obtain ⟨hsl, hss, hssend⟩ := hg
  have hlen : st'.nodes.length = st.nodes.length :=
    stepsNodesLength crypto (addr := addr) ((RelayedVoteImplementation.program).handle codec)
      st tr
  have hss' : st'.nodes[src]!.isSome = true := by
    simp only [st']; rw [stepsIsSomeAt]; exact hss
  have hnf :=
      stepsNodeFacts crypto (addr := addr) codec st tr src (stepsRetireFalse st tr src hret)
  have hsend' : st'.nodes[src]!.get!.send = st.nodes[src]!.get!.send :=
      hnf.2.2.2.1 hssend
  have hvp' : st.nodes[src]!.get!.vproof.isSome = true →
      st'.nodes[src]!.get!.vproof = st.nodes[src]!.get!.vproof := hnf.2.2.1
  have hmin : Set_.min_ (messageEventCreatedSet
      (pendingVotesBetween codec st'.sched.pendingm id src)) = Set_.min_
        (messageEventCreatedSet
          (pendingVotesBetween codec st.sched.pendingm id src)) := by
    apply stepsMinStable _ _ e hec hin'
    intro x hx hxA
    have hxm : x ∈ st'.sched.pendingm := (Finset.mem_filter.1 hx).1
    have hxn : x ∉ st.sched.pendingm := by
      intro hm; exact hxA (Finset.mem_filter.2 ⟨hm, (Finset.mem_filter.1 hx).2⟩)
    have hxc := (stepsNewPending crypto (addr := addr) _ st tr x hxm hxn).1
    have := (h1 e (Finset.mem_filter.1 hin).1).2.1
    omega
  set created := Set_.min_ (messageEventCreatedSet
      (pendingVotesBetween codec st.sched.pendingm id src))
  set data := codec.enc (.rawVote st.nodes[src]!.get!.send.get!) with hdata
  simp only [evt', firstPendingVoteBetween]
  have hpos' : (pendingVotesBetween codec st'.sched.pendingm id src).card > 0 :=
    Finset.card_pos.2 ⟨_, hin'⟩
  rw [hmin, hsend']
  simp only [hlen, hsl, hss', hpos', true_and]
  simp only [hssend, and_true]
  rw [hevt]
  have he0 := he
  simp only [firstPendingVoteBetween] at he0
  simp only [hsl, hss, hssend, Finset.card_pos.2 ⟨_, hin⟩, true_and, ↓reduceIte]
      at he0
  rw [← hdata] at he0 ⊢
  by_cases h0 : (⟨created, id, src, codec.enc (.vote src data none), [data]⟩ :
      EnumeratedNetwork.MessageEvent) ∈ pendingVotesBetween codec
          st.sched.pendingm id src
  · rw [ite_eq_left h0] at he0
    cases he0
    exact (ite_eq_left hin').symm
  · rw [ite_eq_right h0] at he0
    split_ifs at he0 with hvp h1'
    cases he0
    have h0' : (⟨created, id, src, codec.enc (.vote src data none), [data]⟩ :
        EnumeratedNetwork.MessageEvent) ∉
        pendingVotesBetween codec st'.sched.pendingm id src := by
      intro hm
      have hxm : _ ∈ st'.sched.pendingm := (Finset.mem_filter.1 hm).1
      have hxn : (⟨created, id, src, codec.enc (.vote src data none), [data]⟩ :
          EnumeratedNetwork.MessageEvent) ∉ st.sched.pendingm := by
        intro hm0; exact h0
            (Finset.mem_filter.2 ⟨hm0, (Finset.mem_filter.1 hm).2⟩)
      obtain ⟨-, ctx, l, -, -, tx, ht, -, htxm, -⟩ :=
        stepsNewPending crypto (addr := addr) _ st tr _ hxm hxn
      rw [stepsHandleEq] at ht
      rcases stepsHandleTransmitsSent codec _ _ rfl
          (stepsInputTransmit _ _ _ _ _ _) hssend _
          ht with ⟨s', d', p', hm'⟩ | ⟨x, hm'⟩ | ⟨vd, vs, p', hm'⟩
      all_goals
        rw [htxm] at hm'
        have := congrArg codec.dec hm'
        simp only at this
        rw [stepsInv codec h2, stepsInv codec h2] at this
        simp at this
    rw [ite_eq_right h0', hvp' hvp, ite_eq_left hvp]
    exact (ite_eq_left hin').symm

theorem stepsHandleTransmitsHeld
    (codec : Codec.Bytes RelayedVoteImplementation.Message) (node : SNode)
    (rt : NodeRuntime.Input Buffer RelayedVoteAPI.Context LazySignature)
    (h1 : rt.env = ∅)
    (h2 : TransmitAdds rt.sys.transmit ∧ TransmitSends rt.sys.transmit)
    (h3 : node.cert.isSome = true) :
    ∀ t ∈ (RelayedVoteImplementation.handleHelper codec node rt).2,
      (∃ s d p, t.msg = codec.enc (.vote s d p)) ∨
        (∃ x, t.msg = codec.enc (.retry x)) ∨
        ∃ vd vs p, t.msg = codec.enc (.certificate vd vs (some p)) := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at h1 h2
  subst h1
  intro t ht
  cases hr : ctx.retire ()
  case true => simp [RelayedVoteImplementation.handleHelper, hr] at ht
  rw [stepsHandleActive codec node _ hr] at ht
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rcases hc : ctx.interrupt () with _ | _ | _ <;>
      simp only [RelayedVoteImplementation.handleActive, hc] at ht
    · split_ifs at ht <;> simp at ht
    · split_ifs at ht
      all_goals first
        | (simp at ht; done)
        | (obtain ⟨hm1, -⟩ := h2.2 _ _ _ _ ht
           rw [hm1]
           exact Or.inl ⟨_, _, _, rfl⟩)
    · simp at ht
  · simp [RelayedVoteImplementation.handleActive] at ht
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src |
        ⟨vd, vs, proof⟩)
    · simp [RelayedVoteImplementation.handleActive, hm] at ht
    · simp [RelayedVoteImplementation.handleActive, hm] at ht
    · simp only [RelayedVoteImplementation.handleActive, hm, h3,
        apply_ite Prod.snd, ite_self, ↓reduceIte] at ht
      (try split_ifs at ht)
      all_goals first
        | exact absurd ht (Finset.notMem_empty _)
        | (obtain ⟨hm1, -⟩ := h2.2 _ _ _ _ ht
           rw [hm1]
           exact Or.inr (Or.inl ⟨_, rfl⟩))
    · simp only [RelayedVoteImplementation.handleActive, hm] at ht
      split at ht
      · obtain ⟨hm1, -⟩ := h2.2 _ _ _ _ ht
        rw [hm1]
        exact Or.inr (Or.inr ⟨_, _, _, rfl⟩)
      · split_ifs at ht
        · obtain ⟨hm1, -⟩ := h2.2 _ _ _ _ ht
          rw [hm1]
          exact Or.inl ⟨_, _, _, rfl⟩
        · simp at ht
    · simp [RelayedVoteImplementation.handleActive, hm, h3] at ht

theorem firstPendingCertificateBetween_stable {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (id : NodeID) (src : NodeID) (h1 : PendingMessagesInvar codec st)
    (hpc : PendingCertificatesInvar codec st)
    (h2 : Codec.Invertible codec) (hret : ¬ (CRetiring st tr ∧
      (match tr with | .local_ dest _ _ => dest = src | .global _ => False))) :
    let st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr
    let evt :=
      firstPendingCertificateBetween codec st.sched.pendingm st.nodes id src
    let evt' := firstPendingCertificateBetween codec st'.sched.pendingm
      st'.nodes id src
    evt.isSome = true ∧
    evt.get! ∈ pendingCertificatesBetween codec st'.sched.pendingm id src
    →
    evt = evt' := by
  intro st' evt evt' ⟨hs, hin'⟩
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hs
  have hevt : evt = some e := he
  replace he : firstPendingCertificateBetween codec st.sched.pendingm st.nodes
      id src = some e := he
  rw [hevt, Option.get!_some] at hin'
  have hin := stepsFirstPendingCertificateMem codec _ _ _ _ e he
  have hec : e.created = Set_.min_ (messageEventCreatedSet
      (pendingCertificatesBetween codec st.sched.pendingm id src)) := by
    simp only [firstPendingCertificateBetween] at he
    split_ifs at he <;> (cases he; rfl)
  have hg : src < st.nodes.length ∧ st.nodes[src]!.isSome = true ∧
      st.nodes[src]!.get!.cert.isSome = true := by
    simp only [firstPendingCertificateBetween] at he
    split_ifs at he with hh
    all_goals exact ⟨hh.1, hh.2.1, hh.2.2.1⟩
  obtain ⟨hsl, hss, hscert⟩ := hg
  have hlen : st'.nodes.length = st.nodes.length :=
    stepsNodesLength crypto (addr := addr) ((RelayedVoteImplementation.program).handle codec)
      st tr
  have hss' : st'.nodes[src]!.isSome = true := by
    simp only [st']; rw [stepsIsSomeAt]; exact hss
  have hnf :=
      stepsNodeFacts crypto (addr := addr) codec st tr src (stepsRetireFalse st tr src hret)
  have hcert' : st'.nodes[src]!.get!.cert = st.nodes[src]!.get!.cert :=
      hnf.2.2.2.2.1 hscert
  have hvp' : st.nodes[src]!.get!.vproof.isSome = true →
      st'.nodes[src]!.get!.vproof = st.nodes[src]!.get!.vproof := hnf.2.2.1
  have hmin : Set_.min_ (messageEventCreatedSet
      (pendingCertificatesBetween codec st'.sched.pendingm id src)) = Set_.min_
        (messageEventCreatedSet
          (pendingCertificatesBetween codec st.sched.pendingm id src)) := by
    apply stepsMinStable _ _ e hec hin'
    intro x hx hxA
    have hxm : x ∈ st'.sched.pendingm := (Finset.mem_filter.1 hx).1
    have hxn : x ∉ st.sched.pendingm := by
      intro hm; exact hxA (Finset.mem_filter.2 ⟨hm, (Finset.mem_filter.1 hx).2⟩)
    have hxc := (stepsNewPending crypto (addr := addr) _ st tr x hxm hxn).1
    have := (h1 e (Finset.mem_filter.1 hin).1).2.1
    omega
  set created := Set_.min_ (messageEventCreatedSet
      (pendingCertificatesBetween codec st.sched.pendingm id src))
  set c := st.nodes[src]!.get!.cert.get!.1 with hc
  simp only [evt', firstPendingCertificateBetween]
  have hpos' :
      (pendingCertificatesBetween codec st'.sched.pendingm id src).card > 0 :=
    Finset.card_pos.2 ⟨_, hin'⟩
  rw [hmin, hcert']
  simp only [hlen, hsl, hss', hpos', true_and]
  simp only [hscert, and_true]
  have hLeq : interpretLeader st'.nodes = interpretLeader st.nodes :=
    stepsInterpLeaderEq crypto (addr := addr) codec st tr
  simp only [hLeq, if_true]
  rw [hevt]
  have he0 := he
  simp only [firstPendingCertificateBetween] at he0
  simp only [hsl, hss, hscert, Finset.card_pos.2 ⟨_, hin⟩, true_and,
    ↓reduceIte] at he0
  rw [← hc] at he0 ⊢
  by_cases h0 : (⟨created, id, src,
      codec.enc (.certificate c.votedata c.voters none),
        (if src = interpretLeader st.nodes then
          [codec.enc (.certificate c.votedata c.voters none)] else [])⟩ :
      EnumeratedNetwork.MessageEvent) ∈
        pendingCertificatesBetween codec st.sched.pendingm id src
  · rw [ite_eq_left h0] at he0
    cases he0
    exact (ite_eq_left hin').symm
  · rw [ite_eq_right h0] at he0
    by_cases hLs : src = interpretLeader st.nodes
    all_goals
      first | simp only [if_pos hLs] at he0 ⊢ | simp only [if_neg hLs] at he0 ⊢
      split_ifs at he0 with hvp
      cases he0
      have h0' : (⟨created, id, src,
          codec.enc (.certificate c.votedata c.voters none),
          (if src = interpretLeader st.nodes then
            [codec.enc (.certificate c.votedata c.voters none)] else [])⟩ :
          EnumeratedNetwork.MessageEvent) ∉
          pendingCertificatesBetween codec st'.sched.pendingm id src := by
        intro hm
        have hxm : _ ∈ st'.sched.pendingm := (Finset.mem_filter.1 hm).1
        have hxn : (⟨created, id, src,
            codec.enc (.certificate c.votedata c.voters none),
          (if src = interpretLeader st.nodes then
            [codec.enc (.certificate c.votedata c.voters none)] else [])⟩ :
            EnumeratedNetwork.MessageEvent) ∉ st.sched.pendingm := by
          intro hm0; exact h0
              (Finset.mem_filter.2 ⟨hm0, (Finset.mem_filter.1 hm).2⟩)
        obtain ⟨-, ctx, l, -, -, tx, ht, -, htxm, -⟩ :=
          stepsNewPending crypto (addr := addr) _ st tr _ hxm hxn
        rw [stepsHandleEq] at ht
        rcases stepsHandleTransmitsHeld codec _ _ rfl
            (stepsInputTransmit _ _ _ _ _ _) hscert _
            ht with ⟨s', d', p', hm'⟩ | ⟨x, hm'⟩ | ⟨vd, vs, p', hm'⟩
        all_goals
          rw [htxm] at hm'
          have := congrArg codec.dec hm'
          simp only at this
          rw [stepsInv codec h2, stepsInv codec h2] at this
          simp at this
      first | simp only [if_pos hLs] at h0' | simp only [if_neg hLs] at h0'
      rw [ite_eq_right h0', hvp' hvp, ite_eq_left hvp]
      exact (ite_eq_left hin').symm

theorem firstPendingRetryBetween_stable {Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes RelayedVoteImplementation.Message)
    (st : EnumeratedNetwork.State
        (RelayedVoteImplementation.Node LazySignature))
    (tr : EnumeratedNetwork.Transition RelayedVoteAPI.Context Nonce)
    (id : NodeID) (src : NodeID)
    (h1 : PendingMessagesInvar codec st) (hpv : PendingVotesInvar codec st)
    (h2 : Codec.Invertible codec) (h3 : src < st.nodes.length)
    (h4 : st.nodes[src]!.isSome = true) :
    let st' := EnumeratedNetwork.nextState crypto addr
      ((RelayedVoteImplementation.program).handle codec) st tr
    let evt := firstPendingRetryBetween codec st.sched.pendingm st.nodes id src
    let evt' := firstPendingRetryBetween codec st'.sched.pendingm
      st'.nodes id src
    evt.isSome = true ∧
    evt.get! ∈ pendingRetriesBetween codec st'.sched.pendingm id src
    →
    evt = evt' := by
  intro st' evt evt' ⟨hs, hin'⟩
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hs
  have hevt : evt = some e := he
  replace he : firstPendingRetryBetween codec st.sched.pendingm st.nodes id
      src = some e := he
  rw [hevt, Option.get!_some] at hin'
  have hin := stepsFirstPendingRetryMem codec _ _ _ _ e he
  have hec := stepsFirstRetryCreated codec _ _ _ _ e he
  have hmin : Set_.min_ (messageEventCreatedSet
      (pendingRetriesBetween codec st'.sched.pendingm id src)) = Set_.min_
        (messageEventCreatedSet
          (pendingRetriesBetween codec st.sched.pendingm id src)) := by
    apply stepsMinStable _ _ e hec hin'
    intro x hx hxA
    have hxm : x ∈ st'.sched.pendingm := (Finset.mem_filter.1 hx).1
    have hxn : x ∉ st.sched.pendingm := by
      intro hm; exact hxA (Finset.mem_filter.2 ⟨hm, (Finset.mem_filter.1 hx).2⟩)
    have hxc := (stepsNewPending crypto (addr := addr) _ st tr x hxm hxn).1
    have := (h1 e (Finset.mem_filter.1 hin).1).2.1
    omega
  have hpos' :
      (pendingRetriesBetween codec st'.sched.pendingm id src).card > 0 :=
    Finset.card_pos.2 ⟨_, hin'⟩
  have he0 := he
  simp only [firstPendingRetryBetween] at he0
  simp only [Finset.card_pos.2 ⟨_, hin⟩, ↓reduceIte] at he0
  split_ifs at he0 with hA
  cases he0
  simp only [evt', firstPendingRetryBetween, hpos', ↓reduceIte, hmin]
  rw [hevt]
  exact (ite_eq_left hin').symm

end RelayedRemoveNetwork
